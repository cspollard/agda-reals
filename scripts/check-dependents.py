"""Check a module and everything importing it: 4 agda processes at once, each
under 2 GB, a module only after its own imports. Run from the repository root:

    python3 scripts/check-dependents.py Categories.Internal.Proof.Named.Core
    python3 scripts/check-dependents.py --all

--all checks every module, as make check does one at a time. The modules of
lib/agda-logic are checked from there, where Agda rejects an import from src/."""
import re,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
TOP=Path.cwd(); LOGIC=TOP/'lib'/'agda-logic'
if not (LOGIC/'src').exists(): sys.exit("lib/agda-logic is empty: run 'git submodule update --init'")
R=[TOP/'src',LOGIC/'src']
I=re.compile(r'^\s*(?:open\s+)?import\s+([^\s;()]+)',re.M)
mods={'.'.join(p.relative_to(r).with_suffix('').parts):p for r in R for p in r.rglob('*.agda')}
imp={m:{x for x in I.findall(re.sub('--.*','',p.read_text())) if x in mods} for m,p in mods.items()}
memo={}
def dep(m):
    if m not in memo: memo[m]= sys.argv[1]=='--all' or m==sys.argv[1] or any([dep(x) for x in imp[m]])
    return memo[m]
# Everything.agda needs more than 2 GB (see scripts/check-each.py).
todo={m for m in mods if dep(m) and m!='Everything'}; total=len(todo); done=set(); bad=[]
def run(m):
    t=time.time(); r=subprocess.run(['agda','+RTS','-M2G','-c','-RTS','--safe',str(mods[m])],cwd=LOGIC if LOGIC in mods[m].parents else TOP,capture_output=True,text=True)
    return m,r.returncode,time.time()-t,r.stdout+r.stderr
todo0=set(todo)
with ThreadPoolExecutor(4) as ex:
    live=set()
    while todo or live:
        if not bad:
            for m in sorted(todo):
                if len(live)<4 and not ((imp[m]&todo0)-done): todo.discard(m); live.add(ex.submit(run,m))
        if not live: break
        fin,live=wait(live,return_when=FIRST_COMPLETED)
        for f in fin:
            m,c,t,o=f.result(); done.add(m); print(f'{"ok  " if c==0 else "FAIL"} {t:6.1f}s {m}',flush=True)
            if c: bad.append(m); print(o)
print(f'{len(done)}/{total} checked, {len(bad)} failed'); sys.exit(bool(bad))
