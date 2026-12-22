{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Read an element-level lemma's type as a lemma of the proof language.
--
--   generate (gap F)
--
-- The arguments of type Δ ⇒ X become the context, the relation
-- arguments the antecedent, the result the consequent, and the proof is
-- the element lemma applied to the environment.  The macro emits only
-- constructors of the small syntax below (plus the lemma itself), so it
-- needs no names from the user's module; Agda then checks the result.
--
-- Operations are recognised by name; see `op`.
------------------------------------------------------------------------

module Generate where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Char.Base using (Char)
open import Data.Char using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; reverse; length; map; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_)
import Data.Nat
open import Reflection.AST.Show using (showTerm)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.String.Base using (String; toList)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary.Decidable using (does)
open import Agda.Builtin.Reflection
  using (TC; Name; Arg; arg; Abs; abs; Visibility; visible; arg-info; modality; relevant; quantity-ω;
         primShowQName; inferType; unify; unknown; typeError; strErr; bindTC; returnTC)
  renaming (Term to RTerm)
open import Reflection.AST.Term using (var; con; def; lam; pi)

private
  pure : ∀ {a} {A : Set a} → A → TC A
  pure = returnTC

  infixl 1 _>>=ᵀ_
  _>>=ᵀ_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
  _>>=ᵀ_ = bindTC

-- The syntax the macro writes. The user's module interprets it.
data Sort : Set where
  cˢ nˢ qˢ : Sort

data Ex : Set where
  varᵉ : ℕ → Ex                         -- variable, counted from the outside
  addᵉ subᵉ mulᵉ qaddᵉ qsubᵉ : Ex → Ex → Ex
  negᵉ ιᵉ sucᵉ invᵉ hatᵉ : Ex → Ex
  zeroᵉ oneᵉ : Ex
  fracᵉ : Ex → Ex → Ex → Ex

data Pr : Set where
  topᵉ : Pr
  ltᵉ eqᵉ : Ex → Ex → Pr
  andᵉ : Pr → Pr → Pr

private
  prefix : List Char → List Char → Bool
  prefix []       _        = true
  prefix (_ ∷ _)  []       = false
  prefix (a ∷ as) (b ∷ bs) = does (a ≟ b) ∧ prefix as bs

  ends : String → Name → Bool
  ends s n = prefix (reverse (toList s)) (reverse (toList (primShowQName n)))

  vis : List (Arg RTerm) → List RTerm
  vis [] = []
  vis (arg (arg-info visible _) t ∷ as) = t ∷ vis as
  vis (_ ∷ as) = vis as

  -- The last k visible arguments (earlier ones are module parameters).
  lastⱽ : ℕ → List (Arg RTerm) → List RTerm
  lastⱽ k as = drop (length (vis as) ∸ k) (vis as)

  v : RTerm → Arg RTerm
  v = arg (arg-info visible (modality relevant quantity-ω))

  con₀ : Name → RTerm
  con₀ c = con c []

  con₁ : Name → RTerm → RTerm
  con₁ c x = con c (v x ∷ [])

  con₂ : Name → RTerm → RTerm → RTerm
  con₂ c x y = con c (v x ∷ v y ∷ [])

  nat : ℕ → RTerm
  nat zero    = con₀ (quote zero)
  nat (suc n) = con₁ (quote suc) (nat n)

  list : List RTerm → RTerm
  list []       = con₀ (quote List.[])
  list (x ∷ xs) = con₂ (quote List._∷_) x (list xs)

  -- name suffix, arity, constructor
  data Op : Set where
    op0 : Name → Op
    op1 : Name → Op
    op2 : Name → Op
    op3 : Name → Op

  table : List (String × Op)
  table =
      (".F._+_" , op2 (quote addᵉ))  ∷ (".F._-_" , op2 (quote subᵉ))  ∷ (".F._·_" , op2 (quote mulᵉ))
    ∷ (".Q._+_" , op2 (quote qaddᵉ)) ∷ (".Q._-_" , op2 (quote qsubᵉ))
    ∷ (".F.-_"  , op1 (quote negᵉ))  ∷ (".F.0#"  , op0 (quote zeroᵉ)) ∷ (".F.1#"  , op0 (quote oneᵉ))
    ∷ (".ι"     , op0 (quote ιᵉ))    ∷ (".suc"   , op1 (quote sucᵉ))
    ∷ (".invℚ"  , op1 (quote invᵉ))  ∷ (".frac"  , op3 (quote fracᵉ)) ∷ (".⌜_⌝"  , op1 (quote hatᵉ))
    ∷ []

  find : Name → List (String × Op) → Maybe Op
  find n [] = nothing
  find n ((s , o) ∷ t) = if ends s n then just o else find n t

  look : List (Maybe ℕ) → ℕ → Maybe ℕ
  look []      _       = nothing
  look (x ∷ _) zero    = x
  look (_ ∷ t) (suc i) = look t i

  -- env: for each binder passed, newest first, its context position
  fail : ∀ {a} {A : Set a} → String → RTerm → TC A
  fail s t = typeError (strErr "generate: " ∷ strErr s ∷ strErr (showTerm t) ∷ [])

  -- Terms. Fuel bounds the depth of the term.
  ex : ℕ → List (Maybe ℕ) → RTerm → TC RTerm
  ex zero    env t = fail "term too deep: " t
  ex (suc k) env t@(var i []) with look env i
  ... | just l  = pure (con₁ (quote varᵉ) (nat l))
  ... | nothing = fail "not an element variable: " t
  ex (suc k) env t@(def f as) =
    if ends "._∘_" f then comp (lastⱽ 2 as) else sym (find f table)
    where
    sym : Maybe Op → TC RTerm
    sym (just (op0 c)) = pure (con₀ c)
    sym (just (op1 c)) with lastⱽ 1 as
    ... | a ∷ [] = ex k env a >>=ᵀ λ a → pure (con₁ c a)
    ... | _      = fail "arity: " t
    sym (just (op2 c)) with lastⱽ 2 as
    ... | a ∷ b ∷ [] = ex k env a >>=ᵀ λ a → ex k env b >>=ᵀ λ b → pure (con₂ c a b)
    ... | _          = fail "arity: " t
    sym (just (op3 c)) with lastⱽ 3 as
    ... | a ∷ b ∷ d ∷ [] = ex k env a >>=ᵀ λ a → ex k env b >>=ᵀ λ b → ex k env d >>=ᵀ λ d →
                           pure (con c (v a ∷ v b ∷ v d ∷ []))
    ... | _              = fail "arity: " t
    sym nothing = fail "unknown operation: " t
    -- f ∘ x, for an operation f applied to an element
    comp : List RTerm → TC RTerm
    comp (def g _ ∷ x ∷ []) with find g table
    ... | just (op0 c) = ex k env x >>=ᵀ λ x → pure (con₁ c x)
    ... | _            = fail "unknown map: " t
    comp _ = fail "composite: " t
  ex (suc k) env t = fail "term: " t

  depth : ℕ
  depth = 100

  -- Propositions: <, ≈ and ×.
  pr : ℕ → List (Maybe ℕ) → RTerm → TC RTerm
  pr zero    env t = fail "proposition too deep: " t
  pr (suc k) env t@(def f as) =
    if ends ".Σ" f then conj (vis as) else
    if ends "._×_" f then prod (lastⱽ 2 as) else
    if ends ".F._<_" f then rel (quote ltᵉ) (lastⱽ 2 as) else
    if ends "._≈_" f then rel (quote eqᵉ) (lastⱽ 2 as) else fail "relation: " t
    where
    rel : Name → List RTerm → TC RTerm
    rel c (a ∷ b ∷ []) = ex depth env a >>=ᵀ λ a → ex depth env b >>=ᵀ λ b → pure (con₂ c a b)
    rel _ _ = fail "arity: " t
    prod : List RTerm → TC RTerm
    prod (a ∷ b ∷ []) = pr k env a >>=ᵀ λ a → pr k env b >>=ᵀ λ b → pure (con₂ (quote andᵉ) a b)
    prod _ = fail "product: " t
    conj : List RTerm → TC RTerm
    conj (a ∷ lam _ (abs _ b) ∷ []) =
      pr k env a >>=ᵀ λ a → pr k (nothing ∷ env) b >>=ᵀ λ b → pure (con₂ (quote andᵉ) a b)
    conj _ = fail "conjunction: " t
  pr (suc k) env t = fail "proposition: " t

  sortOf : RTerm → TC (Maybe Sort)
  sortOf t@(def f as) =
    if ends ".Obj" f then pure nothing else
    if ends "._⇒_" f then obj (lastⱽ 1 (reverse (drop 0 (reverse as)))) else pure nothing
    where
    obj : List RTerm → TC (Maybe Sort)
    obj _ with reverse as
    ... | arg _ (def g bs) ∷ _ =
          if ends ".N" g then pure (just nˢ) else
          if ends ".OrderedField._.Carrier" g then pure (just cˢ) else
          if ends ".Carrier" g then pure (just (carrier (reverse bs))) else fail "object: " t
      where
      carrier : List (Arg RTerm) → Sort
      carrier (arg _ (def h _) ∷ _) = if ends "commutativeRing" h then cˢ else qˢ
      carrier _ = qˢ
    ... | _ = fail "object: " t
  sortOf _ = pure nothing

  -- What the walk over the type collects: the context, the hypotheses,
  -- and each binder (its visibility, and whether it is a variable or a
  -- hypothesis).
  data Binder : Set where
    elemᵇ : Visibility → ℕ → Binder
    hypᵇ  : Visibility → ℕ → Binder
    skipᵇ : Visibility → Binder    -- the stage

  record Acc : Set where
    constructor acc
    field
      env   : List (Maybe ℕ)
      sorts : List Sort          -- newest first
      hyps  : List RTerm         -- newest first
      bs    : List Binder        -- newest first

  sortTm : Sort → RTerm
  sortTm cˢ = con₀ (quote cˢ)
  sortTm nˢ = con₀ (quote nˢ)
  sortTm qˢ = con₀ (quote qˢ)

  walk : ℕ → Acc → RTerm → TC (Acc × RTerm)
  walk zero    _ t = fail "too many arguments: " t
  walk (suc k) a@(acc env ss hs bs) t@(pi (arg (arg-info vi _) dom) (abs _ cod)) =
    sortOf dom >>=ᵀ λ
      { (just s) → walk k (acc (just (length ss) ∷ env) (s ∷ ss) hs (elemᵇ vi (length ss) ∷ bs)) cod
      ; nothing  → other dom }
    where
    other : RTerm → TC (Acc × RTerm)
    other (def f _) =
      if ends ".Obj" f
      then walk k (acc (nothing ∷ env) ss hs (skipᵇ vi ∷ bs)) cod
      else (pr depth env dom >>=ᵀ λ p →
            walk k (acc (nothing ∷ env) ss (p ∷ hs) (hypᵇ vi (length hs) ∷ bs)) cod)
    other _ = fail "argument: " dom
  walk (suc k) a t = pure (a , t)

  -- The proof: λ ρ h → L ..., reading ρ and h by projections.
  fsts : ℕ → RTerm → RTerm
  fsts zero    t = t
  fsts (suc n) t = fsts n (def (quote proj₁) (v t ∷ []))

  snds : ℕ → RTerm → RTerm
  snds zero    t = t
  snds (suc n) t = snds n (def (quote proj₂) (v t ∷ []))

  argsOf : ℕ → ℕ → List Binder → List (Arg RTerm)
  argsOf n m [] = []
  argsOf n m (skipᵇ vi ∷ bs) =
    arg (arg-info vi (modality relevant quantity-ω)) unknown ∷ argsOf n m bs
  -- ρ is (((tt , x₀) , x₁) , …): variable l is n-1-l steps in.
  argsOf n m (elemᵇ vi l ∷ bs) =
    arg (arg-info vi (modality relevant quantity-ω))
        (def (quote proj₂) (v (fsts (n ∸ suc l) (var 1 [])) ∷ [])) ∷ argsOf n m bs
  -- h is (h₀ , (h₁ , …)).
  argsOf n m (hypᵇ vi j ∷ bs) =
    arg (arg-info vi (modality relevant quantity-ω))
        (if does (Data.Nat._≟_ (suc j) m)
         then snds j (var 0 [])
         else def (quote proj₁) (v (snds j (var 0 [])) ∷ [])) ∷ argsOf n m bs

  conjs : List RTerm → RTerm
  conjs []           = con₀ (quote topᵉ)
  conjs (p ∷ [])     = p
  conjs (p ∷ q ∷ ps) = con₂ (quote andᵉ) p (conjs (q ∷ ps))

  -- The lemma term sits under the two binders ρ and h: weaken it by
  -- requiring it to be a definition applied to variables.
  wk2 : List (Arg RTerm) → List (Arg RTerm)
  wk2 [] = []
  wk2 (arg i (var x as) ∷ t) = arg i (var (suc (suc x)) as) ∷ wk2 t
  wk2 (a ∷ t) = a ∷ wk2 t

  head : RTerm → List (Arg RTerm) → TC RTerm
  head (def f as) more = pure (def f (wk2 as ++ more))
  head t _ = fail "give a definition applied to variables, not " t

-- The lemma is built by the user's function (it mentions their ⊨): of
-- the context (newest first), antecedent, consequent and proof.
macro
  generate : RTerm → RTerm → RTerm → TC ⊤
  generate mk lemmaTm hole =
    inferType lemmaTm >>=ᵀ λ ty →
    walk depth (acc [] [] [] []) ty >>=ᵀ λ
      { (acc env ss hs bs , res) →
          pr depth env res >>=ᵀ λ cons →
          head lemmaTm (argsOf (length ss) (length hs) (reverse bs)) >>=ᵀ λ body →
          apply mk ( v (list (map sortTm ss))
                   ∷ v (conjs (reverse hs))
                   ∷ v cons
                   ∷ v (lam visible (abs "ρ" (lam visible (abs "h" body))))
                   ∷ [] ) >>=ᵀ unify hole }
    where
    apply : RTerm → List (Arg RTerm) → TC RTerm
    apply (def f as) more = pure (def f (as ++ more))
    apply t _ = fail "give a definition, not " t
