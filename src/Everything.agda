{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Every module, through three aggregates.
--
-- Checking this module in one Agda process needs more than the 2 GB
-- limit of PLAN.md §1a (2.24 GB once the trigonometry modules were added), so `make check` and
-- `make progress` start from the three aggregates instead, each of which
-- stays under it:
--   Everything.Abstract     Data.Real.*   (about 1.1 GB)
--   Everything.Categorical  Categories.*  (about 1.5 GB)
--   Everything.Setoids      Reals.*       (about 1.7 GB)
-- This module is used only to render the HTML (`make html RAMLIMIT=0`).
------------------------------------------------------------------------

module Everything where

import Everything.Abstract
import Everything.Categorical
import Everything.Setoids
