-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw

public section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth Scale

/-!
# `rtrop`

Variant of `trop` aiming to combine residue-field and hyperreal reasoning.
Fixes the solver field to the hyperreals. Translates comparisons of residues
to comparisons of their values, and adds a gap law (different residues
are not close) for each such comparison.
-/

namespace RTrop

variable {G : Scale}

theorem eq (x y : G.R) : (x = y) ↔ x.val = y.val := R.val_eq.symm
theorem le (x y : G.R) : (x ≤ y) ↔ x.val ≤ y.val := .rfl
theorem lt (x y : G.R) : (x < y) ↔ x.val < y.val := .rfl
theorem ge (x y : G.R) : (x ≥ y) ↔ y.val ≤ x.val := .rfl
theorem gt (x y : G.R) : (x > y) ↔ y.val < x.val := .rfl
theorem grow (g x y : G.R) :
    (x ≼ₐ[g] y) ↔ x.val ≼ₐ[g.val] y.val := .rfl

theorem val_nsmul (n : ℕ) (x : G.R) : (n • x).val = n • x.val := rfl

end RTrop















end OAI.NumberTheory.RankCircuits.NSA
