-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Internal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel

/-!
## Bridges to explicit representing sequences
-/







open Transfer GermKit

theorem exists_rep_hy {α : Type u} (x : Hy α) :
    ∃ j, ∃ y : Sample → α, Rep j x y :=
  let ⟨_,_,h⟩ := g_surj _ (germEquiv _ x)
  ⟨_,_,rep_hy.mpr h.symm⟩

theorem pair_rep_hy {α : Type u} {β : Type v} (x : Hy α) (y : Hy β) :
    ∃ j, ∃ a : Sample → α, ∃ b : Sample → β, Rep j x a ∧ Rep j y b :=
  let ⟨_,_,_,h,g⟩ := pair_surj (germEquiv _ x) (germEquiv _ y)
  ⟨_,_,_,rep_hy.mpr h.symm,rep_hy.mpr g.symm⟩

theorem Rep.unique {j : Stage} {I : Obj.{u}} {x z : I} {α : Sample → Type u} {y : ∀ i, α i}
    (hx : Rep j x y) (hz : Rep j z y) :
    x = z :=
  payload_inj (hx.trans hz.symm)

/-- Distinguished infinite hypernatural. -/
def idx : ℕˢ := germ .first Sample.idx

def atIndex (p : ℕ → Prop) (n : ℕˢ) := Prog.readProp ((_ : PUnit.{1}) × ℕ) (fun ρ => p (delta% ρ.2)) (Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Prog.empty n)

theorem atIndex_idx (p : ℕ → Prop) :
    atIndex p idx ↔ ∀ᶠ i in full, p i.idx := by
  have h : Rep .first idx Sample.idx := rep_germ _ _
  change Tr .first _ (fun i => p i.idx)
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ Sample.idx (@Prog.models_empty Stage.first) h
   exact Prog.tr_readProp _ (fun ρ => p ρ.2) _ _ q1)

end OAI.NumberTheory.RankCircuits.NSA
