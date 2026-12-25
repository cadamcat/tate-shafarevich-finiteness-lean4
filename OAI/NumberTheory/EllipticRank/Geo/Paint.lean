-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Population

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Hue

instance : Nonempty Hue := ⟨red⟩

def tag : Hue → Tag
  | red => 2
  | blue => 3
  | mark => 4
  | fog => 5

theorem inj : Function.Injective tag := by intro a b; cases a <;> cases b <;> decide

theorem ne_zero (i) : tag i ≠ 0 := by cases i <;> decide
theorem ne_one (i) : tag i ≠ 1 := by cases i <;> decide

theorem cases_tag (j : Tag) : j = 0 ∨ j = 1 ∨ ∃ i, tag i = j := by
  revert j
  decide

def stripe (i : Hue) : Tags := fun j => if j = i.tag then 1 else 0

@[simp] theorem stripe_self (i) : stripe i (tag i) = 1 := if_pos rfl
@[simp] theorem stripe_zero (i) : stripe i 0 = 0 := if_neg (ne_zero i).symm

end Hue

namespace Layer

/-- Hub tags including layer parity. -/
def paint (j : Layer p) : Tags :=
  fun i => if i = Hue.red.tag then (j.val % 2 : ℕ) else 0

@[simp] theorem paint_zero (j : Layer p) : j.paint 0 = 0 :=
  if_neg Hue.red.ne_zero.symm

@[simp] theorem paint_one (j : Layer p) : j.paint 1 = 0 :=
  if_neg Hue.red.ne_one.symm

theorem paint_bound (j : Layer p) (i) : |j.paint i| ≤ p.e.d := by
  have : j.val % 2 ≤ 1 := by omega
  unfold paint; split
  · exact (show _ ≤ (1:ℝ) by rw [abs_of_nonneg (by positivity)]; exact_mod_cast this).trans
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : ℝ := Nat.cast (Stage.e p).d
           let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
           have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
           have q5 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 100 100 q4
           have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
           have q8 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 50 50 q4
           have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
           have q11 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 25 25 q4
           have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
           have q14 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 24 1 q4
           have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
           have q17 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 12 12 q4
           have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
           have q20 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 6 q4
           have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
           have q23 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q4
           have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
           have q26 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q4
           have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
           have q29 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q4
           have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
           let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
           have q33 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q32
           let q35 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
           let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
           have q37 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q36
           have q38 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
           have q39 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl
           have q40 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
           have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q4 rfl
           have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
             (⟨5, 0, 0⟩) rfl
           have q43 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
           have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q4 rfl
           have q45 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
             (⟨4, 0, 0⟩) rfl
           have q46 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q38 q38 q40 q40 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q4 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
             (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q38 q38 q40 q40 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q4 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q43 q43 q44 q45
           have q47 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q46 q38 q39 q40 q41 q42
           have q48 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl
           have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q4 rfl
           have q50 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩)
             (⟨10, 0, 0⟩) rfl
           have q51 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q47 q47 q48 q48 q49 q50
           have q52 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl
           have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q4 rfl
           have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩)
             (⟨20, 0, 0⟩) rfl
           have q55 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q51 q51 q52 q52 q53 q54
           have q56 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl
           have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q4 rfl
           have q58 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩)
             (⟨40, 0, 0⟩) rfl
           have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q55 q55 q56 q56 q57 q58
           have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
           have q61 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q36 (RankCircuits.Cash.Proof.leaf
             ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q36 q60 (@RankCircuits.Cash.Proof.azl ℝ q3 q36)
           have q62 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1099511627776, 0, 0⟩) rfl
           have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q4 rfl
           have q64 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
           have q65 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q62 q63 (RankCircuits.Cash.L.packD _ _ q64)
           have q66 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1099511627775⟩) rfl
           have q67 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)
           have q68 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2)
           have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q4 rfl
           have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q69
           have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q70 q44
           have q72 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q41
           have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q49
           have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q73 q53
           have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q57
           have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
           have q77 := @RankCircuits.Cash.Proof.ajs ℝ q3 q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
           have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q67 (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q76) q77
           have q79 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 (Stage.lower p)
           have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q81 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
           have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q80 q81
           have q83 := RankCircuits.Cash.L.negD _ _ 5 q82 (RankCircuits.Cash.L.packD _ _ q79)
           have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q4 rfl
           have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q35) rfl
           have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
           have q87 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q66 q86 q83
           have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q35 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
           have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q88 q89 q81
           have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q4 rfl
           have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q35) rfl
           have q93 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q36
           have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93
           have q95 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q62 q94 (RankCircuits.Cash.L.negD _ _ _ q90 q87)
           have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩)
             (⟨40, 0, 0⟩) rfl
           let q97 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
           let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97
           have q99 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q96 (@RankCircuits.Cash.Proof.azr ℝ q3 q98)
           have q100 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q98 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
           have q102 := fun (q34 : RankCircuits.Cash.L.D q36 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 q59 q61 q99 _ _ _ _ q34 q65 q95 q100 (@Eq.refl Bool true)
           have q103 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Stage.N p)
           have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q105 := @RankCircuits.Cash.Proof.aj ℝ q3 q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
           have q106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q67 (RankCircuits.Cash.Proof.normNeg _ _ _ q103 q104) q105
           have q107 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q106 (Stage.cast_N p)
           have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q109 := @RankCircuits.Cash.Proof.left1 ℝ _ q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q32 RankCircuits.Cash.Proof.z q36 q108
             (@RankCircuits.Cash.Proof.azr ℝ q3 q36)
           let q110 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
           have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q112 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.azl ℝ q3 q98)
           have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q115 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97) (RankCircuits.Cash.Proof.leaf
             ⟨0, 1, 0⟩ q110) q98 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q113 q114 q81
           have q116 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97))
           have q118 := fun (q31 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 q33 q109 q112 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q102) q31 (RankCircuits.Cash.L.packD _ _ q107)
             (RankCircuits.Cash.L.negD _ _ _ q115 q116) (@Eq.refl Bool true)
           have q120 := fun (q28 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _
             (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q28 rfl
           have q122 := fun (q25 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _
             (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q118) q25 rfl
           have q124 := fun (q22 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _
             (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q22 rfl
           have q126 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _
             (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q19 rfl
           have q128 := fun (q16 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _
             (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q16 rfl
           have q130 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 25 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _
             (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q118) q13 rfl
           have q132 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 50 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _
             (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q10 rfl
           have q134 := fun (q7 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 100 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ _
             (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q132) q7 rfl
           let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps)
           have q137 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q136
           let q139 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
           let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q139
           have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q143 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q142
           have q144 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q139)
           have q145 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q143 q144
           have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q88 q152 q81
           have q159 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q103) q30
           have q160 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q159 q103 q27
           have q161 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q160 q24
           have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q161 q21
           have q163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q18
           have q164 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q163 q103 q15
           have q165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q12
           have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q165 q9
           have q167 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q166 q6
           have q168 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q167 q143 (@RankCircuits.Cash.Proof.aj ℝ _ q136 _)
           have q169 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q168 (Stage.cast_d p)
           have q170 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q140
           have q171 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azr ℝ q3 q136)
           let q172 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q140) 1 RankCircuits.Cash.Proof.eps
           have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q136) 1 RankCircuits.Cash.Proof.eps)
           have q175 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q173 (@RankCircuits.Cash.Proof.azr ℝ q3 q174)
           have q176 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q174 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172))
           have q180 := fun (q1 : ¬1 ≤ q2) => have q151 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q143
             (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q154 := (RankCircuits.Cash.L.negD _ _ 1 q153 (RankCircuits.Cash.L.packD _ _ q151) :); have q156 := (fun (q149 : 1 ≤ q2) =>
             have q150 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ q140 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
             (@RankCircuits.Cash.Proof.normOne ℝ _) q88) (@RankCircuits.Cash.Proof.ajs ℝ _ q140 _)) q149 :); have q155 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q150) q154 :);
             (RankCircuits.Cash.L.botD _ q155 :) :); have q158 := (fun (q138 : RankCircuits.Cash.L.D q140 3) => have q148 := (fun (q141 : q2 = 0) =>
             have q146 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q145 q141 :); have q147 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q146)
             (@RankCircuits.Cash.L.negD ℝ _ q140 _ 3 q142 q138) :); (RankCircuits.Cash.L.botD _ q147 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap ((Stage.e p).d)) q148 q156 :) :); have q178 := (fun
             (q135 : RankCircuits.Cash.L.D q136 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q137 q170 q171 q175 _ _ 4 _ q135 (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.packD _ _ q169) q176
             (@Eq.refl Bool true) :); (RankCircuits.Cash.L.Product.conflict _ _ _ q6 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q178) rfl :)
           exact Classical.byContradiction q180))
  · simp

theorem paint_next (j : Layer p) (h) : |(j.next h).paint Hue.red.tag - j.paint Hue.red.tag| = 1 := by
  rw [paint,paint,if_pos rfl,if_pos rfl]
  have : (j.next h).val = j.val + 1 := rfl
  have z : ((j.next h).val % 2 : ℕ) = 0 ∧ j.val%2 = 1 ∨
      ((j.next h).val % 2 : ℕ) = 1 ∧ j.val%2 = 0 := by omega
  rcases z with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> norm_num

end Layer

namespace Shape

variable (s : Shape p)

/-- Stage tags including counts. -/
def paint : Tags := fun j =>
  if j=0 then 0 else if j=1 then 1 else s.n (Function.invFun Hue.tag j)

@[simp] theorem paint_zero : s.paint 0 = 0 := if_pos rfl

@[simp] theorem paint_one : s.paint 1 = 1 := by simp [paint]

@[simp] theorem paint_tag (i : Hue) : s.paint i.tag = s.n i := by
  rw [paint,if_neg i.ne_zero,if_neg i.ne_one,Function.leftInverse_invFun Hue.inj]

theorem paint_bound (i) : |s.paint i| ≤ p.e.d := by
  unfold paint; split_ifs <;> (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q3 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 ((Stage.e p).d)
                                  have q4 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                    (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q3
                                  have q6 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q2 0)
                                  have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|0|)) q8
                                  have q10 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))
                                  have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q9 q10
                                  have q19 := fun (q5 : @RankCircuits.Cash.L.D ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)) (nat_lit 3)) => have q14 := (fun (q7 : @Eq ℝ
                                    (|0|) 0) => have q12 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q11 q7 :); have q13 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q12)
                                    (@RankCircuits.Cash.L.negD ℝ _ _ _ 3 q8 q5) :); (RankCircuits.Cash.L.botD _ q13 :) :); have q18 := (fun (q15 : @Eq ℝ (|0|) (-0)) =>
                                    have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                    (@RankCircuits.Cash.Proof.normZero ℝ q2) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q9 q10) q15 :); have q17 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q16)
                                    (@RankCircuits.Cash.L.negD ℝ _ _ _ 3 q8 q5) :); (RankCircuits.Cash.L.botD _ q17 :) :); (Or.elim (And.right (And.right q6)) q14 q18 :)
                                  have q20 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.e p).d)
                                  have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q22 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                    (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps))
                                  have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|0|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q21) q22
                                  have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q26 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                  have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q8 q25 q26
                                  have q29 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps))
                                  have q30 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log |0|)
                                  have q31 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|0|)) q30
                                  have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q33 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps))
                                  have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log |0|) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q35 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                                  have q36 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                    (Real.log |0|) 1 RankCircuits.Cash.Proof.eps)))
                                  have q38 := fun (q1 : @Not (@LE.le ℝ _ (|0|) (Nat.cast (Stage.e p).d))) => have q24 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                    have q28 := (RankCircuits.Cash.L.negD _ _ 1 q27 (RankCircuits.Cash.L.packD _ _ q24) :);
                                    (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q29 q31 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q32 q33) (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q34 q35) 5 _ 2 _ (RankCircuits.Cash.L.packD _ _ q4)
                                       (RankCircuits.Cash.L.refute _ _ q19) q28 q36 (@Eq.refl Bool true) :)
                                  exact Classical.byContradiction q38)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : ℝ := Nat.cast (Stage.e p).d
                                  let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q5 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q4 1)
                                  have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|1|)) q7
                                  have q9 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                    (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps))
                                  have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q8 q9
                                  have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q15
                                  have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 q8 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q20 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                  have q22 := And.left (And.right (RankCircuits.Cash.L.Rules.abs 1))
                                  have q24 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q16 q24
                                  have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                  have q28 := RankCircuits.Cash.L.weaken _ 1 3 rfl (RankCircuits.Cash.L.packD _ _ q27)
                                  have q30 := fun (q23 : @Eq ℝ 1 0) => have q26 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q25 q23 :); have q29 := (RankCircuits.Cash.L.intersect _ 4 3
                                    (RankCircuits.Cash.L.packD _ _ q26) (RankCircuits.Cash.L.negD _ _ _ q15 q28) :); (RankCircuits.Cash.L.botD _ q29 :)
                                  have q35 := fun (q21 : @RankCircuits.Cash.L.D ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps)) (nat_lit 6)) => have q34 := (fun
                                    (q31 : @LT.lt ℝ _ 0 (|1|)) => have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4
                                    (|1|)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q31 :);
                                    have q33 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q32) q21 :); (RankCircuits.Cash.L.botD _ q33 :) :); (Or.elim q22 q30 q34 :)
                                  have q36 := RankCircuits.Cash.L.negD _ _ 1 q15 (RankCircuits.Cash.L.packD _ _ q27)
                                  have q38 := fun (q19 : @RankCircuits.Cash.L.D ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps))) (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkGiven ℝ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|1|)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (RankCircuits.Cash.L.linkNeg _ _ _ q20 q15) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q15
                                    (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 2 _ _ (RankCircuits.Cash.L.refute _ _ q35) q36 q19 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                  have q39 := @RankCircuits.Cash.L.weaken ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps))) 1 3 rfl (RankCircuits.Cash.L.refute _ _ q38)
                                  have q40 := RankCircuits.Cash.L.negD _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 q7 (@RankCircuits.Cash.Proof.azl ℝ _ _)) q39
                                  have q42 := fun (q14 : @Eq ℝ (|1|) (-1)) => have q18 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q17 q14 :); have q41 := (RankCircuits.Cash.L.intersect _ 4 3
                                    (RankCircuits.Cash.L.packD _ _ q18) q40 :); (RankCircuits.Cash.L.botD _ q41 :)
                                  have q43 := fun (q3 : @RankCircuits.Cash.L.D ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                    (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps))) (nat_lit 3)) => have q13 := (fun (q6 : @Eq ℝ (|1|) 1) =>
                                    have q11 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q10 q6 :); have q12 := (RankCircuits.Cash.L.intersect _ 4 _ (RankCircuits.Cash.L.packD _ _ q11) q3 :);
                                    (RankCircuits.Cash.L.botD _ q12 :) :); (Or.elim (And.right (And.right q5)) q13 q42 :)
                                  have q44 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                    (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q43)
                                  let q45 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                  have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q47 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q46
                                  have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                                  have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|1|)) q47 q48
                                  let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                  have q57 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps))
                                  have q58 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q56
                                  have q60 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                  have q61 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 100 100 q60
                                  have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                  have q64 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 50 50 q60
                                  have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                  have q67 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 25 25 q60
                                  have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                  have q70 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 24 1 q60
                                  have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                                  have q73 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 12 12 q60
                                  have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                  have q76 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 6 q60
                                  have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                                  have q79 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q60
                                  have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                  have q82 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q60
                                  have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                  have q85 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q60
                                  have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                  have q88 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                                  have q90 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have q91 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
                                  have q92 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                  have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q60 rfl
                                  have q94 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                  have q95 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                  have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q60 rfl
                                  have q97 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                  have q98 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q90 q90 q92 q92 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q60 rfl)
                                    (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q90 q90 q92 q92 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q60 rfl)
                                    (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q95 q95 q96 q97
                                  have q99 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q98 q90 q91 q92 q93 q94
                                  have q100 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl
                                  have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q60 rfl
                                  have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                  have q103 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q99 q99 q100 q100 q101 q102
                                  have q104 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl
                                  have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q60 rfl
                                  have q106 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                  have q107 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q103 q103 q104 q104 q105 q106
                                  have q108 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl
                                  have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q60 rfl
                                  have q110 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                  have q111 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q107 q107 q108 q108 q109 q110
                                  have q112 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1099511627776, 0, 0⟩) rfl
                                  have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q60 rfl
                                  have q114 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q112 q113 (RankCircuits.Cash.L.packD _ _ q27)
                                  have q115 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1099511627775⟩) rfl
                                  have q116 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)
                                  have q117 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2)
                                  have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q60 rfl
                                  have q119 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q117 q118
                                  have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q119 q96
                                  have q121 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q93
                                  have q122 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q121 q101
                                  have q123 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q105
                                  have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q123 q109
                                  have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                  have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q116 (RankCircuits.Cash.Proof.normNeg _ _ _ q124 q125) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                  have q127 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q126 (Stage.lower p)
                                  have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                  have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q130 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                  have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q128 q129 q130
                                  have q132 := RankCircuits.Cash.L.negD _ _ 5 q131 (RankCircuits.Cash.L.packD _ _ q127)
                                  have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q60 rfl
                                  have q134 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps)
                                  have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) q134 rfl
                                  have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q135 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q137 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q115 q136 q132
                                  have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                  have q139 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q138 q130
                                  have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q60 rfl
                                  have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                                  have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q143 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q112 q142 (RankCircuits.Cash.L.negD _ _ _ q139 q137)
                                  have q144 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))
                                  have q145 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))
                                  have q146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q128 q145
                                  have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                  have q148 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                                  have q149 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q147 q148
                                  have q150 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                    (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                  have q152 := fun (q89 : RankCircuits.Cash.L.D (K := ℝ) (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Nat.cast p.n)
                                    (nat_lit 1) RankCircuits.Cash.Proof.eps)) (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q144 q111 q146 q149 _ _ _ _ q89 q114 q143 q150 (@Eq.refl Bool true)
                                  have q153 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Stage.N p)
                                  have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q155 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q116 (RankCircuits.Cash.Proof.normNeg _ _ _ q153 q154) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                  have q156 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q155 (Stage.cast_N p)
                                  have q157 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q157 q129 q130
                                  have q159 := RankCircuits.Cash.L.negD _ _ 4 q158 (RankCircuits.Cash.L.packD _ _ q156)
                                  have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q154 q160 q130
                                  have q162 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q157 q145
                                  have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                    (Stage.N p) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q164 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q163 q148
                                  have q165 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                    (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                                  have q167 := fun (q87 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q144 q88 q162 q164 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q152) q87 (RankCircuits.Cash.L.negD _ _ 4 q161 q159) q165 (@Eq.refl Bool true)
                                  have q169 := fun (q84 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q86 _ _ _ (RankCircuits.Cash.L.refute _ _ q167) (RankCircuits.Cash.L.refute _ _ q167) q84 rfl
                                  have q171 := fun (q81 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q83 _ _ _ (RankCircuits.Cash.L.refute _ _ q169) (RankCircuits.Cash.L.refute _ _ q167) q81 rfl
                                  have q173 := fun (q78 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q171) (RankCircuits.Cash.L.refute _ _ q171) q78 rfl
                                  have q175 := fun (q75 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q173) (RankCircuits.Cash.L.refute _ _ q173) q75 rfl
                                  have q177 := fun (q72 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q175) (RankCircuits.Cash.L.refute _ _ q175) q72 rfl
                                  have q179 := fun (q69 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 25 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _ (RankCircuits.Cash.L.refute _ _ q177) (RankCircuits.Cash.L.refute _ _ q167) q69 rfl
                                  have q181 := fun (q66 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 50 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q179) (RankCircuits.Cash.L.refute _ _ q179) q66 rfl
                                  have q183 := fun (q63 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 100 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q181) (RankCircuits.Cash.L.refute _ _ q181) q63 rfl
                                  have q185 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps)) 6) =>
                                    RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _ (RankCircuits.Cash.L.refute _ _ q183) (RankCircuits.Cash.L.refute _ _ q183) q59 rfl
                                  have q186 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q153) q86
                                  have q187 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q186 q153 q83
                                  have q188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q187 q80
                                  have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q77
                                  have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q189 q74
                                  have q191 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q190 q153 q71
                                  have q192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q68
                                  have q193 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q192 q65
                                  have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q62
                                  have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q194 q47 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q196 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q195 (Stage.cast_d p)
                                  have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q198 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps))
                                  have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q197 q198
                                  have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q56) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q201 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                    (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                                  have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
                                  have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q56) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                    (Stage.N p) 200 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q204 q130
                                  have q206 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q56) 1 RankCircuits.Cash.Proof.eps))
                                    (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                    (Stage.N p) 200 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                                  have q208 := fun (q55 : RankCircuits.Cash.L.D q56 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q57 q58 q199 q202 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q185) q55
                                    (RankCircuits.Cash.L.packD _ _ q196) (RankCircuits.Cash.L.negD _ _ _ q205 q206) (@Eq.refl Bool true)
                                  have q209 := @RankCircuits.Cash.L.weaken ℝ _ q56 1 3 rfl (RankCircuits.Cash.L.refute _ _ q208)
                                  have q211 := fun (q53 : q2 = 0) => have q54 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 _ _ _
                                    (@RankCircuits.Cash.Proof.normZero ℝ q4) q47 (@RankCircuits.Cash.Proof.azl ℝ _ _)) q53 :); have q210 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q54)
                                    (RankCircuits.Cash.L.negD _ _ _ q46 q209) :); (RankCircuits.Cash.L.botD _ q210 :)
                                  have q217 := fun (q52 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)) 1) =>
                                    have q215 := (fun (q212 : 1 ≤ q2) => have q213 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ q56 _ _
                                    (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q16 (@RankCircuits.Cash.Proof.ajs ℝ _ q56 _)) q212 :); have q214 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q213)
                                    (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q56 _ _ _ q15 q197 q130) q52) :); (RankCircuits.Cash.L.botD _ q214 :) :);
                                    (Or.elim (RankCircuits.Cash.L.Rules.natGap ((Stage.e p).d)) q211 q215 :)
                                  have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q197 q130
                                  have q219 := RankCircuits.Cash.L.negD _ _ _ q218 (RankCircuits.Cash.L.refute _ _ q217)
                                  have q220 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q56) RankCircuits.Cash.Proof.Kind.ge q219
                                  have q223 := fun (q1 : ¬|1| ≤ q2) => have q50 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                    have q51 := (RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q50) :); have q221 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q51 q220 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q56 _ _ _
                                    (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q197 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q222 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 q221
                                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q130) :); (RankCircuits.Cash.Proof.hfalse q222 :)
                                  exact Classical.byContradiction q223)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : ℝ := Nat.cast (s.n (Function.invFun Hue.tag i))
                                  let q3 := |q2|
                                  let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 140 RankCircuits.Cash.Proof.eps)
                                  let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                                  let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                  let q9 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.spec p)) 1 RankCircuits.Cash.Proof.eps
                                  let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                  let q11 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q10) 1 RankCircuits.Cash.Proof.eps
                                  let q12 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                  let q13 := RankCircuits.Cash.Proof.node q8 q12
                                  have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q6
                                  have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q10
                                  have q16 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Stage.N p)
                                  have q17 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                  have q18 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q17
                                  have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                  have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q16) q19
                                  have q21 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 2 q17
                                  have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                  have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q22
                                  have q24 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 4 4 q17
                                  have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                  have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q25
                                  have q27 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 8 8 q17
                                  have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                  have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q28
                                  have q30 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 16 1 q17
                                  have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                  have q32 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q29 q16 q31
                                  have q33 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 17 17 q17
                                  have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                  have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q34
                                  have q36 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 34 1 q17
                                  have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                  have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q35 q16 q37
                                  have q39 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 35 35 q17
                                  have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                  have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q40
                                  have q42 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 70 70 q17
                                  have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                  have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q43
                                  have q45 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Stage.spec p))
                                  have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q47 := @RankCircuits.Cash.Proof.aj ℝ q5 q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                  have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 (RankCircuits.Cash.Proof.normNeg _ _ _ q45 q46) q47
                                  have q49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q48 (Stage.cast_spec p)
                                  have q51 := fun (q4 : RankCircuits.Cash.L.D q13 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ q10 _ q6
                                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q6)) (@RankCircuits.Cash.Proof.left1 ℝ _ q8 q12 _ _ q8 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ rfl)
                                    (@RankCircuits.Cash.Proof.azr ℝ _ q8)) _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q5 q6) (@RankCircuits.Cash.L.topD ℝ q5 q10) (RankCircuits.Cash.L.packD _ _ q49) q4 rfl
                                  have q52 := @RankCircuits.Cash.L.unpackD ℝ q5 q13 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q51)
                                  have q53 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                  have q54 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q56 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                  have q57 := RankCircuits.Cash.L.log2Upper _ _ q54 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q55 q56)
                                  have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q17 rfl
                                  have q59 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                  have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q59 rfl
                                  have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q60 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q62 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q53 q61 (RankCircuits.Cash.L.packD _ _ q57)
                                  have q63 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                    (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q62
                                  have q64 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨7206795301101363, 0, 62499⟩) rfl
                                  have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7206795301101363, 0, 62499⟩) (⟨7206795301101363, 0, 62499⟩) q17 rfl
                                  have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨7206795301101363, 0, 62499⟩) (⟨0, 166355323200, 0⟩) q59 rfl
                                  have q67 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q68 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q63 q64 q67
                                  have q69 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                  let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 12 RankCircuits.Cash.Proof.eps)
                                  have q71 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q70
                                  let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 24 RankCircuits.Cash.Proof.eps)
                                  have q73 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q72
                                  have q74 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 12 12 q17
                                  have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                  let q76 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                                  have q77 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q76 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q76 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q79 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q72) 1 RankCircuits.Cash.Proof.eps
                                  let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                  have q81 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.azl ℝ q5 q80)
                                  have q82 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q71 q73 q75 q77 q81
                                  have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q84 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                  have q85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q83 q84
                                  have q86 := RankCircuits.Cash.L.negD _ _ 4 q85 (RankCircuits.Cash.L.packD _ _ q82)
                                  have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q76) (@Eq.refl Bool true)
                                  have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q79) rfl
                                  let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                  let q90 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q79
                                  have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@RankCircuits.Cash.Proof.aj ℝ q5 q89 q90)
                                  have q92 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q69 q91 q86
                                  have q93 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q89 q90) RankCircuits.Cash.Proof.Kind.eq q92
                                  have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q76) rfl
                                  have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q79) rfl
                                  have q96 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q76) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q79)
                                  have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q95 q96
                                  let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 8 RankCircuits.Cash.Proof.eps)
                                  have q99 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q98
                                  let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 16 RankCircuits.Cash.Proof.eps)
                                  have q101 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q100
                                  let q102 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
                                  have q103 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q105 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q100) 1 RankCircuits.Cash.Proof.eps
                                  let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                                  have q107 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.azr ℝ q5 q106)
                                  have q108 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q99 q101 q28 q103 q107
                                  have q109 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q108)
                                  have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) (@Eq.refl Bool true)
                                  have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) (@Eq.refl Bool true)
                                  have q112 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q102)
                                  have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q111 q112
                                  have q114 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q93 q97) (RankCircuits.Cash.Proof.heqMul _ _ _ q109 q113) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps)
                                  let q117 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
                                  let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117
                                  let q119 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps
                                  let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q119
                                  let q121 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q120) 1 RankCircuits.Cash.Proof.eps
                                  let q122 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121
                                  let q123 := RankCircuits.Cash.Proof.node q118 q122
                                  have q124 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q116
                                  have q125 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q120
                                  have q126 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q17
                                  have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                                  have q128 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 q16 q127
                                  have q129 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q17
                                  have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
                                  have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q130
                                  have q132 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 6 q17
                                  have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
                                  have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q131 q133
                                  have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q134 q75
                                  have q136 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 24 1 q17
                                  have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
                                  have q138 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q135 q16 q137
                                  have q139 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 25 25 q17
                                  have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
                                  have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q140
                                  have q142 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 50 50 q17
                                  have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
                                  have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q143
                                  have q145 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 100 100 q17
                                  have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
                                  have q147 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q146
                                  have q148 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Stage.e p).d)
                                  have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q150 := @RankCircuits.Cash.Proof.aj ℝ q5 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q119)
                                  have q151 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q147 (RankCircuits.Cash.Proof.normNeg _ _ _ q148 q149) q150
                                  have q152 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q151 (Stage.cast_d p)
                                  have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q153 (@RankCircuits.Cash.Proof.azr ℝ q5 q116)
                                  have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q121
                                  have q157 := @RankCircuits.Cash.Proof.left1 ℝ _ q118 q122 q156 RankCircuits.Cash.Proof.z q118 q155 (@RankCircuits.Cash.Proof.azr ℝ q5 q118)
                                  have q159 := fun (q115 : RankCircuits.Cash.L.D q123 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q124 q125 q154 q157 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q5 q116)
                                    (@RankCircuits.Cash.L.topD ℝ q5 q120) (RankCircuits.Cash.L.packD _ _ q152) q115 (@Eq.refl Bool true)
                                  have q160 := @RankCircuits.Cash.L.unpackD ℝ q5 q123 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q159)
                                  have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q117) (@Eq.refl Bool true)
                                  have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q121) rfl
                                  have q163 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117) q156
                                  have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q162 q163
                                  have q165 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q114 (RankCircuits.Cash.Proof.heqMul _ _ _ q160 q164) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q156 _ _ _
                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q156) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  have q166 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q68 q165 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 35 RankCircuits.Cash.Proof.eps)
                                  let q169 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q168) 1 RankCircuits.Cash.Proof.eps
                                  let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169
                                  let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
                                  let q172 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q171) 1 RankCircuits.Cash.Proof.eps
                                  let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 34 RankCircuits.Cash.Proof.eps)
                                  let q174 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q173) 1 RankCircuits.Cash.Proof.eps
                                  let q175 := RankCircuits.Cash.Proof.node q170 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174))
                                  have q176 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q173
                                  have q177 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q171
                                  have q178 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q168
                                  let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
                                  let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q172
                                  have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q182 q84
                                  have q184 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q183 (@RankCircuits.Cash.Proof.azr ℝ q5 q170)
                                  have q185 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q176 q177 q178 q37 (@RankCircuits.Cash.Proof.ajs ℝ q5 q179 q180) q184
                                  let q189 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 17 RankCircuits.Cash.Proof.eps)
                                  let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 4 RankCircuits.Cash.Proof.eps)
                                  let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)
                                  let q198 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                  let q199 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198
                                  have q200 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q199
                                  have q201 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl
                                  have q202 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                  have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q17 rfl
                                  have q204 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                  have q205 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                  have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q17 rfl
                                  have q207 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                  have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
                                  have q209 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q210 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q54 q54 q202 q202 q208 q209
                                  have q211 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q210 q210 q205 q205 q206 q207
                                  have q212 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q211 q54 q201 q202 q203 q204
                                  have q213 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl
                                  have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q17 rfl
                                  have q215 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                  have q216 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q212 q212 q213 q213 q214 q215
                                  have q217 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1024, 0, 0⟩) rfl
                                  have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q17 rfl
                                  have q219 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                  have q220 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q216 q216 q217 q217 q218 q219
                                  have q221 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1048576, 0, 0⟩) rfl
                                  have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q17 rfl
                                  have q223 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                  have q224 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q220 q220 q221 q221 q222 q223
                                  have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                  have q226 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q199 (RankCircuits.Cash.Proof.leaf
                                    ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q199 q225 (@RankCircuits.Cash.Proof.azl ℝ q5 q199)
                                  have q227 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1099511627776, 0, 0⟩) rfl
                                  have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q17 rfl
                                  have q229 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                  have q230 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q227 q228 (RankCircuits.Cash.L.packD _ _ q229)
                                  have q231 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1099511627775⟩) rfl
                                  have q232 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast p.n)
                                  have q233 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2)
                                  have q234 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q233 q208
                                  have q235 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q234 q206
                                  have q236 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q203
                                  have q237 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q236 q214
                                  have q238 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q237 q218
                                  have q239 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q238 q222
                                  have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                  have q241 := @RankCircuits.Cash.Proof.ajs ℝ q5 q199 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have q242 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q232 (RankCircuits.Cash.Proof.normNeg _ _ _ q239 q240) q241
                                  have q243 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q242 (Stage.lower p)
                                  have q244 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q245 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q244 q84
                                  have q246 := RankCircuits.Cash.L.negD _ _ 5 q245 (RankCircuits.Cash.L.packD _ _ q243)
                                  have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q17 rfl
                                  have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q198) rfl
                                  have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q250 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q231 q249 q246
                                  have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                  have q253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q251 q252 q84
                                  have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q17 rfl
                                  have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q198) rfl
                                  have q256 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q199
                                  have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q255 q256
                                  have q258 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q227 q257 (RankCircuits.Cash.L.negD _ _ _ q253 q250)
                                  have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                  let q260 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q199) 1 RankCircuits.Cash.Proof.eps
                                  let q261 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q260
                                  have q262 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q259 (@RankCircuits.Cash.Proof.azr ℝ q5 q261)
                                  let q263 := RankCircuits.Cash.Proof.node q261 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                  have q265 := fun (q197 : RankCircuits.Cash.L.D q199 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q200 q224 q226 q262 _ _ _ _ q197 q230 q258 (@RankCircuits.Cash.L.topD ℝ q5 q263)
                                    (@Eq.refl Bool true)
                                  have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q267 := @RankCircuits.Cash.Proof.ajs ℝ q5 q199 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                                  have q268 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q232 (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q266) q267
                                  have q269 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q268 (Stage.cast_N p)
                                  have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q244 q84
                                  have q272 := RankCircuits.Cash.L.negD _ _ 4 q271 (RankCircuits.Cash.L.packD _ _ q269)
                                  have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q274 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q266 q273 q84
                                  have q275 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q270 (@RankCircuits.Cash.Proof.azl ℝ q5 q199)
                                  have q276 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172) q261 q180 RankCircuits.Cash.Proof.z q261 q181 (@RankCircuits.Cash.Proof.azl ℝ q5 q261)
                                  have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q260 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q278 q84
                                  let q280 := RankCircuits.Cash.Proof.node q180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q260)
                                  have q281 := RankCircuits.Cash.L.negD _ _ _ q279 (@RankCircuits.Cash.L.topD ℝ q5 q280)
                                  have q283 := fun (q196 : RankCircuits.Cash.L.D q171 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q200 q177 q275 q276 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q265) q196
                                    (RankCircuits.Cash.L.negD _ _ 4 q274 q272) q281 (@Eq.refl Bool true)
                                  have q285 := fun (q194 : RankCircuits.Cash.L.D q195 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q283) (RankCircuits.Cash.L.refute _ _ q283) q194 rfl
                                  have q287 := fun (q192 : RankCircuits.Cash.L.D q193 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q285) (RankCircuits.Cash.L.refute _ _ q285) q192 rfl
                                  have q289 := fun (q191 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q287) (RankCircuits.Cash.L.refute _ _ q287) q191 rfl
                                  have q291 := fun (q190 : RankCircuits.Cash.L.D q100 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q289) (RankCircuits.Cash.L.refute _ _ q289) q190 rfl
                                  have q293 := fun (q188 : RankCircuits.Cash.L.D q189 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q291) (RankCircuits.Cash.L.refute _ _ q283) q188 rfl
                                  have q295 := fun (q187 : RankCircuits.Cash.L.D q173 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q293) (RankCircuits.Cash.L.refute _ _ q293) q187 rfl
                                  have q297 := fun (q186 : RankCircuits.Cash.L.D q168 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q295) (RankCircuits.Cash.L.refute _ _ q283) q186 rfl
                                  have q298 := @RankCircuits.Cash.L.weaken ℝ _ q168 1 3 rfl (RankCircuits.Cash.L.refute _ _ q297)
                                  have q300 := fun (q167 : RankCircuits.Cash.L.D q175 3) => RankCircuits.Cash.L.orClash _ _ _ _ q185 q298 q167
                                  have q301 := @RankCircuits.Cash.L.unpackD ℝ q5 q175 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q300)
                                  have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q169) (@Eq.refl Bool true)
                                  have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q172) rfl
                                  have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
                                  have q305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  let q306 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q169
                                  let q307 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q174
                                  have q308 := @RankCircuits.Cash.Proof.aj ℝ q5 q306 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q172) q307)
                                  have q309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q305 q308
                                  let q311 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
                                  let q312 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q311
                                  let q316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 100 RankCircuits.Cash.Proof.eps)
                                  let q318 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 50 RankCircuits.Cash.Proof.eps)
                                  let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 25 RankCircuits.Cash.Proof.eps)
                                  let q324 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)
                                  let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)
                                  have q328 := fun (q325 : RankCircuits.Cash.L.D q326 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q127 _ _ _ (RankCircuits.Cash.L.refute _ _ q285) (RankCircuits.Cash.L.refute _ _ q283) q325 rfl
                                  have q330 := fun (q323 : RankCircuits.Cash.L.D q324 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q130 _ _ _ (RankCircuits.Cash.L.refute _ _ q328) (RankCircuits.Cash.L.refute _ _ q328) q323 rfl
                                  have q332 := fun (q322 : RankCircuits.Cash.L.D q70 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q133 _ _ _ (RankCircuits.Cash.L.refute _ _ q330) (RankCircuits.Cash.L.refute _ _ q330) q322 rfl
                                  have q334 := fun (q321 : RankCircuits.Cash.L.D q72 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q75 _ _ _ (RankCircuits.Cash.L.refute _ _ q332) (RankCircuits.Cash.L.refute _ _ q332) q321 rfl
                                  have q336 := fun (q319 : RankCircuits.Cash.L.D q320 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q137 _ _ _ (RankCircuits.Cash.L.refute _ _ q334) (RankCircuits.Cash.L.refute _ _ q283) q319 rfl
                                  have q338 := fun (q317 : RankCircuits.Cash.L.D q318 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q140 _ _ _ (RankCircuits.Cash.L.refute _ _ q336) (RankCircuits.Cash.L.refute _ _ q336) q317 rfl
                                  have q340 := fun (q315 : RankCircuits.Cash.L.D q316 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q143 _ _ _ (RankCircuits.Cash.L.refute _ _ q338) (RankCircuits.Cash.L.refute _ _ q338) q315 rfl
                                  have q342 := fun (q314 : RankCircuits.Cash.L.D q116 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q146 _ _ _ (RankCircuits.Cash.L.refute _ _ q340) (RankCircuits.Cash.L.refute _ _ q340) q314 rfl
                                  have q344 := fun (q313 : RankCircuits.Cash.L.D q120 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q124 q125 q154 q157 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q342) q313
                                    (RankCircuits.Cash.L.packD _ _ q152) (@RankCircuits.Cash.L.topD ℝ q5 q123) rfl
                                  let q346 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                  have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q346 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q347 q153 q84
                                  have q350 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                  have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q346 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q352 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q346
                                  have q353 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q346) q120 q352 RankCircuits.Cash.Proof.z q120 q351 (@RankCircuits.Cash.Proof.azl ℝ q5 q120)
                                  have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q311 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q355 := @RankCircuits.Cash.Proof.left1 ℝ _ q156 q312 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q311) RankCircuits.Cash.Proof.z q156 q354 (@RankCircuits.Cash.Proof.azr ℝ q5 q156)
                                  have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q358 q354 q84
                                  let q364 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q189) 1 RankCircuits.Cash.Proof.eps
                                  let q365 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q106 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q364)) q180
                                  have q366 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q189
                                  have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q368 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q364
                                  have q369 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q367 (@RankCircuits.Cash.Proof.azl ℝ q5 q368)
                                  have q370 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q369 q181 (@RankCircuits.Cash.Proof.azr ℝ q5 q368)
                                  have q371 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q101 q177 q366 q31 (@RankCircuits.Cash.Proof.aj ℝ q5 q106 q180) q370
                                  have q372 := @RankCircuits.Cash.L.weaken ℝ _ q189 1 3 rfl (RankCircuits.Cash.L.refute _ _ q293)
                                  have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q364 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q375 := @RankCircuits.Cash.Proof.both ℝ _ q106 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q364) (RankCircuits.Cash.Proof.leaf
                                    ⟨0, 1, 0⟩ q105) q368 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q373 q374 q84
                                  have q376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q277 q84
                                  have q378 := fun (q363 : RankCircuits.Cash.L.D q365 3) => RankCircuits.Cash.L.orClash _ _ _ _ q371 q372 (RankCircuits.Cash.L.negD _ _ _ q376 q363)
                                  have q379 := @RankCircuits.Cash.L.unpackD ℝ q5 q365 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q378)
                                  have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q172) rfl
                                  have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) rfl
                                  have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q364) rfl
                                  let q383 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q105
                                  let q384 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q364
                                  have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q381 q382 (@RankCircuits.Cash.Proof.aj ℝ q5 q383 q384)
                                  let q386 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q172
                                  have q387 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q383 q384) q386
                                  have q388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q385 q380 q387
                                  have q389 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q195
                                  have q390 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q193
                                  let q391 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q195) 1 RankCircuits.Cash.Proof.eps
                                  have q392 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q391 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q391 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q394 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q193) 1 RankCircuits.Cash.Proof.eps
                                  let q395 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394
                                  have q396 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q393 (@RankCircuits.Cash.Proof.azr ℝ q5 q395)
                                  have q397 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q389 q390 q22 q392 q396
                                  have q398 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q397)
                                  have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q394) (@Eq.refl Bool true)
                                  have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q391) (@Eq.refl Bool true)
                                  let q401 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q394
                                  let q402 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q391
                                  have q403 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q399 q400 (@RankCircuits.Cash.Proof.aj ℝ q5 q401 q402)
                                  let q404 := RankCircuits.Cash.Proof.node q384 q401
                                  have q405 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q401) (@RankCircuits.Cash.Proof.aj ℝ q5 q404 q402)
                                  let q406 := RankCircuits.Cash.Proof.node q404 q402
                                  have q407 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q405 (@RankCircuits.Cash.Proof.aj ℝ q5 q383 q406)
                                  have q408 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q383 q406) q386
                                  have q409 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q407 q408
                                  have q410 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q379 q388) (RankCircuits.Cash.Proof.heqMul _ _ _ q398 q403) q409
                                  have q411 := And.right (And.right (RankCircuits.Cash.L.Rules.abs q2))
                                  have q412 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q2)
                                  have q413 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q311 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q414 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q413
                                  let q415 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
                                  let q416 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q415
                                  have q417 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q412 q414 (@RankCircuits.Cash.Proof.aj ℝ q5 q416 q312)
                                  have q418 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q417 q411
                                  have q419 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q418)
                                  let q420 := RankCircuits.Cash.Proof.node q404 q416
                                  have q421 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q404 q416) (@RankCircuits.Cash.Proof.aj ℝ q5 q420 q402)
                                  let q422 := RankCircuits.Cash.Proof.node q420 q402
                                  have q423 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q5 q383 q422)
                                  have q424 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q383 q422) (RankCircuits.Cash.Proof.node q386 q312)
                                  have q425 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q423 (@RankCircuits.Cash.Proof.aj ℝ q5 q386 q312) q424
                                  have q426 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q410 q419 q425
                                  let q427 := RankCircuits.Cash.Proof.node q306 q122
                                  let q428 := RankCircuits.Cash.Proof.node q427 q420
                                  have q429 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q427 q420) (@RankCircuits.Cash.Proof.aj ℝ q5 q428 q402)
                                  let q430 := RankCircuits.Cash.Proof.node q428 q402
                                  have q431 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.aj ℝ q5 q383 q430)
                                  have q432 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q172 (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) (⟨12, 0, 0⟩) rfl
                                  have q433 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q311) q307 q312 RankCircuits.Cash.Proof.z q307 q413 (@RankCircuits.Cash.Proof.azl ℝ q5 q307)
                                  let q434 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q172
                                  have q435 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q432 q433 (@RankCircuits.Cash.Proof.aj ℝ q5 q434 q307)
                                  have q436 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q383 q430) (RankCircuits.Cash.Proof.node q434 q307)
                                  have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q431 q435 q436
                                  have q439 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 70 RankCircuits.Cash.Proof.eps))
                                  let q440 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                    (Stage.N p) 70 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                  have q441 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q440 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q440 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q443 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q440
                                  let q444 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q440
                                  have q445 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 q443 q444 RankCircuits.Cash.Proof.z q8 q442 (@RankCircuits.Cash.Proof.azr ℝ q5 q8)
                                  have q446 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q439 q14 q43 q441 q445
                                  have q447 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q446)
                                  have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q7) (@Eq.refl Bool true)
                                  have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q440) (@Eq.refl Bool true)
                                  let q450 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                  have q451 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q448 q449 (@RankCircuits.Cash.Proof.aj ℝ q5 q450 q444)
                                  have q452 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q394 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q453 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q394 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q454 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                                  have q455 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q453 q454
                                  have q456 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q390 q99 q25 q452 q455
                                  have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q458 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q394) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q394)
                                    (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q453 q457 q84
                                  have q459 := RankCircuits.Cash.L.negD _ _ 4 q458 (RankCircuits.Cash.L.packD _ _ q456)
                                  have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q394) rfl
                                  have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
                                  let q462 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q102
                                  have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q460 q461 (@RankCircuits.Cash.Proof.aj ℝ q5 q395 q462)
                                  have q464 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q69 q463 q459
                                  have q465 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q395 q462) RankCircuits.Cash.Proof.Kind.eq q464
                                  have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q394) rfl
                                  have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
                                  let q468 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q394
                                  let q469 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q102
                                  have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@RankCircuits.Cash.Proof.aj ℝ q5 q468 q469)
                                  let q472 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q320) 1 RankCircuits.Cash.Proof.eps
                                  let q473 := RankCircuits.Cash.Proof.node q80 (RankCircuits.Cash.Proof.node q180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q472))
                                  have q474 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q320
                                  have q475 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q472
                                  have q477 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.azl ℝ q5 q476)
                                  have q478 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q475 q477 (@RankCircuits.Cash.Proof.azl ℝ q5 q476)
                                  have q479 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q73 q177 q474 q137 (@RankCircuits.Cash.Proof.aj ℝ q5 q80 q180) q478
                                  have q480 := @RankCircuits.Cash.L.weaken ℝ _ q320 1 3 rfl (RankCircuits.Cash.L.refute _ _ q336)
                                  have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q472 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q481 q84
                                  have q483 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q482 q84
                                  have q485 := fun (q471 : RankCircuits.Cash.L.D q473 3) => RankCircuits.Cash.L.orClash _ _ _ _ q479 q480 (RankCircuits.Cash.L.negD _ _ _ q483 q471)
                                  have q486 := @RankCircuits.Cash.L.unpackD ℝ q5 q473 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q485)
                                  have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q79) rfl
                                  have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q172) rfl
                                  have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q472) rfl
                                  have q490 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q488 q489 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  let q491 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q79
                                  let q492 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q472
                                  have q493 := @RankCircuits.Cash.Proof.aj ℝ q5 q491 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q172) q492)
                                  have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q487 q490 q493
                                  have q495 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q465 q470) (RankCircuits.Cash.Proof.heqMul _ _ _ q486 q494) (@RankCircuits.Cash.Proof.right0 ℝ _ q491 _ _ _ _
                                    (@RankCircuits.Cash.Proof.left1 ℝ _ q468 q469 q491 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q469 q491) (@RankCircuits.Cash.Proof.aj ℝ _ q468 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  have q496 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q447 q451) q495 (@RankCircuits.Cash.Proof.both ℝ _ q450 q444 _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.right1 ℝ _ q468 _ q450 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q450 _) (@RankCircuits.Cash.Proof.aj ℝ _ q468 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q492 q444 _ _
                                    (@RankCircuits.Cash.Proof.ajs ℝ _ q444 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q492)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  have q497 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q316
                                  let q498 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q316) 1 RankCircuits.Cash.Proof.eps
                                  have q499 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q498 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q498 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q501 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q498
                                  have q502 := @RankCircuits.Cash.Proof.left1 ℝ _ q118 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q498) q501 RankCircuits.Cash.Proof.z q118 q500 (@RankCircuits.Cash.Proof.azr ℝ q5 q118)
                                  have q503 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q497 q124 q146 q499 q502
                                  have q504 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q503)
                                  have q505 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q324
                                  let q506 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q324) 1 RankCircuits.Cash.Proof.eps
                                  have q507 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q506 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q506 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q509 := @RankCircuits.Cash.Proof.left1 ℝ _ q89 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q506) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q506) RankCircuits.Cash.Proof.z q89 q508
                                    (@RankCircuits.Cash.Proof.azr ℝ q5 q89)
                                  have q510 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q505 q71 q133 q507 q509
                                  have q511 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q510)
                                  have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q76) rfl
                                  have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q506) (@Eq.refl Bool true)
                                  let q514 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q76
                                  let q515 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q506
                                  have q516 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q512 q513 (@RankCircuits.Cash.Proof.aj ℝ q5 q514 q515)
                                  have q517 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q504 (RankCircuits.Cash.Proof.heqMul _ _ _ q511 q516) (@RankCircuits.Cash.Proof.both ℝ _ q118 _ q514 q515 _ _ _
                                    (@RankCircuits.Cash.Proof.ajs ℝ _ q118 q514) (@RankCircuits.Cash.Proof.aj ℝ _ _ q515) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  let q519 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q391
                                  let q520 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q326) 1 RankCircuits.Cash.Proof.eps
                                  let q521 := RankCircuits.Cash.Proof.node q519 (RankCircuits.Cash.Proof.node q180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q520))
                                  have q522 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q326
                                  have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q391 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q524 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q520)
                                  have q525 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q181 q524
                                  have q526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q523 q525 q524
                                  have q527 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q389 q177 q522 q127 (@RankCircuits.Cash.Proof.aj ℝ q5 q519 q180) q526
                                  have q528 := @RankCircuits.Cash.L.weaken ℝ _ q326 1 3 rfl (RankCircuits.Cash.L.refute _ _ q328)
                                  have q529 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q391 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q530 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q520 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q531 := @RankCircuits.Cash.Proof.both ℝ _ q180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q520) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172) (RankCircuits.Cash.Proof.leaf
                                    ⟨1, 0, 0⟩ q520) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q277 q530 q84
                                  have q532 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q529 q531 q84
                                  have q534 := fun (q518 : RankCircuits.Cash.L.D q521 3) => RankCircuits.Cash.L.orClash _ _ _ _ q527 q528 (RankCircuits.Cash.L.negD _ _ _ q532 q518)
                                  have q535 := @RankCircuits.Cash.L.unpackD ℝ q5 q521 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q534)
                                  have q536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q391) rfl
                                  have q537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q172) rfl
                                  have q538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q520) (@Eq.refl Bool true)
                                  let q539 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q172
                                  let q540 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q520
                                  have q541 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q537 q538 (@RankCircuits.Cash.Proof.aj ℝ q5 q539 q540)
                                  let q542 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q391
                                  have q543 := @RankCircuits.Cash.Proof.aj ℝ q5 q542 (RankCircuits.Cash.Proof.node q539 q540)
                                  have q544 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q536 q541 q543
                                  have q545 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q517 (RankCircuits.Cash.Proof.heqMul _ _ _ q535 q544) (@RankCircuits.Cash.Proof.right0 ℝ _ q542 _ _ _ _
                                    (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q542 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q542) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  let q546 := RankCircuits.Cash.Proof.node q450 (RankCircuits.Cash.Proof.node q469 q491)
                                  let q547 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q498) q515
                                  let q548 := RankCircuits.Cash.Proof.node q547 q542
                                  let q549 := RankCircuits.Cash.Proof.node q546 q548
                                  have q550 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q546 q548) (@RankCircuits.Cash.Proof.aj ℝ q5 q468 q549)
                                  let q551 := RankCircuits.Cash.Proof.node q514 q118
                                  let q552 := RankCircuits.Cash.Proof.node q468 q549
                                  have q553 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q550 (@RankCircuits.Cash.Proof.aj ℝ q5 q551 q552)
                                  have q554 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q172 (⟨0, 8, 0⟩) (⟨0, 64, 0⟩) (⟨0, 72, 0⟩) rfl
                                  let q555 := RankCircuits.Cash.Proof.leaf ⟨0, 72, 0⟩ q172
                                  have q556 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q554 (@RankCircuits.Cash.Proof.aj ℝ q5 q555 q444)
                                  let q557 := RankCircuits.Cash.Proof.node q555 q444
                                  let q558 := RankCircuits.Cash.Proof.node q492 q540
                                  have q559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q556 (@RankCircuits.Cash.Proof.aj ℝ q5 q492 q540) (@RankCircuits.Cash.Proof.aj ℝ q5 q557 q558)
                                  have q560 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q551 q552) (RankCircuits.Cash.Proof.node q557 q558)
                                  have q561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 q559 q560
                                  have q562 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q496 q545 q561
                                  have q563 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q394 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                  have q564 := @RankCircuits.Cash.Proof.left1 ℝ _ q384 q401 q468 RankCircuits.Cash.Proof.z q384 q563 (@RankCircuits.Cash.Proof.azr ℝ q5 q384)
                                  let q565 := RankCircuits.Cash.Proof.node q384 q416
                                  have q566 := @RankCircuits.Cash.Proof.left0 ℝ _ q404 q416 q468 q384 q565 q564 (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q416)
                                  have q567 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q566 (@RankCircuits.Cash.Proof.aj ℝ q5 q427 q565)
                                  have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q391 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                  have q569 := @RankCircuits.Cash.Proof.right1 ℝ _ q547 q542 q402 RankCircuits.Cash.Proof.z q547 q568 (@RankCircuits.Cash.Proof.azr ℝ q5 q547)
                                  let q570 := RankCircuits.Cash.Proof.node q546 q547
                                  have q571 := @RankCircuits.Cash.Proof.right1 ℝ _ q546 q548 q402 q547 q570 q569 (@RankCircuits.Cash.Proof.aj ℝ q5 q546 q547)
                                  let q572 := RankCircuits.Cash.Proof.node q427 q565
                                  have q573 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q567 q571 (@RankCircuits.Cash.Proof.aj ℝ q5 q572 q570)
                                  let q574 := RankCircuits.Cash.Proof.node q514 q383
                                  have q575 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q383 q514) (@RankCircuits.Cash.Proof.aj ℝ q5 q574 q118)
                                  let q576 := RankCircuits.Cash.Proof.node q574 q118
                                  let q577 := RankCircuits.Cash.Proof.node q572 q570
                                  have q578 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q575 q573 (@RankCircuits.Cash.Proof.aj ℝ q5 q576 q577)
                                  have q579 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q172 (⟨12, 0, 0⟩) (⟨0, 72, 0⟩) (⟨0, 60, 0⟩) rfl
                                  let q580 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q172
                                  have q581 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q579 (@RankCircuits.Cash.Proof.aj ℝ q5 q580 q444)
                                  let q582 := RankCircuits.Cash.Proof.node q307 q540
                                  have q583 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q307 q540) (@RankCircuits.Cash.Proof.aj ℝ q5 q492 q582)
                                  let q584 := RankCircuits.Cash.Proof.node q580 q444
                                  let q585 := RankCircuits.Cash.Proof.node q492 q582
                                  have q586 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q581 q583 (@RankCircuits.Cash.Proof.aj ℝ q5 q584 q585)
                                  have q587 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q576 q577) (RankCircuits.Cash.Proof.node q584 q585)
                                  have q588 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q578 q586 q587
                                  have q590 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨7206795301101363, 0, 62499⟩ RankCircuits.Cash.Proof.eps)
                                  have q591 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q592 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q76 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                  have q593 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q105 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                  have q594 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q76) (RankCircuits.Cash.Proof.leaf
                                    ⟨0, 8, 0⟩ q105) q514 q383 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q592 q593 q84
                                  have q595 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q594 q591 q84
                                  have q596 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q595 q590
                                  have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                  have q598 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q79 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                  have q599 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q102) (RankCircuits.Cash.Proof.leaf
                                    ⟨8, 0, 0⟩ q79) q469 q491 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q597 q598 q84
                                  have q600 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q599 (@RankCircuits.Cash.Proof.azr ℝ q5 q450)
                                  have q601 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q600 (@RankCircuits.Cash.Proof.aj ℝ q5 q450 q547)
                                  have q602 := @RankCircuits.Cash.Proof.right1 ℝ _ q306 q122 q156 RankCircuits.Cash.Proof.z q306 q358 (@RankCircuits.Cash.Proof.azr ℝ q5 q306)
                                  let q603 := RankCircuits.Cash.Proof.node q306 q565
                                  have q604 := @RankCircuits.Cash.Proof.right0 ℝ _ q427 q565 q156 q306 q603 q602 (@RankCircuits.Cash.Proof.aj ℝ q5 q306 q565)
                                  let q605 := RankCircuits.Cash.Proof.node q450 q547
                                  have q606 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q604 q601 (@RankCircuits.Cash.Proof.aj ℝ q5 q603 q605)
                                  have q607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q596 q606 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q608 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 166355323200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q584
                                  let q609 := RankCircuits.Cash.Proof.node q584 (RankCircuits.Cash.Proof.leaf ⟨0, 166355323200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                  have q610 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q608 (@RankCircuits.Cash.Proof.aj ℝ q5 q609 q585)
                                  have q611 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨7206795301101363, 0, 62499⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q603 q605))
                                    (RankCircuits.Cash.Proof.node q609 q585)
                                  have q612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q607 q610 q611
                                  have q616 := fun (q614 : RankCircuits.Cash.L.D q280 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q200 q177 q275 q276 _ _ 4 3 (@RankCircuits.Cash.L.topD ℝ q5 q199)
                                    (@RankCircuits.Cash.L.topD ℝ q5 q171) (RankCircuits.Cash.L.negD _ _ 4 q274 q272) (@RankCircuits.Cash.L.negD ℝ _ q280 _ 3 q279 q614) rfl
                                  have q617 := @RankCircuits.Cash.L.unpackD ℝ q5 q280 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q616)
                                  have q618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60, 0, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q172) rfl
                                  have q619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q260) rfl
                                  have q620 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q618 q619 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q623 := fun (q621 : RankCircuits.Cash.L.D q263 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q200 q224 q226 q262 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q199) q230 q258 q621 rfl
                                  have q624 := @RankCircuits.Cash.L.unpackD ℝ q5 q263 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q623)
                                  have q625 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨60, 0, 0⟩) rfl
                                  have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60, 0, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q260) rfl
                                  have q627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨60, 0, 0⟩) (⟨0, 2400, 0⟩) q59 rfl
                                  have q628 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q626 q627 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q629 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q624 q625 q628
                                  have q630 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q617 q620) q629 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q260 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  have q631 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q169 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q169 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q633 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q440)
                                  have q634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q632 q633
                                  have q635 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q178 q439 q40 q631 q634
                                  have q636 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q440 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q637 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q169) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q440) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q169)
                                    (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q440) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q632 q636 q84
                                  have q638 := RankCircuits.Cash.L.negD _ _ 4 q637 (RankCircuits.Cash.L.packD _ _ q635)
                                  have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q169) rfl
                                  have q640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q440) rfl
                                  let q641 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q440
                                  have q642 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q639 q640 (@RankCircuits.Cash.Proof.aj ℝ q5 q170 q641)
                                  have q643 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q69 q642 q638
                                  have q644 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q170 q641) RankCircuits.Cash.Proof.Kind.eq q643
                                  have q645 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q169) rfl
                                  have q646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q440) rfl
                                  let q647 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q169
                                  have q648 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q645 q646 (@RankCircuits.Cash.Proof.aj ℝ q5 q647 q443)
                                  have q649 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q630 (RankCircuits.Cash.Proof.heqMul _ _ _ q644 q648) (@RankCircuits.Cash.Proof.right1 ℝ _ q647 q443 _ _ _
                                    (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q443 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q443) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q647 _))
                                  let q652 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                  have q656 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q84
                                  have q657 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q148 q656 (@RankCircuits.Cash.Proof.azr ℝ q5 q120)
                                  have q658 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 ((Stage.e p).d)
                                  have q659 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q657 q658
                                  have q667 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q652 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q668 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q652) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q652) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q667
                                  have q669 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q652)
                                  have q670 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q668 q669
                                  have q682 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (s.n (Function.invFun Hue.tag i))
                                  have q683 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q656
                                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) q682
                                  have q685 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 q10 _ _ q45 q668 (@RankCircuits.Cash.Proof.aj ℝ _ q10 _)) (@bound p s
                                    (Function.invFun Hue.tag i))
                                  have q686 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q412
                                  have q687 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q652 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q688 := @RankCircuits.Cash.Proof.left1 ℝ _ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q652) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q652) RankCircuits.Cash.Proof.z q10 q687
                                    (@RankCircuits.Cash.Proof.azr ℝ q5 q10)
                                  have q689 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q415 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q690 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                  have q691 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q689 (@RankCircuits.Cash.Proof.azl ℝ q5 q690)
                                  have q692 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q415 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q693 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q692 q693 q84
                                  let q698 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q415
                                  have q700 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                  have q701 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                  have q702 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                  have q703 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q701 q702
                                  have q704 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q54 q703)
                                  have q705 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q706 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q701 q705 q84
                                  have q707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q17 rfl
                                  have q708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q59 rfl
                                  have q709 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q707 q708 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q710 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q700 q709 (RankCircuits.Cash.L.negD _ _ 1 q706 q704)
                                  have q711 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                  have q712 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q251 q711 q84
                                  have q713 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                    (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                    (RankCircuits.Cash.L.negD _ _ _ q712 q710)
                                  have q714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7206795301101363, 0, 62499⟩) (⟨0, 7206795301101363, 62499⟩) q17 rfl
                                  have q715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨7206795301101363, 0, 62499⟩) (⟨166355325600, 0, 0⟩) q59 rfl
                                  have q716 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q714 q715 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q717 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q713 q64 q716
                                  let q719 := RankCircuits.Cash.Proof.node q647 q698
                                  have q720 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 7206795301101363, 62499⟩ RankCircuits.Cash.Proof.eps) q719
                                  have q721 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q647 q698) q720
                                  have q722 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨0, 2400, 0⟩) (⟨166355325600, 0, 0⟩) (⟨166355323200, 0, 0⟩) rfl
                                  have q723 := @RankCircuits.Cash.Proof.aj ℝ q5 q690 (RankCircuits.Cash.Proof.leaf ⟨166355323200, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                  have q724 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q722 q723
                                  let q725 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q172) q443
                                  let q726 := RankCircuits.Cash.Proof.node q690 (RankCircuits.Cash.Proof.leaf ⟨166355323200, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                  have q727 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q724 (@RankCircuits.Cash.Proof.aj ℝ q5 q725 q726)
                                  let q728 := RankCircuits.Cash.Proof.node q725 q726
                                  have q729 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 7206795301101363, 62499⟩ RankCircuits.Cash.Proof.eps) q719) q728
                                  have q730 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q721 q727 q729
                                  have q732 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q318
                                  have q733 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q472 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q734 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q472 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q735 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q318) 1 RankCircuits.Cash.Proof.eps
                                  have q736 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q735)
                                  have q737 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q734 q736
                                  have q738 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q474 q732 q140 q733 q737
                                  have q739 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q735 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q740 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q472) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q735) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q472)
                                    (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q735) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q734 q739 q84
                                  have q741 := RankCircuits.Cash.L.negD _ _ 4 q740 (RankCircuits.Cash.L.packD _ _ q738)
                                  have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q472) rfl
                                  have q743 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q735) (@Eq.refl Bool true)
                                  let q744 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q735
                                  have q745 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q742 q743 (@RankCircuits.Cash.Proof.aj ℝ q5 q476 q744)
                                  have q746 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q69 q745 q741
                                  have q747 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q476 q744) RankCircuits.Cash.Proof.Kind.eq q746
                                  have q748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q472) rfl
                                  have q749 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q735) rfl
                                  let q750 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q472
                                  have q751 := @RankCircuits.Cash.Proof.aj ℝ q5 q750 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q735)
                                  have q752 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q748 q749 q751
                                  have q753 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q735 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q754 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q735 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q755 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q498)
                                  have q756 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q754 q755
                                  have q757 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q732 q497 q143 q753 q756
                                  have q758 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q757)
                                  have q759 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q498) (@Eq.refl Bool true)
                                  have q760 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q735) rfl
                                  have q761 := @RankCircuits.Cash.Proof.aj ℝ q5 q501 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q735)
                                  have q762 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q759 q760 q761
                                  have q763 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q747 q752) (RankCircuits.Cash.Proof.heqMul _ _ _ q758 q762) (@RankCircuits.Cash.Proof.right1 ℝ _ q501 _ _ q750 _
                                    (@RankCircuits.Cash.Proof.left1 ℝ _ q750 _ _ _ q750 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q735 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q750)) (@RankCircuits.Cash.Proof.aj ℝ _ q501 q750))
                                  have q764 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q364 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q765 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q364 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q766 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q364) q179 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q364) RankCircuits.Cash.Proof.z q179 q765
                                    (@RankCircuits.Cash.Proof.azl ℝ q5 q179)
                                  have q767 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q366 q176 q34 q764 q766
                                  have q768 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q769 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q765 q768 q84
                                  have q770 := RankCircuits.Cash.L.negD _ _ 4 q769 (RankCircuits.Cash.L.packD _ _ q767)
                                  have q771 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q364) rfl
                                  have q772 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
                                  have q773 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q771 q772 (@RankCircuits.Cash.Proof.aj ℝ _ q368 _)
                                  have q774 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q69 q773 q770
                                  have q775 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q368 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q174)) RankCircuits.Cash.Proof.Kind.eq q774
                                  have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q364) rfl
                                  have q777 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
                                  have q778 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q776 q777 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q779 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q520 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q780 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q520 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                  have q781 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q506)
                                  have q782 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q780 q781
                                  have q783 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q522 q505 q130 q779 q782
                                  have q784 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q783)
                                  have q785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q506) rfl
                                  have q786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q520) rfl
                                  let q787 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q506
                                  let q788 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q520
                                  have q789 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q785 q786 (@RankCircuits.Cash.Proof.aj ℝ q5 q787 q788)
                                  have q790 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q775 q778) (RankCircuits.Cash.Proof.heqMul _ _ _ q784 q789) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q787 q788 _ _ _
                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ q787) (@RankCircuits.Cash.Proof.aj ℝ _ _ q788) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  have q791 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q763 q790 (@RankCircuits.Cash.Proof.both ℝ _ q501 q750 _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.right1 ℝ _ _ q787 q501 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q501 q787) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q750 _)
                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  let q792 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q364
                                  let q793 := RankCircuits.Cash.Proof.node q792 q698
                                  have q794 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q698 q792) (@RankCircuits.Cash.Proof.aj ℝ q5 q647 q793)
                                  let q795 := RankCircuits.Cash.Proof.node q647 q793
                                  let q796 := RankCircuits.Cash.Proof.node q501 q787
                                  have q797 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q794 (@RankCircuits.Cash.Proof.aj ℝ q5 q795 q796)
                                  let q798 := RankCircuits.Cash.Proof.node q795 q796
                                  have q799 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 7206795301101363, 62499⟩ RankCircuits.Cash.Proof.eps) q798
                                  have q800 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q797 q799
                                  let q801 := RankCircuits.Cash.Proof.node q750 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q174) q788)
                                  have q802 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 7206795301101363, 62499⟩ RankCircuits.Cash.Proof.eps) q798)
                                    (RankCircuits.Cash.Proof.node q728 q801)
                                  have q803 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q800 (@RankCircuits.Cash.Proof.aj ℝ q5 q728 q801) q802
                                  have q805 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨7206795301101363, 0, 62499⟩) (⟨0, 7206795301101363, 62499⟩) rfl
                                  have q806 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q169 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                  have q807 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q364 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                  have q808 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q807 q692 q84
                                  have q809 := @RankCircuits.Cash.Proof.both ℝ _ q306 q565 q647 q793 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q806 q808 q84
                                  have q810 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q506 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                  have q811 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q498) q515 q501 q787 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q500 q810 q84
                                  have q812 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q811 (@RankCircuits.Cash.Proof.azr ℝ q5 q450)
                                  have q813 := @RankCircuits.Cash.Proof.both ℝ _ q603 q605 q795 q796 RankCircuits.Cash.Proof.z q450 q450 q809 q812 (@RankCircuits.Cash.Proof.azl ℝ q5 q450)
                                  have q814 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q805 q813 (@RankCircuits.Cash.Proof.azl ℝ q5 q450)
                                  have q815 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q172 (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) rfl
                                  have q816 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q440 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                  have q817 := @RankCircuits.Cash.Proof.both ℝ _ q580 q444 (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q172) q443 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q815 q816 q84
                                  have q818 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    (⟨0, 166355323200, 0⟩) (⟨166355323200, 0, 0⟩) rfl
                                  have q819 := @RankCircuits.Cash.Proof.right1 ℝ _ q690 (RankCircuits.Cash.Proof.leaf ⟨166355323200, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                    ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 166355323200, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                    (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q690 q818 (@RankCircuits.Cash.Proof.azr ℝ q5 q690)
                                  have q820 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q817 q819 (@RankCircuits.Cash.Proof.azl ℝ q5 q690)
                                  have q821 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q472 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                  have q822 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                  have q823 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q520 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                  have q824 := @RankCircuits.Cash.Proof.both ℝ _ q307 q540 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q174) q788 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q822 q823 q84
                                  have q825 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q821 q824 q84
                                  have q826 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q820 q825 (@RankCircuits.Cash.Proof.azr ℝ q5 q690)
                                  have q827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q814 q826 (@RankCircuits.Cash.Proof.aj ℝ q5 q450 q690)
                                  have q829 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q830 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q829 q693 q84
                                  have q832 := fun (q1 : ¬q3 ≤ Nat.cast (Stage.e p).d) => have q345 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _
                                    (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q148 q149) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                    have q349 := (RankCircuits.Cash.L.negD _ _ 1 q348 (RankCircuits.Cash.L.packD _ _ q345) :); have q357 := (fun (q310 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q156 q312) 5) =>
                                    RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q125 q350 q353 q355 _ _ 2 _ (RankCircuits.Cash.L.refute _ _ q344) (@RankCircuits.Cash.L.topD ℝ q5 q352) q349 q310 (@Eq.refl Bool true) :);
                                    have q360 := (RankCircuits.Cash.L.negD _ _ _ q359 (RankCircuits.Cash.L.refute _ _ q357) :); have q361 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q122 (RankCircuits.Cash.Proof.leaf
                                    ⟨1, 0, 0⟩ q311)) RankCircuits.Cash.Proof.Kind.gt q360 :); have q362 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q301 q309) q361
                                    (@RankCircuits.Cash.Proof.both ℝ _ q306 _ q122 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q306 q122) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q307 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q307 _)
                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                    have q438 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q362 q426 q437 :);
                                    have q589 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q438 q562 q588 :);
                                    have q613 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q166 q589 q612 :); have q661 := (fun (q655 : RankCircuits.Cash.L.D q352 6) =>
                                    RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q125 q350 q353 q355 5 _ 2 _ (RankCircuits.Cash.L.packD _ _ q659) q655 q349 (@RankCircuits.Cash.L.topD ℝ _ _) rfl :);
                                    have q662 := (@RankCircuits.Cash.L.weaken ℝ _ q352 1 3 rfl (RankCircuits.Cash.L.refute _ _ q661) :); have q664 := (fun (q653 : q3 = 0) =>
                                    have q654 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                    (@RankCircuits.Cash.Proof.normNeg ℝ _ q3 q352 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q347) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q653 :); have q663 := (RankCircuits.Cash.L.intersect _ 4 3
                                    (RankCircuits.Cash.L.packD _ _ q654) (RankCircuits.Cash.L.negD _ _ _ q347 q662) :); (RankCircuits.Cash.L.botD _ q663 :) :); have q681 := (fun (q651 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf
                                    ⟨1, 0, 0⟩ q652) 4) => have q673 := (fun (q666 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q2 0) => have q671 := (RankCircuits.Cash.Proof.certify _ _ _ _ q670 q666 :);
                                    have q672 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q671) (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q667 (@RankCircuits.Cash.L.weaken ℝ _ _ 4 5 (@Eq.refl Bool true) q651)) :);
                                    (RankCircuits.Cash.L.botD _ q672 :) :); have q677 := (fun (q674 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 q2) => have q675 := (RankCircuits.Cash.L.packD _ _
                                    (@RankCircuits.Cash.Proof.certify ℝ _ _ _ q2 _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                    (@RankCircuits.Cash.Proof.normZero ℝ q5) q84) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q674) :); have q676 := (RankCircuits.Cash.L.intersect _ 1 _ q675 (@RankCircuits.Cash.L.weaken ℝ _ _ 4 6
                                    (@Eq.refl Bool true) q651) :); (RankCircuits.Cash.L.botD _ q676 :) :); have q679 := (fun (q665 : q2 ≠ 0) => @Or.elim (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q2 0)
                                    (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 q2) _ (RankCircuits.Cash.Proof.neCases _ _ _ q665) q673 q677 :); (Or.elim (And.left (RankCircuits.Cash.L.Rules.abs q2)) q664 q679 :) :);
                                    have q684 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q681) (RankCircuits.Cash.L.packD _ _ q683) :); have q696 := (fun (q650 : RankCircuits.Cash.L.D
                                    (RankCircuits.Cash.Proof.node q416 q12) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q686 q688 q691 _ _ 5 2 (@RankCircuits.Cash.L.topD ℝ q5 q10) q684 (RankCircuits.Cash.L.packD _ _ q685)
                                    (RankCircuits.Cash.L.negD _ _ _ q694 q650) (@Eq.refl Bool true) :); have q697 := (RankCircuits.Cash.L.negD _ _ _ q694 (RankCircuits.Cash.L.refute _ _ q696) :);
                                    have q699 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q698 q690) RankCircuits.Cash.Proof.Kind.ge q697 :);
                                    have q718 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q699 q717 (@RankCircuits.Cash.Proof.both ℝ _ q698 q690 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q698 _)
                                    (@RankCircuits.Cash.Proof.aj ℝ _ q690 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                    have q731 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q649 q718 q730 :);
                                    have q804 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q731 q791 q803 :);
                                    have q828 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q613 q804 q827 :);
                                    have q831 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 q828 q830 :); (RankCircuits.Cash.Proof.hfalse q831 :)
                                  exact Classical.byContradiction q832))

end Shape

theorem Step.paint (f : Step p) : f.t.paint = f.s.paint + f.i.stripe := by
  funext j
  rw [Pi.add_apply]
  rcases Hue.cases_tag j with rfl|rfl|⟨k,rfl⟩
  · simp
  · simp [Hue.stripe,f.i.ne_one.symm]
  · rw [Shape.paint_tag,Shape.paint_tag]
    by_cases e : k = f.i
    · subst k
      have : f.t.n f.i = f.s.n f.i + 1 := f.r.dst_bit
      simp [this]
    rw [Hue.stripe,if_neg (fun eq => e (Hue.inj eq)),add_zero]
    exact congrArg Nat.cast (f.s.push_off _ _ _ e)

end OAI.NumberTheory.EllipticRank.Geo
