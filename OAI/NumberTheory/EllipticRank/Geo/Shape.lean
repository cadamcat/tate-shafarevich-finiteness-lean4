-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Stage
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

inductive Hue where | red | blue | mark | fog
  deriving DecidableEq, Repr

open Hue

instance : Fintype Hue where
  elems := {red, blue, mark, fog}
  complete x := by cases x <;> simp

def Hue.sum {α : Type*} [Add α] (f : Hue → α) :=
  f red + f blue + f mark + f fog

theorem Hue.bump {α : Type*} [AddCommSemigroup α] {f g : Hue → α}
    {i : Hue} {a : α} (hoff : ∀ j, j ≠ i → g j = f j)
    (hon : g i = f i + a) : sum g = sum f + a := by
  cases i <;> simp [sum,hon,hoff] <;> ac_rfl

@[simp] theorem hue_card : Fintype.card Hue = 4 := by decide

namespace Stage

variable (p : Stage)

def full : Hue → ℕ
  | red => p.w
  | blue => 47 * p.w
  | mark => p.marker
  | fog => p.spec

set_option maxHeartbeats 4000000 in
theorem full_lo (i) : p.w ≤ p.full i := by cases i <;> simp only [full] <;> (first
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                have q3 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w p))
                                                                                have q5 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q4 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q8 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                have q9 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6 q7 q8
                                                                                have q10 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (w p)) RankCircuits.Cash.Proof.eps) _ _ q5 q9
                                                                                have q11 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q10 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q7 q11)
                                                                                have q15 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                                                have q17 := fun (q1 : ¬w p ≤ w p) => have q13 := (@RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) (w p) (w p) rfl
                                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q14 := (RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q12 q13) :);
                                                                                  have q16 := (RankCircuits.Cash.L.intersect _ 6 1 (RankCircuits.Cash.L.negD _ _ 5 q3 q14) (RankCircuits.Cash.L.packD _ _ q15) :);
                                                                                  (RankCircuits.Cash.L.botD _ q16 :)
                                                                                exact Classical.byContradiction q17)
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                have q3 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                                                                                have q4 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨46, 0, 0⟩) rfl
                                                                                let q5 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                                                                                have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨46, 0, 0⟩) (⟨0, 46, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q5) rfl
                                                                                have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                                                                  (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q2 (w p))
                                                                                have q9 := RankCircuits.Cash.L.negD _ _ 5 q7 (RankCircuits.Cash.L.packD _ _ q8)
                                                                                have q10 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                                                have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w p))
                                                                                have q12 := @RankCircuits.Cash.Rules.castNatMul ℝ q2 47 (w p)
                                                                                have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨47, 0, 0⟩) (⟨1, 0, 0⟩) (⟨47, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q5) rfl
                                                                                have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 47) q11 q13
                                                                                have q15 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q12 q14) (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨47, 0, 0⟩) (⟨0, 47, 0⟩) rfl
                                                                                have q18 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q17 q18
                                                                                have q20 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (47 * w p)) RankCircuits.Cash.Proof.eps) _ _ q15 q19
                                                                                have q21 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 47, 0⟩) (⟨0, 46, 0⟩) rfl
                                                                                have q22 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 46, 0⟩ q5)
                                                                                have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 q20 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q21 q22)
                                                                                have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 46, 0⟩) (⟨46, 0, 0⟩) rfl
                                                                                have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q27 q18
                                                                                have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨46, 0, 0⟩) (⟨0, 46, 0⟩) rfl
                                                                                have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q29 q18
                                                                                have q33 := fun (q1 : ¬w p ≤ 47 * w p) => have q24 := (@RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) (47 * w p) (w p) rfl
                                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q25 := (RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q23 q24) :);
                                                                                  have q31 := (RankCircuits.Cash.L.negD _ _ 6 q30 (RankCircuits.Cash.L.negD _ _ 5 q28 q25) :);
                                                                                  (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q3 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _
                                                                                     (RankCircuits.Cash.L.posScaleD _ _ _ 6 q4 q6 q9) (RankCircuits.Cash.L.packD _ _ q10) q31 (@RankCircuits.Cash.L.topD ℝ _ _) rfl :)
                                                                                exact Classical.byContradiction q33)
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                                                                                let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                                let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                                                                                let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                have q8 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q5
                                                                                have q9 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                                                                have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q11 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q3 q5)
                                                                                have q12 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                                                                have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (w p))
                                                                                have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q17 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                                have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) q17
                                                                                have q21 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (marker p)
                                                                                have q22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3)
                                                                                  (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q21
                                                                                let q24 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (marker p)) 1 RankCircuits.Cash.Proof.eps
                                                                                let q25 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                                                                have q26 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (marker p))
                                                                                have q27 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q26 (@RankCircuits.Cash.Proof.normOne ℝ q3)
                                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q30 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                                have q31 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q29 q30
                                                                                have q32 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (marker p)) RankCircuits.Cash.Proof.eps) _ _ q27 q31
                                                                                have q33 := @RankCircuits.Cash.Proof.ajs ℝ q3 q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                have q34 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q5) q25
                                                                                have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 q32 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q33 q34)
                                                                                have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q5 _ _ _ _ _ q10 q16 q30) q38 q30
                                                                                have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q40 q30
                                                                                have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q29 q30
                                                                                let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                                                have q47 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q46
                                                                                have q48 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.azr ℝ q3 q5)
                                                                                let q49 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
                                                                                have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q51 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                                                                                have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q53 q30
                                                                                let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                                                                let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                                let q57 := RankCircuits.Cash.Proof.node q55 q56
                                                                                have q58 := RankCircuits.Cash.L.negD _ _ _ q54 (@RankCircuits.Cash.L.topD ℝ q3 q57)
                                                                                let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)
                                                                                let q76 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q75) 1 RankCircuits.Cash.Proof.eps
                                                                                let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                                                                let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)
                                                                                let q79 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q78) 1 RankCircuits.Cash.Proof.eps
                                                                                let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                                                                                let q81 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q80) 1 RankCircuits.Cash.Proof.eps
                                                                                let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81
                                                                                let q83 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79)) q82
                                                                                have q84 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q78
                                                                                have q85 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q80
                                                                                have q86 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q75
                                                                                have q87 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                have q88 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q87
                                                                                have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                                                                let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                                                let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81
                                                                                have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q94 := @RankCircuits.Cash.Proof.left1 ℝ _ q77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79) q90 RankCircuits.Cash.Proof.z q77 q93
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ q3 q77)
                                                                                have q95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q92 (@RankCircuits.Cash.Proof.azr ℝ q3 q77)
                                                                                have q96 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q84 q85 q86 q89 (@RankCircuits.Cash.Proof.aj ℝ q3 q90 q91) q95
                                                                                have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q87) rfl
                                                                                let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)
                                                                                have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q87) rfl
                                                                                let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
                                                                                have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 6 q87) rfl
                                                                                have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q87) rfl
                                                                                have q107 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q106)
                                                                                let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 12 RankCircuits.Cash.Proof.eps)
                                                                                have q110 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 12 12 q87
                                                                                have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                                                                have q112 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q105)
                                                                                let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 24 RankCircuits.Cash.Proof.eps)
                                                                                have q115 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 24 1 q87
                                                                                have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                                                                let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 25 RankCircuits.Cash.Proof.eps)
                                                                                have q119 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 25 25 q87
                                                                                have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                                                                let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 50 RankCircuits.Cash.Proof.eps)
                                                                                have q123 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 50 50 q87
                                                                                have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                                                                have q125 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q120)
                                                                                let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 100 RankCircuits.Cash.Proof.eps)
                                                                                have q128 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q127
                                                                                have q129 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p))
                                                                                have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q87) rfl
                                                                                have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
                                                                                have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q87) rfl
                                                                                have q133 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q131 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q132
                                                                                have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q106
                                                                                have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q134 q105
                                                                                have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q111
                                                                                have q137 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q116
                                                                                have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q120
                                                                                have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q124
                                                                                have q140 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q139 (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) (@RankCircuits.Cash.Proof.aj ℝ _ q127 _)
                                                                                have q141 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q140 (cast_w p)
                                                                                have q150 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q111)
                                                                                let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)
                                                                                let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
                                                                                have q165 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q130)
                                                                                have q173 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q99)
                                                                                have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                                                                have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q76) (@Eq.refl Bool true)
                                                                                have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q79) (@Eq.refl Bool true)
                                                                                let q183 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q76
                                                                                let q184 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q79
                                                                                have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ q3 q183 q184)
                                                                                have q186 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q183 q184) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q81)
                                                                                have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q180 q186
                                                                                have q188 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                                                                have q189 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q118
                                                                                have q190 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q122
                                                                                let q191 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
                                                                                have q192 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q191 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q191 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q194 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q122) 1 RankCircuits.Cash.Proof.eps
                                                                                let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194
                                                                                have q196 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.azl ℝ q3 q195)
                                                                                have q197 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q189 q190 q120 q192 q196
                                                                                have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q199 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q193 q198 q30
                                                                                have q200 := RankCircuits.Cash.L.negD _ _ 4 q199 (RankCircuits.Cash.L.packD _ _ q197)
                                                                                have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q191) (@Eq.refl Bool true)
                                                                                have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                                                                let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q191
                                                                                let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q194
                                                                                have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@RankCircuits.Cash.Proof.aj ℝ q3 q203 q204)
                                                                                have q206 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q205 q200
                                                                                have q207 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q203 q204) RankCircuits.Cash.Proof.Kind.eq q206
                                                                                have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24, 0, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q191) rfl
                                                                                have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨24, 0, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                                                                let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q194
                                                                                have q211 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q191) q210
                                                                                have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 q211
                                                                                let q214 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q114) 1 RankCircuits.Cash.Proof.eps
                                                                                let q215 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q203 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214)) q82
                                                                                have q216 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q114
                                                                                let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214
                                                                                have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q219 := @RankCircuits.Cash.Proof.left1 ℝ _ q203 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214) q217 RankCircuits.Cash.Proof.z q203 q218
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ q3 q203)
                                                                                have q220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q92 (@RankCircuits.Cash.Proof.azr ℝ q3 q203)
                                                                                have q221 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q216 q85 q189 q116 (@RankCircuits.Cash.Proof.aj ℝ q3 q217 q91) q220
                                                                                have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                                                                have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q191) rfl
                                                                                have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q214) (@Eq.refl Bool true)
                                                                                let q228 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q191
                                                                                let q229 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q214
                                                                                have q230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@RankCircuits.Cash.Proof.aj ℝ q3 q228 q229)
                                                                                let q231 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q81
                                                                                have q232 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q228 q229) q231
                                                                                have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q225 q232
                                                                                have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q191 (⟨24, 0, 0⟩) (⟨0, 24, 0⟩) rfl
                                                                                have q235 := @RankCircuits.Cash.Proof.right0 ℝ _ q228 q229 (RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q191) RankCircuits.Cash.Proof.z q229 q234
                                                                                  (@RankCircuits.Cash.Proof.azl ℝ q3 q229)
                                                                                have q236 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.aj ℝ q3 q229 q210)
                                                                                have q237 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q229 q210) q231
                                                                                have q238 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q236 q237
                                                                                have q240 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨0, 40, 0⟩) (⟨24, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                                let q241 := RankCircuits.Cash.Proof.node q183 q229
                                                                                let q242 := RankCircuits.Cash.Proof.node q210 q184
                                                                                have q243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q183 q229) (@RankCircuits.Cash.Proof.ajs ℝ q3 q184 q210)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ q3 q241 q242)
                                                                                let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q81
                                                                                have q245 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q241 q242) q244
                                                                                have q246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q243 q240 q245
                                                                                let q249 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q158) 1 RankCircuits.Cash.Proof.eps
                                                                                let q250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249
                                                                                let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                                                                let q252 := RankCircuits.Cash.Proof.node q250 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251) q91)
                                                                                have q253 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q158
                                                                                have q254 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q160
                                                                                have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                                                                                have q257 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.azr ℝ q3 q256)
                                                                                have q258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q255 q257 (@RankCircuits.Cash.Proof.azl ℝ q3 q256)
                                                                                have q259 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q253 q85 q254 q132 (@RankCircuits.Cash.Proof.aj ℝ q3 q250 q91) q258
                                                                                have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q263 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ q251) q91 q256 q82 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q261 q262 q30
                                                                                have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q260 q263 q30
                                                                                have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) (@Eq.refl Bool true)
                                                                                have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) (@Eq.refl Bool true)
                                                                                have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                                                                let q271 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q251
                                                                                let q272 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q81
                                                                                have q273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q270 (@RankCircuits.Cash.Proof.aj ℝ q3 q271 q272)
                                                                                let q274 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q249
                                                                                have q275 := @RankCircuits.Cash.Proof.aj ℝ q3 q274 (RankCircuits.Cash.Proof.node q271 q272)
                                                                                have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q273 q275
                                                                                let q279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 120 RankCircuits.Cash.Proof.eps)
                                                                                have q280 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q279
                                                                                have q281 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.azr ℝ q3 q279)
                                                                                have q283 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 60 60 q87
                                                                                have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q283 rfl
                                                                                let q286 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 60 RankCircuits.Cash.Proof.eps)
                                                                                have q287 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 30 q87
                                                                                have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
                                                                                let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)
                                                                                have q291 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q87
                                                                                have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q291 rfl
                                                                                have q295 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q292)
                                                                                have q301 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q102
                                                                                have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q301 q99
                                                                                have q303 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q89
                                                                                have q304 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q303 q292
                                                                                have q305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q304 q288
                                                                                have q306 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q305 q284
                                                                                have q307 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q306 (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q29) (@RankCircuits.Cash.Proof.aj ℝ q3 q279 q25)
                                                                                have q308 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q307 (cast_marker p)
                                                                                let q309 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q279) 1 RankCircuits.Cash.Proof.eps
                                                                                have q310 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q309)
                                                                                have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q309 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q312 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q311 q30
                                                                                let q313 := RankCircuits.Cash.Proof.node q55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q309)
                                                                                have q314 := RankCircuits.Cash.L.negD _ _ _ q312 (@RankCircuits.Cash.L.topD ℝ q3 q313)
                                                                                have q321 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl
                                                                                have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q49) rfl
                                                                                have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q322 q323 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q326 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q194 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q194 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q328 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q127) 1 RankCircuits.Cash.Proof.eps
                                                                                let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q328
                                                                                have q330 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q327 (@RankCircuits.Cash.Proof.azl ℝ q3 q329)
                                                                                have q331 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q190 q128 q124 q326 q330
                                                                                have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q328 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q327 q332 q30
                                                                                have q334 := RankCircuits.Cash.L.negD _ _ 4 q333 (RankCircuits.Cash.L.packD _ _ q331)
                                                                                have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                                                                have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q328) rfl
                                                                                have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q336 (@RankCircuits.Cash.Proof.aj ℝ _ q195 _)
                                                                                have q338 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q337 q334
                                                                                have q339 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q195 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 1⟩ q328)) RankCircuits.Cash.Proof.Kind.eq q338
                                                                                have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                                                                have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨12, 0, 0⟩) (⟨0, 6, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q328) rfl
                                                                                have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                let q344 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ q49
                                                                                let q345 := RankCircuits.Cash.Proof.node q344 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q194)
                                                                                let q346 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ q328
                                                                                let q347 := RankCircuits.Cash.Proof.node q271 q346
                                                                                have q348 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q271 q346) (@RankCircuits.Cash.Proof.aj ℝ q3 q347 q272)
                                                                                let q349 := RankCircuits.Cash.Proof.node q347 q272
                                                                                let q350 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q6
                                                                                have q351 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q348 (@RankCircuits.Cash.Proof.aj ℝ q3 q349 q350)
                                                                                have q352 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q274 q345) (RankCircuits.Cash.Proof.node q349 q350)
                                                                                have q353 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q274 q345) q351 q352
                                                                                have q355 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q290
                                                                                have q356 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q76 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q358 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q290) 1 RankCircuits.Cash.Proof.eps
                                                                                let q359 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q358
                                                                                have q360 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.azl ℝ q3 q359)
                                                                                have q361 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q86 q355 q292 q356 q360
                                                                                have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q358 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q362 q30
                                                                                have q364 := RankCircuits.Cash.L.negD _ _ 4 q363 (RankCircuits.Cash.L.packD _ _ q361)
                                                                                have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q76) rfl
                                                                                have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                                                                let q367 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q358
                                                                                have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q366 (@RankCircuits.Cash.Proof.aj ℝ q3 q77 q367)
                                                                                have q369 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q368 q364
                                                                                have q370 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q77 q367) RankCircuits.Cash.Proof.Kind.eq q369
                                                                                have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q76) rfl
                                                                                have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                                                                let q373 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q358
                                                                                have q374 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q76) q373
                                                                                have q375 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q372 q374
                                                                                have q376 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q109
                                                                                let q377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
                                                                                have q378 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q380 := @RankCircuits.Cash.Proof.left1 ℝ _ q217 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q377) (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ q377) RankCircuits.Cash.Proof.z q217 q379 (@RankCircuits.Cash.Proof.azr ℝ q3 q217)
                                                                                have q381 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q376 q216 q111 q378 q380
                                                                                have q382 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q381)
                                                                                have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q214) rfl
                                                                                have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 24, 0⟩) (⟨48, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q377) (@Eq.refl Bool true)
                                                                                let q385 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q214
                                                                                have q386 := @RankCircuits.Cash.Proof.aj ℝ q3 q385 (RankCircuits.Cash.Proof.leaf ⟨48, 0, 0⟩ q377)
                                                                                have q387 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q383 q384 q386
                                                                                have q388 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q101
                                                                                let q389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q101) 1 RankCircuits.Cash.Proof.eps
                                                                                have q390 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q389 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q389 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q392 := @RankCircuits.Cash.Proof.left1 ℝ _ q90 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q389) (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ q389) RankCircuits.Cash.Proof.z q90 q391 (@RankCircuits.Cash.Proof.azr ℝ q3 q90)
                                                                                have q393 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q388 q84 q99 q390 q392
                                                                                have q394 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q393)
                                                                                have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q79) rfl
                                                                                have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40, 0, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q389) (@Eq.refl Bool true)
                                                                                let q397 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q79
                                                                                let q398 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q389
                                                                                have q399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q395 q396 (@RankCircuits.Cash.Proof.aj ℝ q3 q397 q398)
                                                                                have q400 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q382 q387) (RankCircuits.Cash.Proof.heqMul _ _ _ q394 q399)
                                                                                  (@RankCircuits.Cash.Proof.right0 ℝ _ q397 q398 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q385 _ q397 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q397)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q385 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q398))
                                                                                have q401 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q104
                                                                                let q402 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q104) 1 RankCircuits.Cash.Proof.eps
                                                                                have q403 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q402 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q405 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377)
                                                                                have q406 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q404 q405
                                                                                have q407 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q401 q376 q105 q403 q406
                                                                                have q408 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q407)
                                                                                have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 48, 0⟩) (⟨0, 48, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q377) rfl
                                                                                have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 48, 0⟩) (⟨96, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) (@Eq.refl Bool true)
                                                                                let q411 := RankCircuits.Cash.Proof.leaf ⟨96, 0, 0⟩ q402
                                                                                have q412 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 48, 0⟩ q377) q411
                                                                                have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q409 q410 q412
                                                                                have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q377 (⟨48, 0, 0⟩) (⟨0, 48, 0⟩) rfl
                                                                                have q415 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨48, 0, 0⟩ q377) q397 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 48, 0⟩ q377) RankCircuits.Cash.Proof.z q397 q414 (@RankCircuits.Cash.Proof.azl ℝ q3 q397)
                                                                                have q416 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q415 (@RankCircuits.Cash.Proof.aj ℝ q3 q397 q411)
                                                                                let q417 := RankCircuits.Cash.Proof.node q397 q411
                                                                                have q418 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q416 (@RankCircuits.Cash.Proof.aj ℝ q3 q385 q417)
                                                                                have q419 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q385 q417) q398
                                                                                have q420 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q418 q419
                                                                                have q421 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q400 (RankCircuits.Cash.Proof.heqMul _ _ _ q408 q413) q420
                                                                                have q422 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q370 q375) q421
                                                                                  (@RankCircuits.Cash.Proof.right0 ℝ _ _ q398 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q373 q385 q417 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q385)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q373 q417) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q398))
                                                                                have q424 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q194 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                                                                                have q425 := @RankCircuits.Cash.Proof.right1 ℝ _ q344 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q194) q210 RankCircuits.Cash.Proof.z q344 q424
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ q3 q344)
                                                                                have q426 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q425 (@RankCircuits.Cash.Proof.aj ℝ q3 q274 q344)
                                                                                have q427 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q79 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                                have q428 := @RankCircuits.Cash.Proof.right0 ℝ _ q397 q411 q184 RankCircuits.Cash.Proof.z q411 q427 (@RankCircuits.Cash.Proof.azl ℝ q3 q411)
                                                                                let q429 := RankCircuits.Cash.Proof.node q373 q411
                                                                                have q430 := @RankCircuits.Cash.Proof.right1 ℝ _ q373 q417 q184 q411 q429 q428 (@RankCircuits.Cash.Proof.aj ℝ q3 q373 q411)
                                                                                let q431 := RankCircuits.Cash.Proof.node q274 q344
                                                                                have q432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q426 q430 (@RankCircuits.Cash.Proof.aj ℝ q3 q431 q429)
                                                                                have q433 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                                                                have q434 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q214 (⟨24, 0, 0⟩) (⟨0, 24, 0⟩) rfl
                                                                                have q435 := @RankCircuits.Cash.Proof.both ℝ _ q183 q229 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 40, 0⟩ q76) q385 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q433 q434 q30
                                                                                let q436 := RankCircuits.Cash.Proof.node q431 q429
                                                                                have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q435 q432 (@RankCircuits.Cash.Proof.azl ℝ q3 q436)
                                                                                have q438 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                                let q439 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q81
                                                                                have q440 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q438 (@RankCircuits.Cash.Proof.aj ℝ q3 q347 q439)
                                                                                let q441 := RankCircuits.Cash.Proof.node q347 q439
                                                                                let q442 := RankCircuits.Cash.Proof.node q350 q398
                                                                                have q443 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q440 (@RankCircuits.Cash.Proof.aj ℝ q3 q441 q442)
                                                                                have q444 := @RankCircuits.Cash.Proof.aj ℝ q3 q436 (RankCircuits.Cash.Proof.node q441 q442)
                                                                                have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q437 q443 q444
                                                                                have q447 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q251 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q449 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q402
                                                                                have q450 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q448 (@RankCircuits.Cash.Proof.azr ℝ q3 q449)
                                                                                have q451 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q254 q401 q106 q447 q450
                                                                                have q452 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q451)
                                                                                have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) rfl
                                                                                have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
                                                                                let q455 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q251
                                                                                have q456 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q402) q455
                                                                                have q457 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q453 q454 q456
                                                                                let q459 := RankCircuits.Cash.Proof.node q329 q56
                                                                                have q460 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.azr ℝ q3 q329)
                                                                                have q462 := fun (q458 : RankCircuits.Cash.L.D q459 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q128 q8
                                                                                  (@RankCircuits.Cash.Proof.left1 ℝ _ q127 _ q5 _ q127 q40 (@RankCircuits.Cash.Proof.azr ℝ _ q127)) q460 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q3 q127)
                                                                                  (@RankCircuits.Cash.L.topD ℝ q3 q5) (RankCircuits.Cash.L.packD _ _ q141) q458 rfl
                                                                                have q463 := @RankCircuits.Cash.L.unpackD ℝ q3 q459 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q462)
                                                                                have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q328) rfl
                                                                                have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q464 q465 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q467 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q452 q457) (RankCircuits.Cash.Proof.heqMul _ _ _ q463 q466)
                                                                                  (@RankCircuits.Cash.Proof.left1 ℝ _ _ q455 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q455 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q455 _)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                have q468 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q469 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q470 := @RankCircuits.Cash.Proof.left1 ℝ _ q250 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q81) (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ q81) RankCircuits.Cash.Proof.z q250 q469 (@RankCircuits.Cash.Proof.azr ℝ q3 q250)
                                                                                have q471 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q85 q253 q130 q468 q470
                                                                                have q472 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q471)
                                                                                have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) rfl
                                                                                have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                                                                let q475 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q249
                                                                                have q476 := @RankCircuits.Cash.Proof.aj ℝ q3 q475 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q81)
                                                                                have q477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q473 q474 q476
                                                                                have q478 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q467 (RankCircuits.Cash.Proof.heqMul _ _ _ q472 q477)
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ q475 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q475) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                have q479 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q286
                                                                                have q480 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q358 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q358 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q482 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q286) 1 RankCircuits.Cash.Proof.eps
                                                                                let q483 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q482
                                                                                have q484 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q481 (@RankCircuits.Cash.Proof.azl ℝ q3 q483)
                                                                                have q485 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q355 q479 q288 q480 q484
                                                                                have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q482 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q481 q486 q30
                                                                                have q488 := RankCircuits.Cash.L.negD _ _ 4 q487 (RankCircuits.Cash.L.packD _ _ q485)
                                                                                have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                                                                have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                                                                have q491 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q489 q490 (@RankCircuits.Cash.Proof.aj ℝ _ q359 _)
                                                                                have q492 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q491 q488
                                                                                have q493 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q359 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 1⟩ q482)) RankCircuits.Cash.Proof.Kind.eq q492
                                                                                have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                                                                have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                                                                have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q494 q495 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q497 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q482 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q482 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q499 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q498 q310
                                                                                have q500 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q479 q280 q284 q497 q499
                                                                                have q501 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q309 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q498 q501 q30
                                                                                have q503 := RankCircuits.Cash.L.negD _ _ 4 q502 (RankCircuits.Cash.L.packD _ _ q500)
                                                                                have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                                                                have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q309) rfl
                                                                                have q506 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q504 q505 (@RankCircuits.Cash.Proof.aj ℝ _ q483 _)
                                                                                have q507 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q506 q503
                                                                                have q508 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q483 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 1⟩ q309)) RankCircuits.Cash.Proof.Kind.eq q507
                                                                                have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                                                                have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q309) rfl
                                                                                have q511 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q509 q510 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q512 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q493 q496) (RankCircuits.Cash.Proof.heqMul _ _ _ q508 q511)
                                                                                  (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q482 _ _
                                                                                  (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                have q515 := fun (q513 : RankCircuits.Cash.L.D q313 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q280 q47 q281
                                                                                  (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q50 q310) _ _ 4 3 (@RankCircuits.Cash.L.topD ℝ q3 q279) (@RankCircuits.Cash.L.topD ℝ q3 q46)
                                                                                  (RankCircuits.Cash.L.packD _ _ q308) (@RankCircuits.Cash.L.negD ℝ _ q313 _ 3 q312 q513) rfl
                                                                                have q516 := @RankCircuits.Cash.L.unpackD ℝ q3 q313 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q515)
                                                                                have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q49) rfl
                                                                                have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q309) rfl
                                                                                have q519 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q517 q518 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q520 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q512 (RankCircuits.Cash.Proof.heqMul _ _ _ q516 q519)
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q309 _ _ (@Eq.refl Bool true))
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                                                let q522 := RankCircuits.Cash.Proof.node q449 (RankCircuits.Cash.Proof.node q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389))
                                                                                have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q524 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q389)
                                                                                have q525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q523 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q92 q524) q524
                                                                                have q526 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q401 q85 q388 q102 (@RankCircuits.Cash.Proof.aj ℝ q3 q449 q91) q525
                                                                                have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q528 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q529 := @RankCircuits.Cash.Proof.both ℝ _ q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389) q82 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨1, 0, 0⟩ q389) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q262 q528 q30
                                                                                have q530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q527 q529 q30
                                                                                have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) rfl
                                                                                have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                                                                have q536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q389) rfl
                                                                                let q537 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q81
                                                                                let q538 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ q389
                                                                                have q539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q535 q536 (@RankCircuits.Cash.Proof.aj ℝ q3 q537 q538)
                                                                                have q540 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q402) (RankCircuits.Cash.Proof.node q537 q538)
                                                                                have q541 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q534 q539 q540
                                                                                let q543 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q49
                                                                                have q544 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q402 (⟨0, 16, 0⟩) (⟨0, 80, 0⟩) (⟨0, 96, 0⟩) rfl
                                                                                let q545 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q358
                                                                                let q546 := RankCircuits.Cash.Proof.leaf ⟨0, 96, 0⟩ q402
                                                                                have q547 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q544 (@RankCircuits.Cash.Proof.aj ℝ q3 q545 q546)
                                                                                let q548 := RankCircuits.Cash.Proof.node q475 q543
                                                                                let q549 := RankCircuits.Cash.Proof.node q545 q546
                                                                                have q550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q475 q543) q547 (@RankCircuits.Cash.Proof.aj ℝ q3 q548 q549)
                                                                                have q551 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨64, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                                let q552 := RankCircuits.Cash.Proof.node q455 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q328)
                                                                                have q553 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q551 (@RankCircuits.Cash.Proof.aj ℝ q3 q552 q244)
                                                                                let q554 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ q6
                                                                                let q555 := RankCircuits.Cash.Proof.node q552 q244
                                                                                let q556 := RankCircuits.Cash.Proof.node q554 q538
                                                                                have q557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 (@RankCircuits.Cash.Proof.aj ℝ q3 q554 q538) (@RankCircuits.Cash.Proof.aj ℝ q3 q555 q556)
                                                                                have q558 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q548 q549) (RankCircuits.Cash.Proof.node q555 q556)
                                                                                have q559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q550 q557 q558
                                                                                have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                have q562 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q49 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                have q563 := @RankCircuits.Cash.Proof.both ℝ _ q274 q344 q475 q543 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q561 q562 q30
                                                                                have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q358 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                                                                have q565 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨96, 0, 0⟩) (⟨0, 96, 0⟩) rfl
                                                                                have q566 := @RankCircuits.Cash.Proof.both ℝ _ q373 q411 q545 q546 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q564 q565 q30
                                                                                have q567 := @RankCircuits.Cash.Proof.both ℝ _ q431 q429 q548 q549 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q563 q566 q30
                                                                                have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                                have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q328 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                have q571 := @RankCircuits.Cash.Proof.both ℝ _ q271 q346 q455 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨6, 0, 0⟩ q328) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q569 q570 q30
                                                                                have q572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q571 q568 q30
                                                                                have q573 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q6 (⟨5, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q389 (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) rfl
                                                                                have q575 := @RankCircuits.Cash.Proof.both ℝ _ q350 q398 q554 q538 q56 RankCircuits.Cash.Proof.z q56 q573 q574 (@RankCircuits.Cash.Proof.azr ℝ q3 q56)
                                                                                have q576 := @RankCircuits.Cash.Proof.both ℝ _ q441 q442 q555 q556 RankCircuits.Cash.Proof.z q56 q56 q572 q575 (@RankCircuits.Cash.Proof.azl ℝ q3 q56)
                                                                                have q577 := @RankCircuits.Cash.Proof.both ℝ _ q436 (RankCircuits.Cash.Proof.node q441 q442) (RankCircuits.Cash.Proof.node q548 q549)
                                                                                  (RankCircuits.Cash.Proof.node q555 q556) RankCircuits.Cash.Proof.z q56 q56 q567 q576 (@RankCircuits.Cash.Proof.azl ℝ q3 q56)
                                                                                have q579 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q581 := fun (q1 : ¬w p ≤ marker p) => have q36 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) (marker p) (w p) rfl
                                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q37 := (RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q35 q36) :);
                                                                                  have q43 := (RankCircuits.Cash.L.negD _ _ 6 q42 (RankCircuits.Cash.L.negD _ _ 5 q39 q37) :); have q45 := (fun (q23 : RankCircuits.Cash.L.D
                                                                                  (RankCircuits.Cash.Proof.node q5 q25) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q9
                                                                                  (@RankCircuits.Cash.Proof.left0 ℝ _ _ q25 _ q5 _ q11 (@RankCircuits.Cash.Proof.aj ℝ _ q5 q25)) (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q23
                                                                                  (RankCircuits.Cash.L.packD _ _ q12) q43 (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q60 := (fun (q20 : RankCircuits.Cash.L.D q5 6) =>
                                                                                  RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q47 q48 q51 _ 5 _ 7 q20 (RankCircuits.Cash.L.packD _ _ q22) (RankCircuits.Cash.L.refute _ _ q45) q58
                                                                                  (@Eq.refl Bool true) :); have q61 := (@RankCircuits.Cash.L.weaken ℝ _ q5 1 3 rfl (RankCircuits.Cash.L.refute _ _ q60) :); have q63 := (fun (q14 : @Eq ℝ
                                                                                  (Nat.cast (w p)) 0) => have q19 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q18 q14 :);
                                                                                  have q62 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q19) (RankCircuits.Cash.L.negD _ _ _ q16 q61) :);
                                                                                  (RankCircuits.Cash.L.botD _ q62 :) :); have q69 := (fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)) 1) => have q67 := (fun (q64 : @LE.le ℝ _ 1 (Nat.cast (w p))) =>
                                                                                  have q65 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q5 _ _ q15
                                                                                  (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q28) q33) q64 :); have q66 := (RankCircuits.Cash.L.intersect _ 5 2
                                                                                  (RankCircuits.Cash.L.packD _ _ q65) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q41 q13) :); (RankCircuits.Cash.L.botD _ q66 :) :); (Or.elim
                                                                                  (RankCircuits.Cash.L.Rules.natGap (w p)) q63 q67 :) :); have q70 := (RankCircuits.Cash.L.negD _ _ _ q41 (RankCircuits.Cash.L.refute _ _ q69) :);
                                                                                  have q72 := (fun (q2 : RankCircuits.Cash.L.D q7 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q9 q11
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ q3 q7) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q3 q5) (RankCircuits.Cash.L.packD _ _ q12) q70 q2 rfl :);
                                                                                  have q73 := (@RankCircuits.Cash.L.unpackD ℝ q3 q7 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q72) :); have q143 := (fun
                                                                                  (q126 : RankCircuits.Cash.L.D q127 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q128 q8 (@RankCircuits.Cash.Proof.left1 ℝ _ q127 _ q5 _ q127 q40
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ _ q127)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q56 q7 _ _ q53 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 4 _ q126
                                                                                  (RankCircuits.Cash.L.refute _ _ q60) (RankCircuits.Cash.L.packD _ _ q141) (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q145 := (fun
                                                                                  (q121 : RankCircuits.Cash.L.D q122 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q124 _ 5 _ q121 q125 (RankCircuits.Cash.L.refute _ _ q143) rfl :);
                                                                                  have q147 := (fun (q117 : RankCircuits.Cash.L.D q118 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ q117 (@RankCircuits.Cash.L.topD ℝ q3 q118)
                                                                                  (RankCircuits.Cash.L.refute _ _ q145) rfl :); have q149 := (fun (q113 : RankCircuits.Cash.L.D q114 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q116 _ _ _ q113 (@RankCircuits.Cash.L.topD ℝ q3 q80) (RankCircuits.Cash.L.refute _ _ q147) rfl :);
                                                                                  have q151 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q149) q150 :); have q153 := (fun (q108 : RankCircuits.Cash.L.D q109 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ 5 _ q108 q112 q151 rfl :); have q155 := (fun (q103 : RankCircuits.Cash.L.D q104 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ 5 _ q103 q107 (RankCircuits.Cash.L.refute _ _ q153) rfl :); have q162 := (fun
                                                                                  (q159 : RankCircuits.Cash.L.D q160 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q106 _ _ _ q159 (@RankCircuits.Cash.L.topD ℝ q3 q160)
                                                                                  (RankCircuits.Cash.L.refute _ _ q155) rfl :); have q164 := (fun (q157 : RankCircuits.Cash.L.D q158 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q132 _ _ _ q157 (@RankCircuits.Cash.L.topD ℝ q3 q80) (RankCircuits.Cash.L.refute _ _ q162) rfl :);
                                                                                  have q166 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q164) q165 :); have q168 := (fun (q156 : RankCircuits.Cash.L.D q80 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q130 _ _ _ q156 (@RankCircuits.Cash.L.topD ℝ q3 q80) q166 rfl :); have q170 := (fun
                                                                                  (q100 : RankCircuits.Cash.L.D q101 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q155)
                                                                                  (RankCircuits.Cash.L.refute _ _ q168) q100 rfl :); have q172 := (fun (q98 : RankCircuits.Cash.L.D q78 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q99 _ _ _ (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q170) q98 rfl :);
                                                                                  have q174 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q172) q173 :); have q176 := (fun (q97 : RankCircuits.Cash.L.D q75 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q89 _ _ _ q174 (RankCircuits.Cash.L.refute _ _ q168) q97 rfl :); have q178 := (fun
                                                                                  (q74 : RankCircuits.Cash.L.D q83 3) => RankCircuits.Cash.L.orClash _ _ _ _ q96 (RankCircuits.Cash.L.refute _ _ q176) q74 :);
                                                                                  have q179 := (@RankCircuits.Cash.L.unpackD ℝ q3 q83 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q178) :); have q223 := (fun
                                                                                  (q213 : RankCircuits.Cash.L.D q215 3) => RankCircuits.Cash.L.orClash _ _ _ _ q221 (RankCircuits.Cash.L.refute _ _ q147) q213 :);
                                                                                  have q224 := (@RankCircuits.Cash.L.unpackD ℝ q3 q215 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q223) :);
                                                                                  have q239 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q207 q212)
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q224 q233) q238 :); have q247 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q179 q187) q239 q246 :); have q266 := (fun (q248 : RankCircuits.Cash.L.D q252 3) =>
                                                                                  RankCircuits.Cash.L.orClash _ _ _ _ q259 (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.negD _ _ _ q264 q248) :);
                                                                                  have q267 := (@RankCircuits.Cash.L.unpackD ℝ q3 q252 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q266) :); have q294 := (fun
                                                                                  (q289 : RankCircuits.Cash.L.D q290 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q292 _ _ _ (RankCircuits.Cash.L.refute _ _ q176)
                                                                                  (RankCircuits.Cash.L.refute _ _ q176) q289 rfl :); have q296 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q294) q295 :);
                                                                                  have q298 := (fun (q285 : RankCircuits.Cash.L.D q286 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q288 _ _ _ q296 q296 q285 rfl :); have q300 := (fun
                                                                                  (q282 : RankCircuits.Cash.L.D q279 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q284 _ _ _ (RankCircuits.Cash.L.refute _ _ q298)
                                                                                  (RankCircuits.Cash.L.refute _ _ q298) q282 rfl :); have q316 := (fun (q278 : RankCircuits.Cash.L.D q46 6) =>
                                                                                  RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q280 q47 q281 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q50 q310) _ _ 4 7
                                                                                  (RankCircuits.Cash.L.refute _ _ q300) q278 (RankCircuits.Cash.L.packD _ _ q308) q314 (@Eq.refl Bool true) :); have q318 := (fun
                                                                                  (q277 : RankCircuits.Cash.L.D q57 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q47 q48 q51 _ _ _ 6 (@RankCircuits.Cash.L.topD ℝ q3 q5)
                                                                                  (RankCircuits.Cash.L.refute _ _ q316) (RankCircuits.Cash.L.refute _ _ q45) (@RankCircuits.Cash.L.negD ℝ _ q57 _ 5 q54 q277) rfl :);
                                                                                  have q319 := (RankCircuits.Cash.L.negD _ _ _ q54 (RankCircuits.Cash.L.refute _ _ q318) :); have q320 := (@RankCircuits.Cash.L.unpackD ℝ q3
                                                                                  (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49) q7) RankCircuits.Cash.Proof.Kind.gt q319 :);
                                                                                  have q325 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q320 q321 q324 :);
                                                                                  have q343 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q325 (RankCircuits.Cash.Proof.heqMul _ _ _ q339 q342)
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q354 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q267 q276) q343 q353 :);
                                                                                  have q423 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q354 q422
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q398 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q349 q350 q398 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q350 q398)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q349 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                  have q446 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q247 q423 q445 :); have q532 := (fun
                                                                                  (q521 : RankCircuits.Cash.L.D q522 3) => RankCircuits.Cash.L.orClash _ _ _ _ q526 (RankCircuits.Cash.L.refute _ _ q170)
                                                                                  (RankCircuits.Cash.L.negD _ _ _ q530 q521) :); have q533 := (@RankCircuits.Cash.L.unpackD ℝ q3 q522 RankCircuits.Cash.Proof.Kind.eq
                                                                                  (RankCircuits.Cash.L.refute _ _ q532) :); have q542 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q520
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q533 q541) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                  have q560 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q478 q542 q559 :);
                                                                                  have q578 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q446 q560 q577 :);
                                                                                  have q580 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q73 q578 q579 :); (RankCircuits.Cash.Proof.hfalse q580 :)
                                                                                exact Classical.byContradiction q581)
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := spec p
                                                                                let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 100 RankCircuits.Cash.Proof.eps)
                                                                                let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                                                                                let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                                                                                let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                                let q10 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps
                                                                                let q11 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                                let q12 := RankCircuits.Cash.Proof.node q7 q11
                                                                                have q13 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q5
                                                                                have q14 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q9
                                                                                have q15 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p))
                                                                                have q16 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                                have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q16) rfl
                                                                                have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q17
                                                                                have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q16) rfl
                                                                                have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q19
                                                                                have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q16) rfl
                                                                                have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                                                have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 6 q16) rfl
                                                                                have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                                                have q25 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 12 12 q16
                                                                                have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                                                have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q26
                                                                                have q28 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 24 1 q16
                                                                                have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                                have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q29
                                                                                have q31 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 25 25 q16
                                                                                have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                                                have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q32
                                                                                have q34 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 50 50 q16
                                                                                have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q35
                                                                                have q37 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (w p))
                                                                                have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q39 := @RankCircuits.Cash.Proof.aj ℝ q4 q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                                                have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q36 (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q38) q39
                                                                                have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q40 (cast_w p)
                                                                                have q43 := fun (q3 : RankCircuits.Cash.L.D q12 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14 (@RankCircuits.Cash.Proof.left1 ℝ _ q5 _ q9 _ q5
                                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q5)) (@RankCircuits.Cash.Proof.left1 ℝ _ q7 q11 _ _ q7
                                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q7)) _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q4 q5)
                                                                                  (@RankCircuits.Cash.L.topD ℝ q4 q9) (RankCircuits.Cash.L.packD _ _ q41) q3 rfl
                                                                                have q44 := @RankCircuits.Cash.L.unpackD ℝ q4 q12 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q43)
                                                                                let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 34 RankCircuits.Cash.Proof.eps)
                                                                                let q47 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
                                                                                let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                                                let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 35 RankCircuits.Cash.Proof.eps)
                                                                                let q50 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
                                                                                let q51 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                                                                let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                                                                                let q53 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
                                                                                let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                                                                let q55 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q48 q51) q54
                                                                                have q56 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q46
                                                                                have q57 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q52
                                                                                have q58 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q49
                                                                                have q59 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 34 1 q16
                                                                                have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                                                                have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                                                                have q64 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.azl ℝ q4 q63)
                                                                                have q65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q61 (@RankCircuits.Cash.Proof.azr ℝ q4 q63)
                                                                                have q66 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q56 q57 q58 q60 (@RankCircuits.Cash.Proof.aj ℝ q4 q48 q54) q65
                                                                                have q69 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 17 17 q16
                                                                                have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                                let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 17 RankCircuits.Cash.Proof.eps)
                                                                                have q73 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 16 1 q16
                                                                                have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                                                                let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 16 RankCircuits.Cash.Proof.eps)
                                                                                have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 8 8 q16) rfl
                                                                                let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 8 RankCircuits.Cash.Proof.eps)
                                                                                have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 4 4 q16) rfl
                                                                                let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 4 RankCircuits.Cash.Proof.eps)
                                                                                have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 2 q16) rfl
                                                                                let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)
                                                                                let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
                                                                                let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
                                                                                have q90 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q21)
                                                                                let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 12 RankCircuits.Cash.Proof.eps)
                                                                                have q93 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q23)
                                                                                let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 24 RankCircuits.Cash.Proof.eps)
                                                                                let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 25 RankCircuits.Cash.Proof.eps)
                                                                                let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 50 RankCircuits.Cash.Proof.eps)
                                                                                have q100 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q32)
                                                                                have q103 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                                                                  (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q4 q2)
                                                                                let q105 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                                                                                let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105
                                                                                have q107 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                                                                have q108 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                                                                have q109 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
                                                                                have q110 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q109 (@RankCircuits.Cash.Proof.normOne ℝ q4)
                                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q113 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                                have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q112 q113
                                                                                have q115 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q110 q114
                                                                                have q116 := @RankCircuits.Cash.Proof.ajs ℝ q4 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                have q117 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q9) q106
                                                                                have q118 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q116 q117
                                                                                have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 q115 q118
                                                                                have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q123 q38 q113
                                                                                have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q122 q113
                                                                                have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q127 q113
                                                                                have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q128 q112 q113
                                                                                let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                                                                                have q133 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q132
                                                                                have q134 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                                                                let q135 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q132) 1 RankCircuits.Cash.Proof.eps
                                                                                have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                                have q138 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.azl ℝ q4 q137)
                                                                                have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q140 q113
                                                                                let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q135
                                                                                let q143 := RankCircuits.Cash.Proof.node q142 q11
                                                                                have q144 := RankCircuits.Cash.L.negD _ _ _ q141 (@RankCircuits.Cash.L.topD ℝ q4 q143)
                                                                                have q155 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q26)
                                                                                have q165 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q17)
                                                                                have q180 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q70)
                                                                                have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q187 := @RankCircuits.Cash.Proof.both ℝ _ q48 q51 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ q47) q63 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q185 q186 q113
                                                                                have q188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q184 q113
                                                                                have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 6⟩) (⟨0, 20, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 6⟩) (⟨0, 20, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) (@Eq.refl Bool true)
                                                                                have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20, 6⟩) (⟨20, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
                                                                                let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 6⟩ q47
                                                                                let q196 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 6⟩ q50
                                                                                have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@RankCircuits.Cash.Proof.aj ℝ q4 q195 q196)
                                                                                have q198 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q195 q196) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 6⟩ q53)
                                                                                have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q192 q198
                                                                                have q200 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q89
                                                                                have q201 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q92
                                                                                let q202 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q89) 1 RankCircuits.Cash.Proof.eps
                                                                                have q203 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q202 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q202 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q205 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
                                                                                let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                                                                                have q207 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q204 (@RankCircuits.Cash.Proof.azr ℝ q4 q206)
                                                                                have q208 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q200 q201 q23 q203 q207
                                                                                have q209 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q208)
                                                                                have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q205) (@Eq.refl Bool true)
                                                                                have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) (@Eq.refl Bool true)
                                                                                let q212 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q205
                                                                                have q213 := @RankCircuits.Cash.Proof.aj ℝ q4 q212 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q202)
                                                                                have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 q213
                                                                                have q215 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q87
                                                                                let q216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q87) 1 RankCircuits.Cash.Proof.eps
                                                                                have q217 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q219 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202)
                                                                                have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q218 q219
                                                                                have q221 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q215 q200 q21 q217 q220
                                                                                have q222 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q221)
                                                                                have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) rfl
                                                                                have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q216) (@Eq.refl Bool true)
                                                                                let q225 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q216
                                                                                have q226 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q202) q225
                                                                                have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q224 q226
                                                                                have q228 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q209 q214) (RankCircuits.Cash.Proof.heqMul _ _ _ q222 q227)
                                                                                  (@RankCircuits.Cash.Proof.right0 ℝ _ _ q225 _ q212 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q212 _ _ _ q212 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q202 _ _
                                                                                  (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q212)) (@RankCircuits.Cash.Proof.aj ℝ _ q212 q225))
                                                                                have q230 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q85
                                                                                have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q233 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q85) 1 RankCircuits.Cash.Proof.eps
                                                                                let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q233
                                                                                have q235 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q4 q234)
                                                                                have q236 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q57 q230 q17 q231 q235
                                                                                have q237 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q236)
                                                                                have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨96, 0, 6⟩) (⟨96, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) (@Eq.refl Bool true)
                                                                                have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨96, 0, 6⟩) (⟨0, 192, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                have q240 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨96, 0, 6⟩ q233) (RankCircuits.Cash.Proof.leaf ⟨0, 192, 6⟩ q53)
                                                                                have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 q240
                                                                                have q242 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q99
                                                                                let q243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
                                                                                have q244 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q243 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q246 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q243
                                                                                let q247 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q243
                                                                                have q248 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 q246 q247 RankCircuits.Cash.Proof.z q7 q245 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
                                                                                have q249 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q242 q13 q35 q244 q248
                                                                                have q250 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q249)
                                                                                have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) (@Eq.refl Bool true)
                                                                                have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q243) (@Eq.refl Bool true)
                                                                                let q253 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                                have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@RankCircuits.Cash.Proof.aj ℝ q4 q253 q247)
                                                                                let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 140 RankCircuits.Cash.Proof.eps)
                                                                                have q258 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q257
                                                                                have q259 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q4 q257)
                                                                                have q261 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 70 70 q16
                                                                                have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
                                                                                let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 70 RankCircuits.Cash.Proof.eps)
                                                                                have q265 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 35 35 q16
                                                                                have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 rfl
                                                                                have q269 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q266)
                                                                                have q273 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q83
                                                                                have q274 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q273 q80
                                                                                have q275 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q274 q77
                                                                                have q276 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q74
                                                                                have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q70
                                                                                have q278 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q60
                                                                                have q279 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q278 q266
                                                                                have q280 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q279 q262
                                                                                have q281 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q280 (RankCircuits.Cash.Proof.normNeg _ _ _ q109 q112) (@RankCircuits.Cash.Proof.aj ℝ q4 q257 q106)
                                                                                have q282 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q281 (cast_spec p)
                                                                                let q283 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q257) 1 RankCircuits.Cash.Proof.eps
                                                                                have q284 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283)
                                                                                have q285 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q136 q284
                                                                                have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q286 q113
                                                                                let q288 := RankCircuits.Cash.Proof.node q142 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q283)
                                                                                have q289 := RankCircuits.Cash.L.negD _ _ _ q287 (@RankCircuits.Cash.L.topD ℝ q4 q288)
                                                                                let q295 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135
                                                                                have q297 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                                                                have q298 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q95
                                                                                have q299 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q205 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q205 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q301 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                                                                                let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
                                                                                have q303 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q300 (@RankCircuits.Cash.Proof.azl ℝ q4 q302)
                                                                                have q304 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q201 q298 q26 q299 q303
                                                                                have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q305 q113
                                                                                have q307 := RankCircuits.Cash.L.negD _ _ 4 q306 (RankCircuits.Cash.L.packD _ _ q304)
                                                                                have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q205) rfl
                                                                                have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                let q310 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q301
                                                                                have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q309 (@RankCircuits.Cash.Proof.aj ℝ q4 q206 q310)
                                                                                have q312 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q311 q307
                                                                                have q313 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q206 q310) RankCircuits.Cash.Proof.Kind.eq q312
                                                                                have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q205) rfl
                                                                                have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                let q316 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q205
                                                                                let q317 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q301
                                                                                have q318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@RankCircuits.Cash.Proof.aj ℝ q4 q316 q317)
                                                                                have q322 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q264
                                                                                have q323 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q325 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q264) 1 RankCircuits.Cash.Proof.eps
                                                                                let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325
                                                                                have q327 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.azl ℝ q4 q326)
                                                                                have q328 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q58 q322 q266 q323 q327
                                                                                have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q330 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q324 q329 q113
                                                                                have q331 := RankCircuits.Cash.L.negD _ _ 4 q330 (RankCircuits.Cash.L.packD _ _ q328)
                                                                                have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
                                                                                have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q333 (@RankCircuits.Cash.Proof.aj ℝ _ q63 _)
                                                                                have q335 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q334 q331
                                                                                have q336 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q63 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 1⟩ q325)) RankCircuits.Cash.Proof.Kind.eq q335
                                                                                have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 6⟩) (⟨0, 20, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
                                                                                have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20, 6⟩) (⟨10, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                have q339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q337 q338 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                let q341 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q216
                                                                                let q342 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q234 q341) q54
                                                                                have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216
                                                                                have q345 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.azl ℝ q4 q344)
                                                                                have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q345 q61 (@RankCircuits.Cash.Proof.azr ℝ q4 q344)
                                                                                have q347 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q230 q57 q215 q19 (@RankCircuits.Cash.Proof.aj ℝ q4 q234 q54) q346
                                                                                have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q350 := @RankCircuits.Cash.Proof.both ℝ _ q234 q341 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ q233) q344 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q348 q349 q113
                                                                                have q351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q350 q184 q113
                                                                                have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) rfl
                                                                                have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q216) rfl
                                                                                let q358 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q233
                                                                                let q359 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q216
                                                                                have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@RankCircuits.Cash.Proof.aj ℝ q4 q358 q359)
                                                                                have q361 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q358 q359) (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q53)
                                                                                have q362 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q360 q355 q361
                                                                                let q364 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q72) 1 RankCircuits.Cash.Proof.eps
                                                                                let q365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q364
                                                                                let q366 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
                                                                                let q367 := RankCircuits.Cash.Proof.node q365 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ q366))
                                                                                have q368 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q76
                                                                                have q369 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q72
                                                                                let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q366
                                                                                have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q372 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q61 q371 q113
                                                                                have q373 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q372 (@RankCircuits.Cash.Proof.azr ℝ q4 q365)
                                                                                have q374 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q368 q57 q369 q74 (@RankCircuits.Cash.Proof.ajs ℝ q4 q370 q54) q373
                                                                                have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 6⟩) (⟨40, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q364) (@Eq.refl Bool true)
                                                                                have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 6⟩) (⟨0, 40, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 6⟩) (⟨0, 40, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) rfl
                                                                                have q381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q380 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                let q382 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 6⟩ q364
                                                                                let q383 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 6⟩ q366
                                                                                have q384 := @RankCircuits.Cash.Proof.aj ℝ q4 q382 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 6⟩ q53) q383)
                                                                                have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q381 q384
                                                                                let q386 := RankCircuits.Cash.Proof.node q359 q382
                                                                                have q387 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q382) (@RankCircuits.Cash.Proof.aj ℝ q4 q358 q386)
                                                                                have q388 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨32, 0, 0⟩) (⟨0, 40, 6⟩) (⟨184, 0, 6⟩) rfl
                                                                                let q389 := RankCircuits.Cash.Proof.leaf ⟨184, 0, 6⟩ q53
                                                                                have q390 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q388 (@RankCircuits.Cash.Proof.aj ℝ q4 q389 q383)
                                                                                have q391 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q358 q386) (RankCircuits.Cash.Proof.node q389 q383)
                                                                                have q392 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q387 q390 q391
                                                                                have q394 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q82
                                                                                have q395 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q79
                                                                                let q396 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
                                                                                have q397 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q396 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q398 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q396 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q399 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
                                                                                let q400 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q399
                                                                                have q401 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q398 (@RankCircuits.Cash.Proof.azr ℝ q4 q400)
                                                                                have q402 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q394 q395 q80 q397 q401
                                                                                have q403 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q402)
                                                                                have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 6⟩) (⟨80, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q399) (@Eq.refl Bool true)
                                                                                have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80, 0, 6⟩) (⟨0, 160, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q396) (@Eq.refl Bool true)
                                                                                let q406 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 6⟩ q399
                                                                                let q407 := RankCircuits.Cash.Proof.leaf ⟨0, 160, 6⟩ q396
                                                                                have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q405 (@RankCircuits.Cash.Proof.aj ℝ q4 q406 q407)
                                                                                have q411 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q233 (⟨96, 0, 6⟩) (⟨32, 0, 0⟩) (⟨320, 0, 6⟩) rfl
                                                                                let q412 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 6⟩ q233
                                                                                let q413 := RankCircuits.Cash.Proof.node q295 q317
                                                                                let q414 := RankCircuits.Cash.Proof.node q253 q413
                                                                                have q415 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q411 (@RankCircuits.Cash.Proof.aj ℝ q4 q412 q414)
                                                                                let q416 := RankCircuits.Cash.Proof.node q412 q414
                                                                                let q417 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20, 6⟩ q50) (RankCircuits.Cash.Proof.node q386 q406)
                                                                                have q418 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q415 (@RankCircuits.Cash.Proof.aj ℝ q4 q416 q417)
                                                                                have q419 := @RankCircuits.Cash.Proof.aj ℝ q4 q316 (RankCircuits.Cash.Proof.node q416 q417)
                                                                                have q420 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q418 q419
                                                                                have q421 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨0, 192, 6⟩) (⟨184, 0, 6⟩) (⟨0, 8, 6⟩) rfl
                                                                                let q422 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 6⟩ q53
                                                                                have q423 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q422)
                                                                                let q424 := RankCircuits.Cash.Proof.node q247 q422
                                                                                have q425 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q423 (@RankCircuits.Cash.Proof.aj ℝ q4 q407 q424)
                                                                                let q426 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 6⟩ q325
                                                                                let q427 := RankCircuits.Cash.Proof.node q426 q137
                                                                                have q428 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q137 q426) (@RankCircuits.Cash.Proof.aj ℝ q4 q427 q383)
                                                                                let q429 := RankCircuits.Cash.Proof.node q427 q383
                                                                                have q430 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q407 q424) q429
                                                                                have q431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q425 q428 q430
                                                                                have q432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q420 q431 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q434 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q205 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                have q435 := @RankCircuits.Cash.Proof.left1 ℝ _ q195 q212 q316 RankCircuits.Cash.Proof.z q195 q434 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
                                                                                have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨20, 0, 6⟩) (⟨0, 20, 6⟩) rfl
                                                                                have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q216 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                have q438 := @RankCircuits.Cash.Proof.right0 ℝ _ q359 q382 q225 RankCircuits.Cash.Proof.z q382 q437 (@RankCircuits.Cash.Proof.azl ℝ q4 q382)
                                                                                let q439 := RankCircuits.Cash.Proof.node q382 q406
                                                                                have q440 := @RankCircuits.Cash.Proof.right0 ℝ _ q386 q406 q225 q382 q439 q438 (@RankCircuits.Cash.Proof.aj ℝ q4 q382 q406)
                                                                                have q441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q436 q440 (@RankCircuits.Cash.Proof.azl ℝ q4 q439)
                                                                                let q442 := RankCircuits.Cash.Proof.node q416 q439
                                                                                have q443 := @RankCircuits.Cash.Proof.right1 ℝ _ q416 q417 (RankCircuits.Cash.Proof.node q196 q225) q439 q442 q441 (@RankCircuits.Cash.Proof.aj ℝ q4 q416 q439)
                                                                                have q444 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q195 q212) (RankCircuits.Cash.Proof.node q196 q225) q316
                                                                                  (RankCircuits.Cash.Proof.node q416 q417) q195 q442 (RankCircuits.Cash.Proof.node q195 q442) q435 q443 (@RankCircuits.Cash.Proof.aj ℝ q4 q195 q442)
                                                                                have q445 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨0, 20, 6⟩) (⟨0, 8, 6⟩) (⟨0, 4, 0⟩) rfl
                                                                                let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q53
                                                                                have q447 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q445 (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q446)
                                                                                let q448 := RankCircuits.Cash.Proof.node q247 q446
                                                                                have q449 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q447 (@RankCircuits.Cash.Proof.aj ℝ q4 q407 q448)
                                                                                have q450 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q407 q448) q429
                                                                                have q451 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q449 q450
                                                                                have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q444 q451 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q454 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q233 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q396
                                                                                have q457 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q455 (@RankCircuits.Cash.Proof.azl ℝ q4 q456)
                                                                                have q458 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q230 q394 q83 q454 q457
                                                                                have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q396 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q460 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q233) q456 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q233)
                                                                                  (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q396) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q455 q459 q113
                                                                                have q461 := RankCircuits.Cash.L.negD _ _ 4 q460 (RankCircuits.Cash.L.packD _ _ q458)
                                                                                have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) rfl
                                                                                have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q396) rfl
                                                                                let q464 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q396
                                                                                have q465 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q463 (@RankCircuits.Cash.Proof.aj ℝ q4 q234 q464)
                                                                                have q466 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q465 q461
                                                                                have q467 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q234 q464) RankCircuits.Cash.Proof.Kind.eq q466
                                                                                have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 6⟩) (⟨0, 320, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) rfl
                                                                                have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320, 6⟩) (⟨160, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q396) rfl
                                                                                let q470 := RankCircuits.Cash.Proof.leaf ⟨0, 320, 6⟩ q233
                                                                                let q471 := RankCircuits.Cash.Proof.leaf ⟨160, 0, 6⟩ q396
                                                                                have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@RankCircuits.Cash.Proof.aj ℝ q4 q470 q471)
                                                                                let q474 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q97) 1 RankCircuits.Cash.Proof.eps
                                                                                let q475 := RankCircuits.Cash.Proof.node q302 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q474) q54)
                                                                                have q476 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q97
                                                                                have q477 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let q478 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q474
                                                                                have q479 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.azr ℝ q4 q478)
                                                                                have q480 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q477 q479 (@RankCircuits.Cash.Proof.azl ℝ q4 q478)
                                                                                have q481 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q298 q57 q476 q29 (@RankCircuits.Cash.Proof.aj ℝ q4 q302 q54) q480
                                                                                have q482 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q474 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q483 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q482 q184 q113
                                                                                have q484 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q305 q483 q113
                                                                                have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q474) rfl
                                                                                have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                have q491 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q489 q490 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                let q492 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q301
                                                                                let q493 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q474
                                                                                let q494 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q53
                                                                                have q495 := @RankCircuits.Cash.Proof.aj ℝ q4 q492 (RankCircuits.Cash.Proof.node q493 q494)
                                                                                have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q488 q491 q495
                                                                                have q498 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q474 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q499 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q474 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let q500 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
                                                                                have q501 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q499 (@RankCircuits.Cash.Proof.azl ℝ q4 q500)
                                                                                have q502 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q476 q242 q32 q498 q501
                                                                                have q503 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q504 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q474) q500 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q474)
                                                                                  (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q499 q503 q113
                                                                                have q505 := RankCircuits.Cash.L.negD _ _ 4 q504 (RankCircuits.Cash.L.packD _ _ q502)
                                                                                have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q474) rfl
                                                                                have q507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q243) rfl
                                                                                let q508 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q243
                                                                                have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q506 q507 (@RankCircuits.Cash.Proof.aj ℝ q4 q478 q508)
                                                                                have q510 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q509 q505
                                                                                have q511 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q478 q508) RankCircuits.Cash.Proof.Kind.eq q510
                                                                                have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q474) rfl
                                                                                have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q243) rfl
                                                                                let q514 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q474
                                                                                have q515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q512 q513 (@RankCircuits.Cash.Proof.aj ℝ q4 q514 q246)
                                                                                have q516 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q364 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q517 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q364 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q518 := @RankCircuits.Cash.Proof.left1 ℝ _ q48 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q364) (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ q364) RankCircuits.Cash.Proof.z q48 q517 (@RankCircuits.Cash.Proof.azr ℝ q4 q48)
                                                                                have q519 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q369 q56 q70 q516 q518
                                                                                have q520 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q519)
                                                                                have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 6⟩) (⟨20, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) rfl
                                                                                have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20, 0, 6⟩) (⟨0, 40, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q364) rfl
                                                                                let q523 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 6⟩ q47
                                                                                let q524 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 6⟩ q364
                                                                                have q525 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q521 q522 (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q524)
                                                                                have q526 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q511 q515) (RankCircuits.Cash.Proof.heqMul _ _ _ q520 q525)
                                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                let q527 := RankCircuits.Cash.Proof.node q470 q492
                                                                                let q528 := RankCircuits.Cash.Proof.node q527 q524
                                                                                have q529 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q527 q524) (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q528)
                                                                                have q530 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q474 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                have q531 := @RankCircuits.Cash.Proof.left1 ℝ _ q471 q493 q514 RankCircuits.Cash.Proof.z q471 q530 (@RankCircuits.Cash.Proof.azr ℝ q4 q471)
                                                                                let q532 := RankCircuits.Cash.Proof.node q246 q494
                                                                                have q533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q531 (@RankCircuits.Cash.Proof.ajs ℝ q4 q494 q246) (@RankCircuits.Cash.Proof.aj ℝ q4 q471 q532)
                                                                                let q534 := RankCircuits.Cash.Proof.node q471 q532
                                                                                have q535 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q523 q528) q534
                                                                                have q536 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q529 q533 q535
                                                                                have q538 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q325 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q539 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q325 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q540 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q539 q284
                                                                                have q541 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q322 q258 q262 q538 q540
                                                                                have q542 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q539 q542 q113
                                                                                have q544 := RankCircuits.Cash.L.negD _ _ 4 q543 (RankCircuits.Cash.L.packD _ _ q541)
                                                                                have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q283) rfl
                                                                                have q547 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q545 q546 (@RankCircuits.Cash.Proof.aj ℝ _ q326 _)
                                                                                have q548 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q547 q544
                                                                                have q549 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q326 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨0, 1, 1⟩ q283)) RankCircuits.Cash.Proof.Kind.eq q548
                                                                                have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 6⟩) (⟨0, 10, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                have q551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10, 6⟩) (⟨5, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q283) rfl
                                                                                have q552 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q550 q551 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q555 := fun (q553 : RankCircuits.Cash.L.D q288 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q258 q133 q259 q285 _ _ 4 3
                                                                                  (@RankCircuits.Cash.L.topD ℝ q4 q257) (@RankCircuits.Cash.L.topD ℝ q4 q132) (RankCircuits.Cash.L.packD _ _ q282)
                                                                                  (@RankCircuits.Cash.L.negD ℝ _ q288 _ 3 q287 q553) rfl
                                                                                have q556 := @RankCircuits.Cash.L.unpackD ℝ q4 q288 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q555)
                                                                                have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 6⟩) (⟨5, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q135) rfl
                                                                                have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 6⟩) (⟨0, 5, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q283) rfl
                                                                                have q559 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                have q560 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q549 q552) (RankCircuits.Cash.Proof.heqMul _ _ _ q556 q559)
                                                                                  (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q283 _ _
                                                                                  (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                have q562 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azl ℝ q4 q132)
                                                                                have q563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q122 q113
                                                                                have q566 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q109 q112)
                                                                                  (@RankCircuits.Cash.Proof.azl ℝ q4 q106)
                                                                                have q582 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 6⟩) rfl
                                                                                have q583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 6⟩) (⟨2, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q135) rfl
                                                                                have q586 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q399 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q587 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q399 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have q588 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q399) q370 (RankCircuits.Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ q399) RankCircuits.Cash.Proof.z q370 q587 (@RankCircuits.Cash.Proof.azl ℝ q4 q370)
                                                                                have q589 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q395 q368 q77 q586 q588
                                                                                have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q587 q590 q113
                                                                                have q592 := RankCircuits.Cash.L.negD _ _ 4 q591 (RankCircuits.Cash.L.packD _ _ q589)
                                                                                have q593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q399) rfl
                                                                                have q594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) rfl
                                                                                let q595 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q366
                                                                                have q596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q593 q594 (@RankCircuits.Cash.Proof.aj ℝ q4 q400 q595)
                                                                                have q597 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q596 q592
                                                                                have q598 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q400 q595) RankCircuits.Cash.Proof.Kind.eq q597
                                                                                have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 6⟩) (⟨0, 80, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q399) rfl
                                                                                have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 80, 6⟩) (⟨40, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) rfl
                                                                                let q601 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 6⟩ q399
                                                                                let q602 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 6⟩ q366
                                                                                have q603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q599 q600 (@RankCircuits.Cash.Proof.aj ℝ q4 q601 q602)
                                                                                let q605 := RankCircuits.Cash.Proof.node q142 q492
                                                                                have q606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q492 q142) (@RankCircuits.Cash.Proof.aj ℝ q4 q470 q605)
                                                                                let q607 := RankCircuits.Cash.Proof.node q470 q605
                                                                                let q608 := RankCircuits.Cash.Proof.node q524 q601
                                                                                have q609 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q606 (@RankCircuits.Cash.Proof.aj ℝ q4 q524 q601) (@RankCircuits.Cash.Proof.aj ℝ q4 q607 q608)
                                                                                let q610 := RankCircuits.Cash.Proof.node q607 q608
                                                                                have q611 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q610)
                                                                                let q612 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 6⟩ q325) q602
                                                                                have q613 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q523 q610) (RankCircuits.Cash.Proof.node q534 q612)
                                                                                have q614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q611 (@RankCircuits.Cash.Proof.aj ℝ q4 q534 q612) q613
                                                                                have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 20, 6⟩) (⟨20, 0, 6⟩) rfl
                                                                                have q617 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨320, 0, 6⟩) (⟨0, 320, 6⟩) rfl
                                                                                have q618 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                have q619 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q618 q113
                                                                                have q620 := @RankCircuits.Cash.Proof.left1 ℝ _ q253 q413 q605 RankCircuits.Cash.Proof.z q253 q619 (@RankCircuits.Cash.Proof.azr ℝ q4 q253)
                                                                                have q621 := @RankCircuits.Cash.Proof.both ℝ _ q412 q414 q470 q605 RankCircuits.Cash.Proof.z q253 q253 q617 q620 (@RankCircuits.Cash.Proof.azl ℝ q4 q253)
                                                                                have q622 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q364 (⟨40, 0, 6⟩) (⟨0, 40, 6⟩) rfl
                                                                                have q623 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q399 (⟨80, 0, 6⟩) (⟨0, 80, 6⟩) rfl
                                                                                have q624 := @RankCircuits.Cash.Proof.both ℝ _ q382 q406 q524 q601 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q622 q623 q113
                                                                                have q625 := @RankCircuits.Cash.Proof.both ℝ _ q416 q439 q607 q608 q253 RankCircuits.Cash.Proof.z q253 q621 q624 (@RankCircuits.Cash.Proof.azr ℝ q4 q253)
                                                                                have q626 := @RankCircuits.Cash.Proof.both ℝ _ q195 q442 q523 q610 RankCircuits.Cash.Proof.z q253 q253 q616 q625 (@RankCircuits.Cash.Proof.azl ℝ q4 q253)
                                                                                have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q396 (⟨0, 160, 6⟩) (⟨160, 0, 6⟩) rfl
                                                                                have q628 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                have q629 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                have q630 := @RankCircuits.Cash.Proof.both ℝ _ q247 q446 q246 q494 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q628 q629 q113
                                                                                have q631 := @RankCircuits.Cash.Proof.both ℝ _ q407 q448 q471 q532 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q627 q630 q113
                                                                                have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨0, 40, 6⟩) (⟨40, 0, 6⟩) rfl
                                                                                have q633 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q325 (⟨10, 0, 6⟩) (⟨0, 10, 6⟩) rfl
                                                                                have q634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q633 (@RankCircuits.Cash.Proof.azl ℝ q4 q137)
                                                                                have q635 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q634 q632 (@RankCircuits.Cash.Proof.azr ℝ q4 q137)
                                                                                have q636 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q631 q635 (@RankCircuits.Cash.Proof.azl ℝ q4 q137)
                                                                                have q637 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q636 (@RankCircuits.Cash.Proof.aj ℝ q4 q253 q137)
                                                                                have q639 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q640 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q639 q140 q113
                                                                                have q642 := fun (q1 : ¬w p ≤ q2) => have q120 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (w p) rfl
                                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q121 := (RankCircuits.Cash.Proof.certify _ _ _ _ q119 q120 :);
                                                                                  have q126 := (RankCircuits.Cash.L.negD _ _ 5 q125 (RankCircuits.Cash.L.packD _ _ q121) :); have q131 := (fun (q104 : RankCircuits.Cash.L.D
                                                                                  (RankCircuits.Cash.Proof.node q9 q106) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q107
                                                                                  (@RankCircuits.Cash.Proof.left0 ℝ _ _ q106 _ q9 _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q9 _ _ q9 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                  (@RankCircuits.Cash.Proof.azl ℝ _ q9)) (@RankCircuits.Cash.Proof.aj ℝ _ q9 q106)) (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q104
                                                                                  (RankCircuits.Cash.L.packD _ _ q108) (RankCircuits.Cash.L.negD _ _ 6 q129 q126) (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q146 := (fun
                                                                                  (q102 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q133 q134 q138 _ 5 _ 7 q102 (RankCircuits.Cash.L.packD _ _ q103)
                                                                                  (RankCircuits.Cash.L.refute _ _ q131) q144 (@Eq.refl Bool true) :); have q148 := (fun (q101 : RankCircuits.Cash.L.D q5 6) =>
                                                                                  RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14 (@RankCircuits.Cash.Proof.left1 ℝ _ q5 _ q9 _ q5 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl)
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ _ q5)) (@RankCircuits.Cash.Proof.left1 ℝ _ q7 q11 _ _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl)
                                                                                  (@RankCircuits.Cash.Proof.azr ℝ _ q7)) _ _ 4 _ q101 (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.packD _ _ q41)
                                                                                  (@RankCircuits.Cash.L.topD ℝ q4 q12) rfl :); have q150 := (fun (q98 : RankCircuits.Cash.L.D q99 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ 5 _ q98 q100 (RankCircuits.Cash.L.refute _ _ q148) rfl :); have q152 := (fun
                                                                                  (q96 : RankCircuits.Cash.L.D q97 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ q96 (@RankCircuits.Cash.L.topD ℝ q4 q97)
                                                                                  (RankCircuits.Cash.L.refute _ _ q150) rfl :); have q154 := (fun (q94 : RankCircuits.Cash.L.D q95 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ q94 (@RankCircuits.Cash.L.topD ℝ q4 q52) (RankCircuits.Cash.L.refute _ _ q152) rfl :);
                                                                                  have q156 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q154) q155 :); have q158 := (fun (q91 : RankCircuits.Cash.L.D q92 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ 5 _ q91 q93 q156 rfl :); have q160 := (fun (q88 : RankCircuits.Cash.L.D q89 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ 5 _ q88 q90 (RankCircuits.Cash.L.refute _ _ q158) rfl :); have q162 := (fun
                                                                                  (q86 : RankCircuits.Cash.L.D q87 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ q86 (@RankCircuits.Cash.L.topD ℝ q4 q87)
                                                                                  (RankCircuits.Cash.L.refute _ _ q160) rfl :); have q164 := (fun (q84 : RankCircuits.Cash.L.D q85 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ q84 (@RankCircuits.Cash.L.topD ℝ q4 q52) (RankCircuits.Cash.L.refute _ _ q162) rfl :);
                                                                                  have q166 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q164) q165 :); have q168 := (fun (q81 : RankCircuits.Cash.L.D q82 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q83 _ _ _ q166 q166 q81 rfl :); have q170 := (fun (q78 : RankCircuits.Cash.L.D q79 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q168) q78 rfl :); have q172 := (fun
                                                                                  (q75 : RankCircuits.Cash.L.D q76 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q170)
                                                                                  (RankCircuits.Cash.L.refute _ _ q170) q75 rfl :); have q175 := (fun (q173 : RankCircuits.Cash.L.D q52 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ q173 (@RankCircuits.Cash.L.topD ℝ q4 q52) q166 rfl :); have q177 := (fun
                                                                                  (q71 : RankCircuits.Cash.L.D q72 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q172)
                                                                                  (RankCircuits.Cash.L.refute _ _ q175) q71 rfl :); have q179 := (fun (q68 : RankCircuits.Cash.L.D q46 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q177) (RankCircuits.Cash.L.refute _ _ q177) q68 rfl :);
                                                                                  have q181 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q179) q180 :); have q183 := (fun (q67 : RankCircuits.Cash.L.D q49 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ _ _ q181 (RankCircuits.Cash.L.refute _ _ q175) q67 rfl :); have q190 := (fun
                                                                                  (q45 : RankCircuits.Cash.L.D q55 3) => RankCircuits.Cash.L.orClash _ _ _ _ q66 (RankCircuits.Cash.L.refute _ _ q183)
                                                                                  (RankCircuits.Cash.L.negD _ _ _ q188 q45) :); have q191 := (@RankCircuits.Cash.L.unpackD ℝ q4 q55 RankCircuits.Cash.Proof.Kind.eq
                                                                                  (RankCircuits.Cash.L.refute _ _ q190) :); have q229 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q191 q199) q228 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ q195 q196 q212 q225 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q195 q212) (@RankCircuits.Cash.Proof.aj ℝ _ q196 q225)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q268 := (fun (q263 : RankCircuits.Cash.L.D q264 4) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q266 _ _ _ (RankCircuits.Cash.L.refute _ _ q183) (RankCircuits.Cash.L.refute _ _ q183) q263 rfl :);
                                                                                  have q270 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q268) q269 :); have q272 := (fun (q260 : RankCircuits.Cash.L.D q257 6) =>
                                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q262 _ _ _ q270 q270 q260 rfl :); have q291 := (fun (q256 : RankCircuits.Cash.L.D q132 6) =>
                                                                                  RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q258 q133 q259 q285 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q272) q256
                                                                                  (RankCircuits.Cash.L.packD _ _ q282) q289 (@Eq.refl Bool true) :); have q293 := (fun (q255 : RankCircuits.Cash.L.D q143 5) =>
                                                                                  RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q133 q134 q138 _ _ _ 6 (@RankCircuits.Cash.L.topD ℝ q4 q9) (RankCircuits.Cash.L.refute _ _ q291)
                                                                                  (RankCircuits.Cash.L.refute _ _ q131) (@RankCircuits.Cash.L.negD ℝ _ q143 _ 5 q141 q255) rfl :); have q294 := (RankCircuits.Cash.L.negD _ _ _ q141
                                                                                  (RankCircuits.Cash.L.refute _ _ q293) :); have q296 := (@RankCircuits.Cash.L.unpackD ℝ q4
                                                                                  (RankCircuits.Cash.Proof.node q295 q137) RankCircuits.Cash.Proof.Kind.gt q294 :); have q319 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q296
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q313 q318) (@RankCircuits.Cash.Proof.left0 ℝ _ q295 q137 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q316 q317 q295 _ _
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q295 q317) (@RankCircuits.Cash.Proof.aj ℝ _ q316 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q137)) :);
                                                                                  have q320 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q250 q254) q319
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ q253 q247 _ q137 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q316 _ q253 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q253 _)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q316 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q247 q137) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                  have q321 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q237 q241) q320
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q316 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q316 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q247 q137 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q247)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ q137)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q353 := (fun (q340 : RankCircuits.Cash.L.D q342 3) =>
                                                                                  RankCircuits.Cash.L.orClash _ _ _ _ q347 (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.negD _ _ _ q351 q340) :);
                                                                                  have q354 := (@RankCircuits.Cash.L.unpackD ℝ q4 q342 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q353) :); have q376 := (fun
                                                                                  (q363 : RankCircuits.Cash.L.D q367 3) => RankCircuits.Cash.L.orClash _ _ _ _ q374 (RankCircuits.Cash.L.refute _ _ q177) q363 :);
                                                                                  have q377 := (@RankCircuits.Cash.L.unpackD ℝ q4 q367 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q376) :);
                                                                                  have q393 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q354 q362)
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q377 q385) q392 :); have q409 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q393
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q403 q408) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q406 q407 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q358 q386 q406 _ _
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q386 q406) (@RankCircuits.Cash.Proof.aj ℝ _ q358 _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q389 q383 q407 _ _
                                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ q389 q407) (@RankCircuits.Cash.Proof.aj ℝ _ _ q383)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                  have q410 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q336 q339) q409
                                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q358 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q358 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q383 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q383)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                  have q433 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q321 q410 q432 :);
                                                                                  have q453 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q229 q433 q452 :); have q486 := (fun
                                                                                  (q473 : RankCircuits.Cash.L.D q475 3) => RankCircuits.Cash.L.orClash _ _ _ _ q481 (RankCircuits.Cash.L.refute _ _ q152)
                                                                                  (RankCircuits.Cash.L.negD _ _ _ q484 q473) :); have q487 := (@RankCircuits.Cash.L.unpackD ℝ q4 q475 RankCircuits.Cash.Proof.Kind.eq
                                                                                  (RankCircuits.Cash.L.refute _ _ q486) :); have q497 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q467 q472)
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q487 q496) (@RankCircuits.Cash.Proof.both ℝ _ q470 q471 q492 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q470 q492)
                                                                                  (@RankCircuits.Cash.Proof.right0 ℝ _ q493 q494 q471 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q471 q493) (@RankCircuits.Cash.Proof.aj ℝ _ _ q494))
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                  have q537 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q497 q526 q536 :);
                                                                                  have q569 := (@RankCircuits.Cash.L.weaken ℝ _ q132 1 3 rfl (RankCircuits.Cash.L.refute _ _ q291) :); have q571 := (fun (q565 : @Eq ℝ (Nat.cast q2) 0) =>
                                                                                  have q567 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q566 q565 :);
                                                                                  have q568 := (@RankCircuits.Cash.L.packD ℝ _ q106 RankCircuits.Cash.Proof.Kind.eq q567 :); have q570 := (RankCircuits.Cash.L.intersect _ 4 3 q568
                                                                                  (RankCircuits.Cash.L.negD _ _ _ q112 q569) :); (RankCircuits.Cash.L.botD _ q570 :) :); have q577 := (fun (q564 : RankCircuits.Cash.L.D
                                                                                  (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q106) 1) => have q575 := (fun (q572 : @LE.le ℝ _ 1
                                                                                  (Nat.cast q2)) => have q573 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q132 _ _ q109
                                                                                  (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q111) (@RankCircuits.Cash.Proof.ajs ℝ _ q132 _)) q572 :);
                                                                                  have q574 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q573) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q563 q564) :);
                                                                                  (RankCircuits.Cash.L.botD _ q574 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap q2) q571 q575 :) :); have q578 := (RankCircuits.Cash.L.negD _ _ _ q563
                                                                                  (RankCircuits.Cash.L.refute _ _ q577) :); have q580 := (fun (q561 : RankCircuits.Cash.L.D q142 2) =>
                                                                                  RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q133 q107 q562 (@RankCircuits.Cash.Proof.azr ℝ q4 q142) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q132)
                                                                                  (RankCircuits.Cash.L.packD _ _ q108) q578 q561 rfl :); have q581 := (@RankCircuits.Cash.L.unpackD ℝ q4 q142 RankCircuits.Cash.Proof.Kind.ge
                                                                                  (RankCircuits.Cash.L.refute _ _ q580) :); have q584 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q581 q582 q583 :);
                                                                                  have q585 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q560 q584
                                                                                  (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q142 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q135 _ _ _ (@Eq.refl Bool true))
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q142 _)) :); have q604 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q585
                                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q598 q603) (@RankCircuits.Cash.Proof.both ℝ _ q142 _ q601 q602 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q142 q601)
                                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ q602) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                  have q615 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q537 q604 q614 :);
                                                                                  have q638 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q453 q615 q637 :);
                                                                                  have q641 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 q638 q640 :); (RankCircuits.Cash.Proof.hfalse q641 :)
                                                                                exact Classical.byContradiction q642))
set_option maxHeartbeats 4000000 in
theorem full_hi (i) : p.full i ≤ p.spec := by cases i <;> simp only [full] <;> (first
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 := spec p
                                                                                   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                   let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 100 RankCircuits.Cash.Proof.eps)
                                                                                   let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                   let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                                   let q10 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q11 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                                   let q12 := RankCircuits.Cash.Proof.node q7 q11
                                                                                   have q13 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q5
                                                                                   have q14 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q9
                                                                                   have q15 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p))
                                                                                   have q16 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                                   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q16) rfl
                                                                                   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q17
                                                                                   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q16) rfl
                                                                                   have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q19
                                                                                   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q16) rfl
                                                                                   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                                                   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 6 q16) rfl
                                                                                   have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                                                   have q25 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 12 12 q16
                                                                                   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                                                   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q26
                                                                                   have q28 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 24 1 q16
                                                                                   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                                   have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q29
                                                                                   have q31 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 25 25 q16
                                                                                   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                                                   have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q32
                                                                                   have q34 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 50 50 q16
                                                                                   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                   have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q35
                                                                                   have q37 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (w p))
                                                                                   have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q39 := @RankCircuits.Cash.Proof.aj ℝ q4 q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                                                   have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q36 (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q38) q39
                                                                                   have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q40 (cast_w p)
                                                                                   have q43 := fun (q3 : RankCircuits.Cash.L.D q12 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q5 _ q9 _ q5 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q5))
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q7 q11 _ _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q7)) _ _ 4 _
                                                                                     (@RankCircuits.Cash.L.topD ℝ q4 q5) (@RankCircuits.Cash.L.topD ℝ q4 q9) (RankCircuits.Cash.L.packD _ _ q41) q3 rfl
                                                                                   have q44 := @RankCircuits.Cash.L.unpackD ℝ q4 q12 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q43)
                                                                                   let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 34 RankCircuits.Cash.Proof.eps)
                                                                                   let q47 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                                                   let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 35 RankCircuits.Cash.Proof.eps)
                                                                                   let q50 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q51 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                                                                   let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                                                                                   let q53 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                                                                   let q55 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q48 q51) q54
                                                                                   have q56 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q46
                                                                                   have q57 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q52
                                                                                   have q58 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q49
                                                                                   have q59 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 34 1 q16
                                                                                   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                                                                   have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                                                                   have q64 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.azl ℝ q4 q63)
                                                                                   have q65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q61 (@RankCircuits.Cash.Proof.azr ℝ q4 q63)
                                                                                   have q66 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q56 q57 q58 q60 (@RankCircuits.Cash.Proof.aj ℝ q4 q48 q54) q65
                                                                                   have q69 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 17 17 q16
                                                                                   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                                   let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 17 RankCircuits.Cash.Proof.eps)
                                                                                   have q73 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 16 1 q16
                                                                                   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                                                                   let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 16 RankCircuits.Cash.Proof.eps)
                                                                                   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 8 8 q16) rfl
                                                                                   let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 8 RankCircuits.Cash.Proof.eps)
                                                                                   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 4 4 q16) rfl
                                                                                   let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 4 RankCircuits.Cash.Proof.eps)
                                                                                   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 2 q16) rfl
                                                                                   let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)
                                                                                   let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
                                                                                   let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
                                                                                   have q90 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q21)
                                                                                   let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 12 RankCircuits.Cash.Proof.eps)
                                                                                   have q93 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q23)
                                                                                   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 24 RankCircuits.Cash.Proof.eps)
                                                                                   let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 25 RankCircuits.Cash.Proof.eps)
                                                                                   let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 50 RankCircuits.Cash.Proof.eps)
                                                                                   have q100 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q32)
                                                                                   have q103 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q4 q2)
                                                                                   let q105 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105
                                                                                   have q107 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                                                                   have q108 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                                                                   have q109 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
                                                                                   have q110 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q109 (@RankCircuits.Cash.Proof.normOne ℝ q4)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                   have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q113 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                                   have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q112 q113
                                                                                   have q115 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q110 q114
                                                                                   have q116 := @RankCircuits.Cash.Proof.ajs ℝ q4 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                   have q117 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q9) q106
                                                                                   have q118 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q116 q117
                                                                                   have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 q115 q118
                                                                                   have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q123 q38 q113
                                                                                   have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q122 q113
                                                                                   have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q127 q113
                                                                                   have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q128 q112 q113
                                                                                   let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                                                                                   have q133 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q132
                                                                                   have q134 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                                                                   let q135 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q132) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                                   have q138 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.azl ℝ q4 q137)
                                                                                   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q140 q113
                                                                                   let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q135
                                                                                   let q143 := RankCircuits.Cash.Proof.node q142 q11
                                                                                   have q144 := RankCircuits.Cash.L.negD _ _ _ q141 (@RankCircuits.Cash.L.topD ℝ q4 q143)
                                                                                   have q155 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q26)
                                                                                   have q165 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q17)
                                                                                   have q180 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q70)
                                                                                   have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q187 := @RankCircuits.Cash.Proof.both ℝ _ q48 q51 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q47) q63 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q185 q186 q113
                                                                                   have q188 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q184 q113
                                                                                   have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 6⟩) (⟨0, 20, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                   have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 6⟩) (⟨0, 20, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) (@Eq.refl Bool true)
                                                                                   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20, 6⟩) (⟨20, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
                                                                                   let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 6⟩ q47
                                                                                   let q196 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 6⟩ q50
                                                                                   have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@RankCircuits.Cash.Proof.aj ℝ q4 q195 q196)
                                                                                   have q198 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q195 q196) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 6⟩ q53)
                                                                                   have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q192 q198
                                                                                   have q200 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q89
                                                                                   have q201 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q92
                                                                                   let q202 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q89) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q203 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q202 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q202 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q205 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                                                                                   have q207 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q204 (@RankCircuits.Cash.Proof.azr ℝ q4 q206)
                                                                                   have q208 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q200 q201 q23 q203 q207
                                                                                   have q209 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q208)
                                                                                   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q205) (@Eq.refl Bool true)
                                                                                   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) (@Eq.refl Bool true)
                                                                                   let q212 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q205
                                                                                   have q213 := @RankCircuits.Cash.Proof.aj ℝ q4 q212 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q202)
                                                                                   have q214 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 q213
                                                                                   have q215 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q87
                                                                                   let q216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q87) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q217 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q219 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202)
                                                                                   have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q218 q219
                                                                                   have q221 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q215 q200 q21 q217 q220
                                                                                   have q222 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q221)
                                                                                   have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) rfl
                                                                                   have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q216) (@Eq.refl Bool true)
                                                                                   let q225 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q216
                                                                                   have q226 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q202) q225
                                                                                   have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q224 q226
                                                                                   have q228 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q209 q214) (RankCircuits.Cash.Proof.heqMul _ _ _ q222 q227)
                                                                                     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q225 _ q212 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q212 _ _ _ q212 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q202 _ _
                                                                                     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q212)) (@RankCircuits.Cash.Proof.aj ℝ _ q212 q225))
                                                                                   have q230 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q85
                                                                                   have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q233 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q85) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q233
                                                                                   have q235 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q4 q234)
                                                                                   have q236 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q57 q230 q17 q231 q235
                                                                                   have q237 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q236)
                                                                                   have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨96, 0, 6⟩) (⟨96, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) (@Eq.refl Bool true)
                                                                                   have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨96, 0, 6⟩) (⟨0, 192, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                   have q240 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨96, 0, 6⟩ q233) (RankCircuits.Cash.Proof.leaf ⟨0, 192, 6⟩ q53)
                                                                                   have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 q240
                                                                                   have q242 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q99
                                                                                   let q243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q244 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q243 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q246 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q243
                                                                                   let q247 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q243
                                                                                   have q248 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 q246 q247 RankCircuits.Cash.Proof.z q7 q245 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
                                                                                   have q249 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q242 q13 q35 q244 q248
                                                                                   have q250 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q249)
                                                                                   have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) (@Eq.refl Bool true)
                                                                                   have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q243) (@Eq.refl Bool true)
                                                                                   let q253 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                                   have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@RankCircuits.Cash.Proof.aj ℝ q4 q253 q247)
                                                                                   let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 140 RankCircuits.Cash.Proof.eps)
                                                                                   have q258 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q257
                                                                                   have q259 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q4 q257)
                                                                                   have q261 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 70 70 q16
                                                                                   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
                                                                                   let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 70 RankCircuits.Cash.Proof.eps)
                                                                                   have q265 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 35 35 q16
                                                                                   have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 rfl
                                                                                   have q269 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q266)
                                                                                   have q273 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q83
                                                                                   have q274 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q273 q80
                                                                                   have q275 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q274 q77
                                                                                   have q276 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q74
                                                                                   have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q70
                                                                                   have q278 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q60
                                                                                   have q279 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q278 q266
                                                                                   have q280 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q279 q262
                                                                                   have q281 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q280 (RankCircuits.Cash.Proof.normNeg _ _ _ q109 q112) (@RankCircuits.Cash.Proof.aj ℝ q4 q257 q106)
                                                                                   have q282 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q281 (cast_spec p)
                                                                                   let q283 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q257) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q284 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283)
                                                                                   have q285 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q136 q284
                                                                                   have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q286 q113
                                                                                   let q288 := RankCircuits.Cash.Proof.node q142 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q283)
                                                                                   have q289 := RankCircuits.Cash.L.negD _ _ _ q287 (@RankCircuits.Cash.L.topD ℝ q4 q288)
                                                                                   let q295 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135
                                                                                   have q297 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                                                                   have q298 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q95
                                                                                   have q299 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q205 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q205 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q301 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
                                                                                   have q303 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q300 (@RankCircuits.Cash.Proof.azl ℝ q4 q302)
                                                                                   have q304 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q201 q298 q26 q299 q303
                                                                                   have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q305 q113
                                                                                   have q307 := RankCircuits.Cash.L.negD _ _ 4 q306 (RankCircuits.Cash.L.packD _ _ q304)
                                                                                   have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q205) rfl
                                                                                   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                   let q310 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q301
                                                                                   have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q309 (@RankCircuits.Cash.Proof.aj ℝ q4 q206 q310)
                                                                                   have q312 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q311 q307
                                                                                   have q313 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q206 q310) RankCircuits.Cash.Proof.Kind.eq q312
                                                                                   have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q205) rfl
                                                                                   have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                   let q316 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q205
                                                                                   let q317 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q301
                                                                                   have q318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@RankCircuits.Cash.Proof.aj ℝ q4 q316 q317)
                                                                                   have q322 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q264
                                                                                   have q323 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q325 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q264) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325
                                                                                   have q327 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.azl ℝ q4 q326)
                                                                                   have q328 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q58 q322 q266 q323 q327
                                                                                   have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q330 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q324 q329 q113
                                                                                   have q331 := RankCircuits.Cash.L.negD _ _ 4 q330 (RankCircuits.Cash.L.packD _ _ q328)
                                                                                   have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
                                                                                   have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                   have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q333 (@RankCircuits.Cash.Proof.aj ℝ _ q63 _)
                                                                                   have q335 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q334 q331
                                                                                   have q336 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q63 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 1⟩ q325)) RankCircuits.Cash.Proof.Kind.eq q335
                                                                                   have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 6⟩) (⟨0, 20, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q50) rfl
                                                                                   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20, 6⟩) (⟨10, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                   have q339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q337 q338 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q341 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q216
                                                                                   let q342 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q234 q341) q54
                                                                                   have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216
                                                                                   have q345 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.azl ℝ q4 q344)
                                                                                   have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q345 q61 (@RankCircuits.Cash.Proof.azr ℝ q4 q344)
                                                                                   have q347 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q230 q57 q215 q19 (@RankCircuits.Cash.Proof.aj ℝ q4 q234 q54) q346
                                                                                   have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q350 := @RankCircuits.Cash.Proof.both ℝ _ q234 q341 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q233) q344 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q348 q349 q113
                                                                                   have q351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q350 q184 q113
                                                                                   have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                   have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) rfl
                                                                                   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q216) rfl
                                                                                   let q358 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q233
                                                                                   let q359 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q216
                                                                                   have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@RankCircuits.Cash.Proof.aj ℝ q4 q358 q359)
                                                                                   have q361 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q358 q359) (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q53)
                                                                                   have q362 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q360 q355 q361
                                                                                   let q364 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q72) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q364
                                                                                   let q366 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q367 := RankCircuits.Cash.Proof.node q365 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q366))
                                                                                   have q368 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q76
                                                                                   have q369 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q72
                                                                                   let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q366
                                                                                   have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q372 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q61 q371 q113
                                                                                   have q373 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q372 (@RankCircuits.Cash.Proof.azr ℝ q4 q365)
                                                                                   have q374 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q368 q57 q369 q74 (@RankCircuits.Cash.Proof.ajs ℝ q4 q370 q54) q373
                                                                                   have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 6⟩) (⟨40, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q364) (@Eq.refl Bool true)
                                                                                   have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 6⟩) (⟨0, 40, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                   have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 6⟩) (⟨0, 40, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) rfl
                                                                                   have q381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q380 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q382 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 6⟩ q364
                                                                                   let q383 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 6⟩ q366
                                                                                   have q384 := @RankCircuits.Cash.Proof.aj ℝ q4 q382 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 6⟩ q53) q383)
                                                                                   have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q381 q384
                                                                                   let q386 := RankCircuits.Cash.Proof.node q359 q382
                                                                                   have q387 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q382) (@RankCircuits.Cash.Proof.aj ℝ q4 q358 q386)
                                                                                   have q388 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨32, 0, 0⟩) (⟨0, 40, 6⟩) (⟨184, 0, 6⟩) rfl
                                                                                   let q389 := RankCircuits.Cash.Proof.leaf ⟨184, 0, 6⟩ q53
                                                                                   have q390 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q388 (@RankCircuits.Cash.Proof.aj ℝ q4 q389 q383)
                                                                                   have q391 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q358 q386) (RankCircuits.Cash.Proof.node q389 q383)
                                                                                   have q392 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q387 q390 q391
                                                                                   have q394 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q82
                                                                                   have q395 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q79
                                                                                   let q396 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q397 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q396 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q398 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q396 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q399 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q400 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q399
                                                                                   have q401 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q398 (@RankCircuits.Cash.Proof.azr ℝ q4 q400)
                                                                                   have q402 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q394 q395 q80 q397 q401
                                                                                   have q403 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q402)
                                                                                   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 6⟩) (⟨80, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q399) (@Eq.refl Bool true)
                                                                                   have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80, 0, 6⟩) (⟨0, 160, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q396) (@Eq.refl Bool true)
                                                                                   let q406 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 6⟩ q399
                                                                                   let q407 := RankCircuits.Cash.Proof.leaf ⟨0, 160, 6⟩ q396
                                                                                   have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q405 (@RankCircuits.Cash.Proof.aj ℝ q4 q406 q407)
                                                                                   have q411 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q233 (⟨96, 0, 6⟩) (⟨32, 0, 0⟩) (⟨320, 0, 6⟩) rfl
                                                                                   let q412 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 6⟩ q233
                                                                                   let q413 := RankCircuits.Cash.Proof.node q295 q317
                                                                                   let q414 := RankCircuits.Cash.Proof.node q253 q413
                                                                                   have q415 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q411 (@RankCircuits.Cash.Proof.aj ℝ q4 q412 q414)
                                                                                   let q416 := RankCircuits.Cash.Proof.node q412 q414
                                                                                   let q417 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20, 6⟩ q50) (RankCircuits.Cash.Proof.node q386 q406)
                                                                                   have q418 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q415 (@RankCircuits.Cash.Proof.aj ℝ q4 q416 q417)
                                                                                   have q419 := @RankCircuits.Cash.Proof.aj ℝ q4 q316 (RankCircuits.Cash.Proof.node q416 q417)
                                                                                   have q420 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q418 q419
                                                                                   have q421 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨0, 192, 6⟩) (⟨184, 0, 6⟩) (⟨0, 8, 6⟩) rfl
                                                                                   let q422 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 6⟩ q53
                                                                                   have q423 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q422)
                                                                                   let q424 := RankCircuits.Cash.Proof.node q247 q422
                                                                                   have q425 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q423 (@RankCircuits.Cash.Proof.aj ℝ q4 q407 q424)
                                                                                   let q426 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 6⟩ q325
                                                                                   let q427 := RankCircuits.Cash.Proof.node q426 q137
                                                                                   have q428 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q137 q426) (@RankCircuits.Cash.Proof.aj ℝ q4 q427 q383)
                                                                                   let q429 := RankCircuits.Cash.Proof.node q427 q383
                                                                                   have q430 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q407 q424) q429
                                                                                   have q431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q425 q428 q430
                                                                                   have q432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q420 q431 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q434 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q205 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                   have q435 := @RankCircuits.Cash.Proof.left1 ℝ _ q195 q212 q316 RankCircuits.Cash.Proof.z q195 q434 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
                                                                                   have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q50 (⟨20, 0, 6⟩) (⟨0, 20, 6⟩) rfl
                                                                                   have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q216 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                   have q438 := @RankCircuits.Cash.Proof.right0 ℝ _ q359 q382 q225 RankCircuits.Cash.Proof.z q382 q437 (@RankCircuits.Cash.Proof.azl ℝ q4 q382)
                                                                                   let q439 := RankCircuits.Cash.Proof.node q382 q406
                                                                                   have q440 := @RankCircuits.Cash.Proof.right0 ℝ _ q386 q406 q225 q382 q439 q438 (@RankCircuits.Cash.Proof.aj ℝ q4 q382 q406)
                                                                                   have q441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q436 q440 (@RankCircuits.Cash.Proof.azl ℝ q4 q439)
                                                                                   let q442 := RankCircuits.Cash.Proof.node q416 q439
                                                                                   have q443 := @RankCircuits.Cash.Proof.right1 ℝ _ q416 q417 (RankCircuits.Cash.Proof.node q196 q225) q439 q442 q441
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ q4 q416 q439)
                                                                                   have q444 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q195 q212) (RankCircuits.Cash.Proof.node q196 q225) q316
                                                                                     (RankCircuits.Cash.Proof.node q416 q417) q195 q442 (RankCircuits.Cash.Proof.node q195 q442) q435 q443 (@RankCircuits.Cash.Proof.aj ℝ q4 q195 q442)
                                                                                   have q445 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨0, 20, 6⟩) (⟨0, 8, 6⟩) (⟨0, 4, 0⟩) rfl
                                                                                   let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q53
                                                                                   have q447 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q445 (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q446)
                                                                                   let q448 := RankCircuits.Cash.Proof.node q247 q446
                                                                                   have q449 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q447 (@RankCircuits.Cash.Proof.aj ℝ q4 q407 q448)
                                                                                   have q450 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q407 q448) q429
                                                                                   have q451 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q449 q450
                                                                                   have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q444 q451 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q454 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q233 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q396
                                                                                   have q457 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q455 (@RankCircuits.Cash.Proof.azl ℝ q4 q456)
                                                                                   have q458 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q230 q394 q83 q454 q457
                                                                                   have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q396 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q460 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q233) q456 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q233)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q396) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q455 q459 q113
                                                                                   have q461 := RankCircuits.Cash.L.negD _ _ 4 q460 (RankCircuits.Cash.L.packD _ _ q458)
                                                                                   have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) rfl
                                                                                   have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q396) rfl
                                                                                   let q464 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q396
                                                                                   have q465 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q463 (@RankCircuits.Cash.Proof.aj ℝ q4 q234 q464)
                                                                                   have q466 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q465 q461
                                                                                   have q467 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q234 q464) RankCircuits.Cash.Proof.Kind.eq q466
                                                                                   have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 6⟩) (⟨0, 320, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q233) rfl
                                                                                   have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320, 6⟩) (⟨160, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q396) rfl
                                                                                   let q470 := RankCircuits.Cash.Proof.leaf ⟨0, 320, 6⟩ q233
                                                                                   let q471 := RankCircuits.Cash.Proof.leaf ⟨160, 0, 6⟩ q396
                                                                                   have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@RankCircuits.Cash.Proof.aj ℝ q4 q470 q471)
                                                                                   let q474 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q97) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q475 := RankCircuits.Cash.Proof.node q302 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q474) q54)
                                                                                   have q476 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q97
                                                                                   have q477 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q478 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q474
                                                                                   have q479 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.azr ℝ q4 q478)
                                                                                   have q480 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q477 q479 (@RankCircuits.Cash.Proof.azl ℝ q4 q478)
                                                                                   have q481 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q298 q57 q476 q29 (@RankCircuits.Cash.Proof.aj ℝ q4 q302 q54) q480
                                                                                   have q482 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q474 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q483 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q482 q184 q113
                                                                                   have q484 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q305 q483 q113
                                                                                   have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                   have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q474) rfl
                                                                                   have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                   have q491 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q489 q490 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q492 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q301
                                                                                   let q493 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q474
                                                                                   let q494 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q53
                                                                                   have q495 := @RankCircuits.Cash.Proof.aj ℝ q4 q492 (RankCircuits.Cash.Proof.node q493 q494)
                                                                                   have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q488 q491 q495
                                                                                   have q498 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q474 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q499 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q474 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q500 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
                                                                                   have q501 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q499 (@RankCircuits.Cash.Proof.azl ℝ q4 q500)
                                                                                   have q502 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q476 q242 q32 q498 q501
                                                                                   have q503 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q504 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q474) q500 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q474)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q499 q503 q113
                                                                                   have q505 := RankCircuits.Cash.L.negD _ _ 4 q504 (RankCircuits.Cash.L.packD _ _ q502)
                                                                                   have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q474) rfl
                                                                                   have q507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q243) rfl
                                                                                   let q508 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q243
                                                                                   have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q506 q507 (@RankCircuits.Cash.Proof.aj ℝ q4 q478 q508)
                                                                                   have q510 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q509 q505
                                                                                   have q511 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q478 q508) RankCircuits.Cash.Proof.Kind.eq q510
                                                                                   have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q474) rfl
                                                                                   have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q243) rfl
                                                                                   let q514 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q474
                                                                                   have q515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q512 q513 (@RankCircuits.Cash.Proof.aj ℝ q4 q514 q246)
                                                                                   have q516 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q364 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q517 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q364 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q518 := @RankCircuits.Cash.Proof.left1 ℝ _ q48 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q364) (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ q364) RankCircuits.Cash.Proof.z q48 q517 (@RankCircuits.Cash.Proof.azr ℝ q4 q48)
                                                                                   have q519 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q369 q56 q70 q516 q518
                                                                                   have q520 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q519)
                                                                                   have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 6⟩) (⟨20, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q47) rfl
                                                                                   have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20, 0, 6⟩) (⟨0, 40, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q364) rfl
                                                                                   let q523 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 6⟩ q47
                                                                                   let q524 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 6⟩ q364
                                                                                   have q525 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q521 q522 (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q524)
                                                                                   have q526 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q511 q515) (RankCircuits.Cash.Proof.heqMul _ _ _ q520 q525)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                   let q527 := RankCircuits.Cash.Proof.node q470 q492
                                                                                   let q528 := RankCircuits.Cash.Proof.node q527 q524
                                                                                   have q529 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q527 q524) (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q528)
                                                                                   have q530 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q474 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                   have q531 := @RankCircuits.Cash.Proof.left1 ℝ _ q471 q493 q514 RankCircuits.Cash.Proof.z q471 q530 (@RankCircuits.Cash.Proof.azr ℝ q4 q471)
                                                                                   let q532 := RankCircuits.Cash.Proof.node q246 q494
                                                                                   have q533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q531 (@RankCircuits.Cash.Proof.ajs ℝ q4 q494 q246) (@RankCircuits.Cash.Proof.aj ℝ q4 q471 q532)
                                                                                   let q534 := RankCircuits.Cash.Proof.node q471 q532
                                                                                   have q535 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q523 q528) q534
                                                                                   have q536 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q529 q533 q535
                                                                                   have q538 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q325 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q539 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q325 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q540 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q539 q284
                                                                                   have q541 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q322 q258 q262 q538 q540
                                                                                   have q542 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q539 q542 q113
                                                                                   have q544 := RankCircuits.Cash.L.negD _ _ 4 q543 (RankCircuits.Cash.L.packD _ _ q541)
                                                                                   have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                   have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q283) rfl
                                                                                   have q547 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q545 q546 (@RankCircuits.Cash.Proof.aj ℝ _ q326 _)
                                                                                   have q548 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q547 q544
                                                                                   have q549 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q326 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 1⟩ q283)) RankCircuits.Cash.Proof.Kind.eq q548
                                                                                   have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 6⟩) (⟨0, 10, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q325) rfl
                                                                                   have q551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10, 6⟩) (⟨5, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q283) rfl
                                                                                   have q552 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q550 q551 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q555 := fun (q553 : RankCircuits.Cash.L.D q288 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q258 q133 q259 q285 _ _ 4 3
                                                                                     (@RankCircuits.Cash.L.topD ℝ q4 q257) (@RankCircuits.Cash.L.topD ℝ q4 q132) (RankCircuits.Cash.L.packD _ _ q282)
                                                                                     (@RankCircuits.Cash.L.negD ℝ _ q288 _ 3 q287 q553) rfl
                                                                                   have q556 := @RankCircuits.Cash.L.unpackD ℝ q4 q288 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q555)
                                                                                   have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 6⟩) (⟨5, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q135) rfl
                                                                                   have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 6⟩) (⟨0, 5, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q283) rfl
                                                                                   have q559 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q560 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q549 q552) (RankCircuits.Cash.Proof.heqMul _ _ _ q556 q559)
                                                                                     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q283 _ _
                                                                                     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   have q562 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azl ℝ q4 q132)
                                                                                   have q563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q122 q113
                                                                                   have q566 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q109 q112)
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ q4 q106)
                                                                                   have q582 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 6⟩) rfl
                                                                                   have q583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 6⟩) (⟨2, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q135) rfl
                                                                                   have q586 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q399 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q587 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q399 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q588 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q399) q370 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ q399) RankCircuits.Cash.Proof.z q370 q587 (@RankCircuits.Cash.Proof.azl ℝ q4 q370)
                                                                                   have q589 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q395 q368 q77 q586 q588
                                                                                   have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q587 q590 q113
                                                                                   have q592 := RankCircuits.Cash.L.negD _ _ 4 q591 (RankCircuits.Cash.L.packD _ _ q589)
                                                                                   have q593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q399) rfl
                                                                                   have q594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) rfl
                                                                                   let q595 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q366
                                                                                   have q596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q593 q594 (@RankCircuits.Cash.Proof.aj ℝ q4 q400 q595)
                                                                                   have q597 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q596 q592
                                                                                   have q598 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q400 q595) RankCircuits.Cash.Proof.Kind.eq q597
                                                                                   have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 6⟩) (⟨0, 80, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q399) rfl
                                                                                   have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 80, 6⟩) (⟨40, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q366) rfl
                                                                                   let q601 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 6⟩ q399
                                                                                   let q602 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 6⟩ q366
                                                                                   have q603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q599 q600 (@RankCircuits.Cash.Proof.aj ℝ q4 q601 q602)
                                                                                   let q605 := RankCircuits.Cash.Proof.node q142 q492
                                                                                   have q606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q492 q142) (@RankCircuits.Cash.Proof.aj ℝ q4 q470 q605)
                                                                                   let q607 := RankCircuits.Cash.Proof.node q470 q605
                                                                                   let q608 := RankCircuits.Cash.Proof.node q524 q601
                                                                                   have q609 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q606 (@RankCircuits.Cash.Proof.aj ℝ q4 q524 q601) (@RankCircuits.Cash.Proof.aj ℝ q4 q607 q608)
                                                                                   let q610 := RankCircuits.Cash.Proof.node q607 q608
                                                                                   have q611 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.aj ℝ q4 q523 q610)
                                                                                   let q612 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 6⟩ q325) q602
                                                                                   have q613 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q523 q610) (RankCircuits.Cash.Proof.node q534 q612)
                                                                                   have q614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q611 (@RankCircuits.Cash.Proof.aj ℝ q4 q534 q612) q613
                                                                                   have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 20, 6⟩) (⟨20, 0, 6⟩) rfl
                                                                                   have q617 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q233 (⟨320, 0, 6⟩) (⟨0, 320, 6⟩) rfl
                                                                                   have q618 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                   have q619 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q618 q113
                                                                                   have q620 := @RankCircuits.Cash.Proof.left1 ℝ _ q253 q413 q605 RankCircuits.Cash.Proof.z q253 q619 (@RankCircuits.Cash.Proof.azr ℝ q4 q253)
                                                                                   have q621 := @RankCircuits.Cash.Proof.both ℝ _ q412 q414 q470 q605 RankCircuits.Cash.Proof.z q253 q253 q617 q620 (@RankCircuits.Cash.Proof.azl ℝ q4 q253)
                                                                                   have q622 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q364 (⟨40, 0, 6⟩) (⟨0, 40, 6⟩) rfl
                                                                                   have q623 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q399 (⟨80, 0, 6⟩) (⟨0, 80, 6⟩) rfl
                                                                                   have q624 := @RankCircuits.Cash.Proof.both ℝ _ q382 q406 q524 q601 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q622 q623 q113
                                                                                   have q625 := @RankCircuits.Cash.Proof.both ℝ _ q416 q439 q607 q608 q253 RankCircuits.Cash.Proof.z q253 q621 q624 (@RankCircuits.Cash.Proof.azr ℝ q4 q253)
                                                                                   have q626 := @RankCircuits.Cash.Proof.both ℝ _ q195 q442 q523 q610 RankCircuits.Cash.Proof.z q253 q253 q616 q625 (@RankCircuits.Cash.Proof.azl ℝ q4 q253)
                                                                                   have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q396 (⟨0, 160, 6⟩) (⟨160, 0, 6⟩) rfl
                                                                                   have q628 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q243 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                   have q629 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                   have q630 := @RankCircuits.Cash.Proof.both ℝ _ q247 q446 q246 q494 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q628 q629 q113
                                                                                   have q631 := @RankCircuits.Cash.Proof.both ℝ _ q407 q448 q471 q532 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q627 q630 q113
                                                                                   have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q366 (⟨0, 40, 6⟩) (⟨40, 0, 6⟩) rfl
                                                                                   have q633 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q325 (⟨10, 0, 6⟩) (⟨0, 10, 6⟩) rfl
                                                                                   have q634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q633 (@RankCircuits.Cash.Proof.azl ℝ q4 q137)
                                                                                   have q635 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q634 q632 (@RankCircuits.Cash.Proof.azr ℝ q4 q137)
                                                                                   have q636 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q631 q635 (@RankCircuits.Cash.Proof.azl ℝ q4 q137)
                                                                                   have q637 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q636 (@RankCircuits.Cash.Proof.aj ℝ q4 q253 q137)
                                                                                   have q639 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q640 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q639 q140 q113
                                                                                   have q642 := fun (q1 : ¬w p ≤ q2) => have q120 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (w p) rfl
                                                                                     (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q121 := (RankCircuits.Cash.Proof.certify _ _ _ _ q119 q120 :);
                                                                                     have q126 := (RankCircuits.Cash.L.negD _ _ 5 q125 (RankCircuits.Cash.L.packD _ _ q121) :); have q131 := (fun (q104 : RankCircuits.Cash.L.D
                                                                                     (RankCircuits.Cash.Proof.node q9 q106) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q107
                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q106 _ q9 _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q9 _ _ q9 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ _ q9)) (@RankCircuits.Cash.Proof.aj ℝ _ q9 q106)) (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q104
                                                                                     (RankCircuits.Cash.L.packD _ _ q108) (RankCircuits.Cash.L.negD _ _ 6 q129 q126) (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q146 := (fun
                                                                                     (q102 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q133 q134 q138 _ 5 _ 7 q102
                                                                                     (RankCircuits.Cash.L.packD _ _ q103) (RankCircuits.Cash.L.refute _ _ q131) q144 (@Eq.refl Bool true) :); have q148 := (fun
                                                                                     (q101 : RankCircuits.Cash.L.D q5 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14 (@RankCircuits.Cash.Proof.left1 ℝ _ q5 _ q9 _ q5
                                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q5)) (@RankCircuits.Cash.Proof.left1 ℝ _ q7 q11 _ _ q7
                                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q7)) _ _ 4 _ q101 (RankCircuits.Cash.L.refute _ _ q146)
                                                                                     (RankCircuits.Cash.L.packD _ _ q41) (@RankCircuits.Cash.L.topD ℝ q4 q12) rfl :); have q150 := (fun (q98 : RankCircuits.Cash.L.D q99 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ 5 _ q98 q100 (RankCircuits.Cash.L.refute _ _ q148) rfl :); have q152 := (fun
                                                                                     (q96 : RankCircuits.Cash.L.D q97 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ q96 (@RankCircuits.Cash.L.topD ℝ q4 q97)
                                                                                     (RankCircuits.Cash.L.refute _ _ q150) rfl :); have q154 := (fun (q94 : RankCircuits.Cash.L.D q95 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ q94 (@RankCircuits.Cash.L.topD ℝ q4 q52) (RankCircuits.Cash.L.refute _ _ q152) rfl :);
                                                                                     have q156 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q154) q155 :); have q158 := (fun (q91 : RankCircuits.Cash.L.D q92 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ 5 _ q91 q93 q156 rfl :); have q160 := (fun (q88 : RankCircuits.Cash.L.D q89 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ 5 _ q88 q90 (RankCircuits.Cash.L.refute _ _ q158) rfl :); have q162 := (fun
                                                                                     (q86 : RankCircuits.Cash.L.D q87 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ q86 (@RankCircuits.Cash.L.topD ℝ q4 q87)
                                                                                     (RankCircuits.Cash.L.refute _ _ q160) rfl :); have q164 := (fun (q84 : RankCircuits.Cash.L.D q85 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ q84 (@RankCircuits.Cash.L.topD ℝ q4 q52) (RankCircuits.Cash.L.refute _ _ q162) rfl :);
                                                                                     have q166 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q164) q165 :); have q168 := (fun (q81 : RankCircuits.Cash.L.D q82 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q83 _ _ _ q166 q166 q81 rfl :); have q170 := (fun (q78 : RankCircuits.Cash.L.D q79 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q168) q78 rfl :);
                                                                                     have q172 := (fun (q75 : RankCircuits.Cash.L.D q76 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q170)
                                                                                     (RankCircuits.Cash.L.refute _ _ q170) q75 rfl :); have q175 := (fun (q173 : RankCircuits.Cash.L.D q52 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ q173 (@RankCircuits.Cash.L.topD ℝ q4 q52) q166 rfl :); have q177 := (fun
                                                                                     (q71 : RankCircuits.Cash.L.D q72 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q172)
                                                                                     (RankCircuits.Cash.L.refute _ _ q175) q71 rfl :); have q179 := (fun (q68 : RankCircuits.Cash.L.D q46 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q177) (RankCircuits.Cash.L.refute _ _ q177) q68 rfl :);
                                                                                     have q181 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q179) q180 :); have q183 := (fun (q67 : RankCircuits.Cash.L.D q49 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ _ _ q181 (RankCircuits.Cash.L.refute _ _ q175) q67 rfl :); have q190 := (fun
                                                                                     (q45 : RankCircuits.Cash.L.D q55 3) => RankCircuits.Cash.L.orClash _ _ _ _ q66 (RankCircuits.Cash.L.refute _ _ q183)
                                                                                     (RankCircuits.Cash.L.negD _ _ _ q188 q45) :); have q191 := (@RankCircuits.Cash.L.unpackD ℝ q4 q55 RankCircuits.Cash.Proof.Kind.eq
                                                                                     (RankCircuits.Cash.L.refute _ _ q190) :); have q229 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q191 q199) q228 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ q195 q196 q212 q225 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q195 q212) (@RankCircuits.Cash.Proof.aj ℝ _ q196 q225)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q268 := (fun (q263 : RankCircuits.Cash.L.D q264 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q266 _ _ _ (RankCircuits.Cash.L.refute _ _ q183) (RankCircuits.Cash.L.refute _ _ q183) q263 rfl :);
                                                                                     have q270 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q268) q269 :); have q272 := (fun (q260 : RankCircuits.Cash.L.D q257 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q262 _ _ _ q270 q270 q260 rfl :); have q291 := (fun (q256 : RankCircuits.Cash.L.D q132 6) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q258 q133 q259 q285 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q272) q256
                                                                                     (RankCircuits.Cash.L.packD _ _ q282) q289 (@Eq.refl Bool true) :); have q293 := (fun (q255 : RankCircuits.Cash.L.D q143 5) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q133 q134 q138 _ _ _ 6 (@RankCircuits.Cash.L.topD ℝ q4 q9) (RankCircuits.Cash.L.refute _ _ q291)
                                                                                     (RankCircuits.Cash.L.refute _ _ q131) (@RankCircuits.Cash.L.negD ℝ _ q143 _ 5 q141 q255) rfl :); have q294 := (RankCircuits.Cash.L.negD _ _ _ q141
                                                                                     (RankCircuits.Cash.L.refute _ _ q293) :); have q296 := (@RankCircuits.Cash.L.unpackD ℝ q4
                                                                                     (RankCircuits.Cash.Proof.node q295 q137) RankCircuits.Cash.Proof.Kind.gt q294 :); have q319 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q296
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q313 q318) (@RankCircuits.Cash.Proof.left0 ℝ _ q295 q137 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.right1 ℝ _ q316 q317 q295 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q295 q317) (@RankCircuits.Cash.Proof.aj ℝ _ q316 _))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q137)) :); have q320 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q250 q254) q319 (@RankCircuits.Cash.Proof.both ℝ _ q253 q247 _ q137 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.right1 ℝ _ q316 _ q253 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q253 _) (@RankCircuits.Cash.Proof.aj ℝ _ q316 _))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q247 q137) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q321 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q237 q241) q320
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q316 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q316 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q247 q137 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q247)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q137)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q353 := (fun (q340 : RankCircuits.Cash.L.D q342 3) =>
                                                                                     RankCircuits.Cash.L.orClash _ _ _ _ q347 (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.negD _ _ _ q351 q340) :);
                                                                                     have q354 := (@RankCircuits.Cash.L.unpackD ℝ q4 q342 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q353) :); have q376 := (fun
                                                                                     (q363 : RankCircuits.Cash.L.D q367 3) => RankCircuits.Cash.L.orClash _ _ _ _ q374 (RankCircuits.Cash.L.refute _ _ q177) q363 :);
                                                                                     have q377 := (@RankCircuits.Cash.L.unpackD ℝ q4 q367 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q376) :);
                                                                                     have q393 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q354 q362)
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q377 q385) q392 :); have q409 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q393
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q403 q408) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q406 q407 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q358 q386 q406 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q386 q406) (@RankCircuits.Cash.Proof.aj ℝ _ q358 _))
                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ q389 q383 q407 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q389 q407) (@RankCircuits.Cash.Proof.aj ℝ _ _ q383))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q410 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q336 q339) q409 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q358 _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q358 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q383 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q383) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q433 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q321 q410 q432 :);
                                                                                     have q453 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q229 q433 q452 :); have q486 := (fun
                                                                                     (q473 : RankCircuits.Cash.L.D q475 3) => RankCircuits.Cash.L.orClash _ _ _ _ q481 (RankCircuits.Cash.L.refute _ _ q152)
                                                                                     (RankCircuits.Cash.L.negD _ _ _ q484 q473) :); have q487 := (@RankCircuits.Cash.L.unpackD ℝ q4 q475 RankCircuits.Cash.Proof.Kind.eq
                                                                                     (RankCircuits.Cash.L.refute _ _ q486) :); have q497 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q467 q472)
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q487 q496) (@RankCircuits.Cash.Proof.both ℝ _ q470 q471 q492 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q470 q492)
                                                                                     (@RankCircuits.Cash.Proof.right0 ℝ _ q493 q494 q471 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q471 q493) (@RankCircuits.Cash.Proof.aj ℝ _ _ q494))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q537 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q497 q526 q536 :);
                                                                                     have q569 := (@RankCircuits.Cash.L.weaken ℝ _ q132 1 3 rfl (RankCircuits.Cash.L.refute _ _ q291) :); have q571 := (fun (q565 : @Eq ℝ (Nat.cast q2) 0) =>
                                                                                     have q567 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q566 q565 :);
                                                                                     have q568 := (@RankCircuits.Cash.L.packD ℝ _ q106 RankCircuits.Cash.Proof.Kind.eq q567 :); have q570 := (RankCircuits.Cash.L.intersect _ 4 3 q568
                                                                                     (RankCircuits.Cash.L.negD _ _ _ q112 q569) :); (RankCircuits.Cash.L.botD _ q570 :) :); have q577 := (fun (q564 : RankCircuits.Cash.L.D
                                                                                     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q106) 1) => have q575 := (fun (q572 : @LE.le ℝ _ 1
                                                                                     (Nat.cast q2)) => have q573 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q132 _ _ q109 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q111)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ q132 _)) q572 :); have q574 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q573)
                                                                                     (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q563 q564) :); (RankCircuits.Cash.L.botD _ q574 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap q2) q571 q575 :) :);
                                                                                     have q578 := (RankCircuits.Cash.L.negD _ _ _ q563 (RankCircuits.Cash.L.refute _ _ q577) :); have q580 := (fun (q561 : RankCircuits.Cash.L.D q142 2) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q133 q107 q562 (@RankCircuits.Cash.Proof.azr ℝ q4 q142) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q132)
                                                                                     (RankCircuits.Cash.L.packD _ _ q108) q578 q561 rfl :); have q581 := (@RankCircuits.Cash.L.unpackD ℝ q4 q142 RankCircuits.Cash.Proof.Kind.ge
                                                                                     (RankCircuits.Cash.L.refute _ _ q580) :); have q584 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q581 q582 q583 :);
                                                                                     have q585 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q560 q584
                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q142 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q135 _ _ _ (@Eq.refl Bool true))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q142 _)) :); have q604 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q585
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q598 q603) (@RankCircuits.Cash.Proof.both ℝ _ q142 _ q601 q602 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q142 q601)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q602) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q615 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q537 q604 q614 :);
                                                                                     have q638 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q453 q615 q637 :);
                                                                                     have q641 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 q638 q640 :); (RankCircuits.Cash.Proof.hfalse q641 :)
                                                                                   exact Classical.byContradiction q642)
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                   let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 100 RankCircuits.Cash.Proof.eps)
                                                                                   let q5 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                                                   let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                                   let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q10 := RankCircuits.Cash.Proof.node q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                                   have q11 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q4
                                                                                   have q12 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q8
                                                                                   have q13 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p))
                                                                                   have q14 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q14) rfl
                                                                                   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q15
                                                                                   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q14) rfl
                                                                                   have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q17
                                                                                   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q14) rfl
                                                                                   have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                                   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 6 q14) rfl
                                                                                   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                                                   have q23 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 12 12 q14
                                                                                   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                                                   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q24
                                                                                   have q26 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 24 1 q14
                                                                                   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                                                   have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q27
                                                                                   have q29 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 25 25 q14
                                                                                   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                                   have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q30
                                                                                   have q32 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 50 50 q14
                                                                                   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                                                   have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q33
                                                                                   have q35 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (w p))
                                                                                   have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q37 := @RankCircuits.Cash.Proof.aj ℝ q3 q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                                                   have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q36) q37
                                                                                   have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q38 (cast_w p)
                                                                                   have q41 := fun (q2 : RankCircuits.Cash.L.D q10 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q12
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q4 _ q8 _ q4 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q4))
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q6)) _ _ 4 _
                                                                                     (@RankCircuits.Cash.L.topD ℝ q3 q4) (@RankCircuits.Cash.L.topD ℝ q3 q8) (RankCircuits.Cash.L.packD _ _ q39) q2 rfl
                                                                                   have q42 := @RankCircuits.Cash.L.unpackD ℝ q3 q10 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q41)
                                                                                   have q43 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                                                                   have q44 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                   have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q46 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                   have q47 := RankCircuits.Cash.L.log2Upper _ _ q44 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q45 q46)
                                                                                   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                   have q49 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q49 rfl
                                                                                   have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q52 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q43 q51 (RankCircuits.Cash.L.packD _ _ q47)
                                                                                   have q53 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q52
                                                                                   have q54 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨79796234422367787993801, 0, 1041649999999⟩) rfl
                                                                                   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79796234422367787993801, 0, 1041649999999⟩)
                                                                                     (⟨79796234422367787993801, 0, 1041649999999⟩) q14 rfl
                                                                                   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨79796234422367787993801, 0, 1041649999999⟩)
                                                                                     (⟨0, 2302432602298158, 20832⟩) q49 rfl
                                                                                   have q57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q58 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q53 q54 q57
                                                                                   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 8 RankCircuits.Cash.Proof.eps)
                                                                                   have q60 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q59
                                                                                   let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 16 RankCircuits.Cash.Proof.eps)
                                                                                   have q62 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q61
                                                                                   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 8 8 q14) rfl
                                                                                   let q64 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q64 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q64 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q67 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q61) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                                                                   have q69 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.azr ℝ q3 q68)
                                                                                   have q70 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q60 q62 q63 q65 q69
                                                                                   have q71 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q70)
                                                                                   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q67) (@Eq.refl Bool true)
                                                                                   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q64) (@Eq.refl Bool true)
                                                                                   let q74 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q67
                                                                                   let q75 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q64
                                                                                   have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@RankCircuits.Cash.Proof.aj ℝ q3 q74 q75)
                                                                                   let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 50 RankCircuits.Cash.Proof.eps)
                                                                                   have q78 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q77
                                                                                   let q79 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q77) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q80 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q79 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q79 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q79
                                                                                   let q83 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q79
                                                                                   have q84 := @RankCircuits.Cash.Proof.left1 ℝ _ q6 q82 q83 RankCircuits.Cash.Proof.z q6 q81 (@RankCircuits.Cash.Proof.azr ℝ q3 q6)
                                                                                   have q85 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q78 q11 q33 q80 q84
                                                                                   have q86 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q85)
                                                                                   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q5) (@Eq.refl Bool true)
                                                                                   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q79) (@Eq.refl Bool true)
                                                                                   let q89 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                                                                   have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@RankCircuits.Cash.Proof.aj ℝ q3 q89 q83)
                                                                                   have q91 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q71 q76) (RankCircuits.Cash.Proof.heqMul _ _ _ q86 q90)
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ q74 q75 q89 q83 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q74 q89) (@RankCircuits.Cash.Proof.ajs ℝ _ q75 q83)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
                                                                                   let q94 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q93) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                                                                                   let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)
                                                                                   let q97 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q98 := RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                                                                                   let q100 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q101 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100
                                                                                   let q102 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q95 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97)) q101
                                                                                   have q103 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q96
                                                                                   have q104 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q99
                                                                                   have q105 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q93
                                                                                   let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                                                                                   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
                                                                                   have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.azr ℝ q3 q95)
                                                                                   have q111 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q110 q108 (@RankCircuits.Cash.Proof.azr ℝ q3 q95)
                                                                                   have q112 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q103 q104 q105 q17 (@RankCircuits.Cash.Proof.aj ℝ q3 q106 q107) q111
                                                                                   let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
                                                                                   have q116 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q19)
                                                                                   let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 12 RankCircuits.Cash.Proof.eps)
                                                                                   have q119 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q21)
                                                                                   let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 24 RankCircuits.Cash.Proof.eps)
                                                                                   let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 25 RankCircuits.Cash.Proof.eps)
                                                                                   have q125 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q30)
                                                                                   have q128 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q3 (spec p))
                                                                                   have q129 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨47, 0, 0⟩) rfl
                                                                                   let q131 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (spec p)) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q132 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                                                                   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨47, 0, 0⟩) (⟨47, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                                                                   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 46⟩) (⟨47, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q131) rfl
                                                                                   have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q137 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                                                                   have q138 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 47 (w p)
                                                                                   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨47, 0, 0⟩) (⟨1, 0, 0⟩) (⟨47, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q7) rfl
                                                                                   have q140 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 47) q35 q139
                                                                                   have q141 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (spec p))
                                                                                   have q142 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q141 (@RankCircuits.Cash.Proof.normOne ℝ q3)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                   have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q145 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                                   have q146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q144 q145
                                                                                   have q147 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (spec p)) RankCircuits.Cash.Proof.eps) _ _ q142 q146
                                                                                   let q148 := RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ q7
                                                                                   have q149 := @RankCircuits.Cash.Proof.ajs ℝ q3 q148 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                   let q150 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q148
                                                                                   let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131
                                                                                   have q152 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q149 (@RankCircuits.Cash.Proof.aj ℝ q3 q150 q151)
                                                                                   have q153 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q138 q140) q147 q152
                                                                                   have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q157 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨47, 0, 0⟩) (⟨0, 47, 0⟩) rfl
                                                                                   have q159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q157 q158 q145
                                                                                   have q160 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q156 q145
                                                                                   have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 47, 0⟩) (⟨47, 0, 0⟩) rfl
                                                                                   have q163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q162 q145
                                                                                   have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q163 q144 q145
                                                                                   let q165 := RankCircuits.Cash.Proof.node q148 q151
                                                                                   have q166 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q165
                                                                                   have q167 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q148 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q148 q157 (@RankCircuits.Cash.Proof.azl ℝ q3 q148)
                                                                                   have q168 := @RankCircuits.Cash.Proof.left0 ℝ _ q150 q151 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q148 q165 q167
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ q3 q148 q151)
                                                                                   let q169 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q165) 1 RankCircuits.Cash.Proof.eps)
                                                                                   have q173 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q148
                                                                                   let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q131
                                                                                   have q175 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q174
                                                                                   have q176 := @RankCircuits.Cash.Proof.left1 ℝ _ q148 q151 q174 RankCircuits.Cash.Proof.z q148 q156 (@RankCircuits.Cash.Proof.azr ℝ q3 q148)
                                                                                   let q177 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q174) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q179 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q148) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q179
                                                                                   have q181 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q178 (@RankCircuits.Cash.Proof.azr ℝ q3 q180)
                                                                                   let q183 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q177
                                                                                   let q184 := RankCircuits.Cash.Proof.node q180 q183
                                                                                   have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q188 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.azr ℝ q3 q4)
                                                                                   have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q190 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q189 (@RankCircuits.Cash.Proof.azr ℝ q3 q6)
                                                                                   have q199 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q24)
                                                                                   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q100) rfl
                                                                                   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q94) (@Eq.refl Bool true)
                                                                                   have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q97) rfl
                                                                                   let q213 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q94
                                                                                   let q214 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q97
                                                                                   have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q212 (@RankCircuits.Cash.Proof.aj ℝ q3 q213 q214)
                                                                                   let q216 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q100
                                                                                   have q217 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q213 q214) q216
                                                                                   have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q210 q217
                                                                                   let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 70 RankCircuits.Cash.Proof.eps)
                                                                                   have q220 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q219
                                                                                   let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 140 RankCircuits.Cash.Proof.eps)
                                                                                   have q222 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q221
                                                                                   have q223 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 70 70 q14
                                                                                   have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
                                                                                   let q225 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q219) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q226 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q225 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q225 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q228 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q221) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228
                                                                                   have q230 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q227 (@RankCircuits.Cash.Proof.azr ℝ q3 q229)
                                                                                   have q231 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q220 q222 q224 q226 q230
                                                                                   have q232 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q231)
                                                                                   let q234 := RankCircuits.Cash.Proof.node q74 q89
                                                                                   let q235 := RankCircuits.Cash.Proof.node q213 q229
                                                                                   let q236 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q225
                                                                                   let q237 := RankCircuits.Cash.Proof.node q236 q75
                                                                                   have q238 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q75 q236) (@RankCircuits.Cash.Proof.aj ℝ q3 q237 q214)
                                                                                   let q239 := RankCircuits.Cash.Proof.node q237 q214
                                                                                   have q240 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q238 (@RankCircuits.Cash.Proof.aj ℝ q3 q83 q239)
                                                                                   let q241 := RankCircuits.Cash.Proof.node q234 q235
                                                                                   let q242 := RankCircuits.Cash.Proof.node q83 q239
                                                                                   have q243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q234 q235) q240 (@RankCircuits.Cash.Proof.aj ℝ q3 q241 q242)
                                                                                   have q244 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q241 q242) q216
                                                                                   have q245 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q243 q244
                                                                                   let q249 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249
                                                                                   let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q250) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                                                                                   let q253 := RankCircuits.Cash.Proof.node q252 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q254 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q250
                                                                                   have q255 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl
                                                                                   have q256 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                                                                   have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q14 rfl
                                                                                   have q258 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                   have q259 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                                                                                   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q14 rfl
                                                                                   have q261 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q14 rfl
                                                                                   have q263 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q264 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q44 q44 q256 q256 q262 q263
                                                                                   have q265 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q264 q264 q259 q259 q260 q261
                                                                                   have q266 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q265 q44 q255 q256 q257 q258
                                                                                   have q267 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl
                                                                                   have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q14 rfl
                                                                                   have q269 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                   have q270 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q266 q266 q267 q267 q268 q269
                                                                                   have q271 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl
                                                                                   have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q14 rfl
                                                                                   have q273 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                                   have q274 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q270 q270 q271 q271 q272 q273
                                                                                   have q275 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl
                                                                                   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q14 rfl
                                                                                   have q277 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                                   have q278 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q274 q274 q275 q275 q276 q277
                                                                                   have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                                                   have q280 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q250
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q250 q279
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ q3 q250)
                                                                                   have q281 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1099511627776, 0, 0⟩) rfl
                                                                                   have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q14 rfl
                                                                                   have q283 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q281 q282 (RankCircuits.Cash.L.packD _ _ q137)
                                                                                   have q284 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1099511627775⟩) rfl
                                                                                   have q285 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)
                                                                                   have q286 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2)
                                                                                   have q287 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q286 q262
                                                                                   have q288 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q287 q260
                                                                                   have q289 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q288 (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q257
                                                                                   have q290 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q289 q268
                                                                                   have q291 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q290 q272
                                                                                   have q292 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q291 q276
                                                                                   have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                                                   have q294 := @RankCircuits.Cash.Proof.ajs ℝ q3 q250 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                   have q295 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q285 (RankCircuits.Cash.Proof.normNeg _ _ _ q292 q293) q294
                                                                                   have q296 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q295 (lower p)
                                                                                   have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q279 q297 q145
                                                                                   have q299 := RankCircuits.Cash.L.negD _ _ 5 q298 (RankCircuits.Cash.L.packD _ _ q296)
                                                                                   have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                   have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) rfl
                                                                                   have q302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q303 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q284 q302 q299
                                                                                   have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                                                   have q305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q304 q145
                                                                                   have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q14 rfl
                                                                                   have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) rfl
                                                                                   have q308 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q250
                                                                                   have q309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q307 q308
                                                                                   have q310 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q281 q309 (RankCircuits.Cash.L.negD _ _ _ q305 q303)
                                                                                   have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                                   have q312 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.azr ℝ q3 q252)
                                                                                   have q314 := fun (q248 : RankCircuits.Cash.L.D q253 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q254 q278 q280 q312 _ _ _ _
                                                                                     (@RankCircuits.Cash.L.topD ℝ q3 q250) q283 q310 q248 (@Eq.refl Bool true)
                                                                                   have q315 := @RankCircuits.Cash.L.unpackD ℝ q3 q253 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q314)
                                                                                   have q316 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨40, 0, 0⟩) rfl
                                                                                   have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) (@Eq.refl Bool true)
                                                                                   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) (⟨0, 1600, 0⟩) q49 rfl
                                                                                   let q319 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q251
                                                                                   have q320 := @RankCircuits.Cash.Proof.aj ℝ q3 q319 (RankCircuits.Cash.Proof.leaf ⟨0, 1600, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q321 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q317 q318 q320
                                                                                   have q322 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q315 q316 q321
                                                                                   let q324 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q123) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q325 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q324
                                                                                   let q326 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q121) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q327 := RankCircuits.Cash.Proof.node q325 (RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q326))
                                                                                   have q328 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q121
                                                                                   have q329 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q123
                                                                                   let q330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q326
                                                                                   have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q326 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q332 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q108 q331 q145
                                                                                   have q333 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.azr ℝ q3 q325)
                                                                                   have q334 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q328 q104 q329 q27 (@RankCircuits.Cash.Proof.ajs ℝ q3 q330 q107) q333
                                                                                   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) (@Eq.refl Bool true)
                                                                                   have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q100) rfl
                                                                                   have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q326) rfl
                                                                                   have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q339 q340 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q342 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q324
                                                                                   let q343 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q326
                                                                                   let q344 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q100) q343
                                                                                   have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q341 (@RankCircuits.Cash.Proof.aj ℝ q3 q342 q344)
                                                                                   have q347 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 231437⟩) rfl
                                                                                   have q348 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                   have q349 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                   have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨41666, 0, 0⟩) (⟨1, 0, 0⟩) (⟨41666, 0, 0⟩) q349 rfl
                                                                                   have q351 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                   have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨231438, 0, 0⟩) (⟨1, 0, 0⟩) (⟨231438, 0, 0⟩) q351 rfl
                                                                                   have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 41666, 0⟩) (⟨41666, 0, 0⟩) rfl
                                                                                   have q354 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨231438, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q355 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q353 q354
                                                                                   have q356 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q348 q44 q129 q256 q350 q352 q355 (@Eq.refl Bool true)
                                                                                   have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨231438, 0, 0⟩) (⟨1, 0, 231437⟩) (⟨1, 0, 0⟩) q49 rfl
                                                                                   have q358 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                   have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 41666, 0⟩) (⟨1, 0, 231437⟩) (⟨0, 20833, 115718⟩) q358 rfl
                                                                                   have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q357 q359 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q361 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q347 q360 (RankCircuits.Cash.L.packD _ _ q356)
                                                                                   have q362 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 20833, 115718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q361
                                                                                   have q363 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨115719, 0, 20832⟩) rfl
                                                                                   have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨115719, 0, 20832⟩) (⟨115719, 0, 20832⟩) q49 rfl
                                                                                   have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 20833, 115718⟩) (⟨115719, 0, 20832⟩) (⟨0, 1, 0⟩) q358 rfl
                                                                                   have q366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q364 q365 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q367 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q362 q363 q366
                                                                                   have q368 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                                                                   have q369 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q115
                                                                                   have q370 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q94 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q94 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q372 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q115) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q373 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q372
                                                                                   have q374 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q371 (@RankCircuits.Cash.Proof.azl ℝ q3 q373)
                                                                                   have q375 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q105 q369 q19 q370 q374
                                                                                   have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q372 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q371 q376 q145
                                                                                   have q378 := RankCircuits.Cash.L.negD _ _ 4 q377 (RankCircuits.Cash.L.packD _ _ q375)
                                                                                   have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q94) rfl
                                                                                   have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q372) rfl
                                                                                   let q381 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q372
                                                                                   have q382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q380 (@RankCircuits.Cash.Proof.aj ℝ q3 q95 q381)
                                                                                   have q383 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q368 q382 q378
                                                                                   have q384 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q95 q381) RankCircuits.Cash.Proof.Kind.eq q383
                                                                                   have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q94) rfl
                                                                                   have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q372) rfl
                                                                                   let q387 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q94
                                                                                   let q388 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q372
                                                                                   have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q385 q386 (@RankCircuits.Cash.Proof.aj ℝ q3 q387 q388)
                                                                                   have q390 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q367 (RankCircuits.Cash.Proof.heqMul _ _ _ q384 q389)
                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q387 q388 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q388)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q387 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   have q391 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1600, 0⟩) (⟨115719, 0, 20832⟩) (⟨0, 33217081, 20832⟩) rfl
                                                                                   have q392 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 33217081, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q388
                                                                                   have q393 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q391 q392
                                                                                   let q394 := RankCircuits.Cash.Proof.node q319 q342
                                                                                   let q395 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 33217081, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q388
                                                                                   have q396 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q393 (@RankCircuits.Cash.Proof.aj ℝ q3 q394 q395)
                                                                                   let q397 := RankCircuits.Cash.Proof.node q394 q395
                                                                                   have q398 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.aj ℝ q3 q387 q397)
                                                                                   have q399 := @RankCircuits.Cash.Proof.aj ℝ q3 q344 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q400 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q387 q397) (RankCircuits.Cash.Proof.node q344 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                   have q401 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q398 q399 q400
                                                                                   have q403 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q324 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                                                   have q406 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q404 (@RankCircuits.Cash.Proof.azl ℝ q3 q405)
                                                                                   have q407 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q329 q78 q30 q403 q406
                                                                                   have q408 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q409 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q324) q405 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q324)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q404 q408 q145
                                                                                   have q410 := RankCircuits.Cash.L.negD _ _ 4 q409 (RankCircuits.Cash.L.packD _ _ q407)
                                                                                   have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) rfl
                                                                                   have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q79) rfl
                                                                                   let q413 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q79
                                                                                   have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q411 q412 (@RankCircuits.Cash.Proof.aj ℝ q3 q325 q413)
                                                                                   have q415 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q368 q414 q410
                                                                                   have q416 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q325 q413) RankCircuits.Cash.Proof.Kind.eq q415
                                                                                   have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) rfl
                                                                                   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q79) rfl
                                                                                   let q419 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q324
                                                                                   have q420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q417 q418 (@RankCircuits.Cash.Proof.aj ℝ q3 q419 q82)
                                                                                   let q422 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 17 RankCircuits.Cash.Proof.eps)
                                                                                   let q423 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q422) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q424 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q423
                                                                                   let q425 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q68 q424) q107
                                                                                   have q426 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q422
                                                                                   have q427 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 16 1 q14
                                                                                   have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q427 rfl
                                                                                   have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q430 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q423
                                                                                   have q431 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.azl ℝ q3 q430)
                                                                                   have q432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q431 q108 (@RankCircuits.Cash.Proof.azr ℝ q3 q430)
                                                                                   have q433 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q62 q104 q426 q428 (@RankCircuits.Cash.Proof.aj ℝ q3 q68 q107) q432
                                                                                   have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 4 4 q14) rfl
                                                                                   let q439 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 4 RankCircuits.Cash.Proof.eps)
                                                                                   have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 2 q14) rfl
                                                                                   have q444 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q15)
                                                                                   have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q458 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q423 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q460 := @RankCircuits.Cash.Proof.both ℝ _ q68 q424 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q67) q430 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q458 q459 q145
                                                                                   have q461 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q460 q457 q145
                                                                                   have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q100) rfl
                                                                                   have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q67) rfl
                                                                                   have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q423) rfl
                                                                                   let q468 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q67
                                                                                   let q469 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q423
                                                                                   have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@RankCircuits.Cash.Proof.aj ℝ q3 q468 q469)
                                                                                   let q471 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q100
                                                                                   have q472 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q468 q469) q471
                                                                                   have q473 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q470 q465 q472
                                                                                   let q474 := RankCircuits.Cash.Proof.node q82 q469
                                                                                   have q475 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q82 q469) (@RankCircuits.Cash.Proof.aj ℝ q3 q419 q474)
                                                                                   let q476 := RankCircuits.Cash.Proof.node q419 q474
                                                                                   have q477 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q475 (@RankCircuits.Cash.Proof.aj ℝ q3 q468 q476)
                                                                                   have q478 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q468 q476) q471
                                                                                   have q479 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q477 q478
                                                                                   let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 35 RankCircuits.Cash.Proof.eps)
                                                                                   have q482 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q481
                                                                                   have q483 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 35 35 q14
                                                                                   have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q483 rfl
                                                                                   let q485 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q481) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q486 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q485 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q487 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q485 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q488 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225)
                                                                                   have q489 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q487 q488
                                                                                   have q490 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q482 q220 q484 q486 q489
                                                                                   have q491 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q490)
                                                                                   have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q225) (@Eq.refl Bool true)
                                                                                   have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q485) (@Eq.refl Bool true)
                                                                                   let q494 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q225
                                                                                   let q495 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q485
                                                                                   have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q493 (@RankCircuits.Cash.Proof.aj ℝ q3 q494 q495)
                                                                                   have q497 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q439
                                                                                   let q498 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q439) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q499 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q498 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q498 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q501 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
                                                                                   have q502 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q500 q501
                                                                                   have q503 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q497 q60 q437 q499 q502
                                                                                   have q504 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q503)
                                                                                   have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q64) rfl
                                                                                   have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q498) (@Eq.refl Bool true)
                                                                                   let q507 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q64
                                                                                   let q508 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q498
                                                                                   have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q505 q506 (@RankCircuits.Cash.Proof.aj ℝ q3 q507 q508)
                                                                                   have q510 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q491 q496) (RankCircuits.Cash.Proof.heqMul _ _ _ q504 q509)
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ q494 q495 q507 q508 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q494 q507) (@RankCircuits.Cash.Proof.aj ℝ _ q495 q508)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   have q511 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q100 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q512 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q100 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q513 := @RankCircuits.Cash.Proof.left1 ℝ _ q106 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q100) (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ q100) RankCircuits.Cash.Proof.z q106 q512 (@RankCircuits.Cash.Proof.azr ℝ q3 q106)
                                                                                   have q514 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q104 q103 q15 q511 q513
                                                                                   have q515 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q514)
                                                                                   have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q97) rfl
                                                                                   have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q100) rfl
                                                                                   have q518 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q516 q517 (@RankCircuits.Cash.Proof.aj ℝ _ q214 _)
                                                                                   have q519 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q510 (RankCircuits.Cash.Proof.heqMul _ _ _ q515 q518)
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q214 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q214) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   let q520 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q494 q507) q214
                                                                                   let q521 := RankCircuits.Cash.Proof.node q474 q520
                                                                                   have q522 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q474 q520) (@RankCircuits.Cash.Proof.aj ℝ q3 q419 q521)
                                                                                   let q523 := RankCircuits.Cash.Proof.node q419 q521
                                                                                   have q524 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q522 (@RankCircuits.Cash.Proof.aj ℝ q3 q468 q523)
                                                                                   have q525 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q100 (⟨0, 8, 0⟩) (⟨0, 64, 0⟩) (⟨0, 72, 0⟩) rfl
                                                                                   let q526 := RankCircuits.Cash.Proof.leaf ⟨0, 72, 0⟩ q100
                                                                                   let q527 := RankCircuits.Cash.Proof.node q495 q508
                                                                                   have q528 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q525 (@RankCircuits.Cash.Proof.aj ℝ q3 q526 q527)
                                                                                   have q529 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q468 q523) (RankCircuits.Cash.Proof.node q526 q527)
                                                                                   have q530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q524 q528 q529
                                                                                   have q532 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                   have q533 := @RankCircuits.Cash.Proof.left1 ℝ _ q319 q342 q419 RankCircuits.Cash.Proof.z q319 q532 (@RankCircuits.Cash.Proof.azr ℝ q3 q319)
                                                                                   let q534 := RankCircuits.Cash.Proof.node q319 q395
                                                                                   have q535 := @RankCircuits.Cash.Proof.left0 ℝ _ q394 q395 q419 q319 q534 q533 (@RankCircuits.Cash.Proof.aj ℝ q3 q319 q395)
                                                                                   have q536 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q535 (@RankCircuits.Cash.Proof.aj ℝ q3 q534 q521)
                                                                                   let q537 := RankCircuits.Cash.Proof.node q468 q387
                                                                                   let q538 := RankCircuits.Cash.Proof.node q534 q521
                                                                                   have q539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q387 q468) q536 (@RankCircuits.Cash.Proof.aj ℝ q3 q537 q538)
                                                                                   have q540 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q100 (⟨4, 0, 0⟩) (⟨0, 72, 0⟩) (⟨0, 68, 0⟩) rfl
                                                                                   let q541 := RankCircuits.Cash.Proof.leaf ⟨0, 68, 0⟩ q100
                                                                                   have q542 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.aj ℝ q3 q541 q343)
                                                                                   have q543 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q508
                                                                                   let q544 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q508
                                                                                   have q545 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q543 (@RankCircuits.Cash.Proof.aj ℝ q3 q495 q544)
                                                                                   let q546 := RankCircuits.Cash.Proof.node q541 q343
                                                                                   let q547 := RankCircuits.Cash.Proof.node q495 q544
                                                                                   have q548 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q542 q545 (@RankCircuits.Cash.Proof.aj ℝ q3 q546 q547)
                                                                                   have q549 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q537 q538) (RankCircuits.Cash.Proof.node q546 q547)
                                                                                   have q550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q539 q548 q549
                                                                                   have q552 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q67 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                                   have q553 := @RankCircuits.Cash.Proof.left0 ℝ _ q74 q89 q468 RankCircuits.Cash.Proof.z q89 q552 (@RankCircuits.Cash.Proof.azl ℝ q3 q89)
                                                                                   have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q94 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                   have q555 := @RankCircuits.Cash.Proof.left0 ℝ _ q213 q229 q387 RankCircuits.Cash.Proof.z q229 q554 (@RankCircuits.Cash.Proof.azl ℝ q3 q229)
                                                                                   let q556 := RankCircuits.Cash.Proof.node q89 q229
                                                                                   have q557 := @RankCircuits.Cash.Proof.both ℝ _ q234 q235 q468 q387 q89 q229 q556 q553 q555 (@RankCircuits.Cash.Proof.aj ℝ q3 q89 q229)
                                                                                   have q558 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨79796234422367787993801, 0, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q556
                                                                                   have q559 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q557 q558
                                                                                   have q560 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q79 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                   have q561 := @RankCircuits.Cash.Proof.right0 ℝ _ q82 q469 q83 RankCircuits.Cash.Proof.z q469 q560 (@RankCircuits.Cash.Proof.azl ℝ q3 q469)
                                                                                   have q562 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q64 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                                   have q563 := @RankCircuits.Cash.Proof.both ℝ _ q236 q75 q494 q507 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q227 q562 q145
                                                                                   have q564 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q97 (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨64, 0, 0⟩) rfl
                                                                                   let q565 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q97
                                                                                   have q566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q563 q564 (@RankCircuits.Cash.Proof.azl ℝ q3 q565)
                                                                                   have q567 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q561 q566 (@RankCircuits.Cash.Proof.aj ℝ q3 q469 q565)
                                                                                   have q568 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2302432602298158, 20832⟩) (⟨0, 33217081, 20832⟩)
                                                                                     (⟨0, 2302432635515239, 20832⟩) rfl
                                                                                   have q569 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2302432635515239, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q388
                                                                                   have q570 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q568 q569
                                                                                   let q571 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2302432635515239, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q388
                                                                                   have q572 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q570 (@RankCircuits.Cash.Proof.aj ℝ q3 q319 q571)
                                                                                   let q573 := RankCircuits.Cash.Proof.node q319 q571
                                                                                   let q574 := RankCircuits.Cash.Proof.node q469 q565
                                                                                   have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q572 q567 (@RankCircuits.Cash.Proof.aj ℝ q3 q573 q574)
                                                                                   have q576 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q559 q575 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q577 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q100 (⟨32, 0, 0⟩) (⟨0, 68, 0⟩) (⟨0, 36, 0⟩) rfl
                                                                                   let q578 := RankCircuits.Cash.Proof.leaf ⟨0, 36, 0⟩ q100
                                                                                   have q579 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q577 (@RankCircuits.Cash.Proof.aj ℝ q3 q578 q343)
                                                                                   let q580 := RankCircuits.Cash.Proof.node q578 q343
                                                                                   have q581 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q579 (@RankCircuits.Cash.Proof.aj ℝ q3 q580 q547)
                                                                                   have q582 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨79796234422367787993801, 0, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q556) (RankCircuits.Cash.Proof.node q573 q574))
                                                                                     (RankCircuits.Cash.Proof.node q580 q547)
                                                                                   have q583 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q576 q581 q582
                                                                                   let q586 := RankCircuits.Cash.Proof.node q252 q101
                                                                                   have q587 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q588 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q587 (@RankCircuits.Cash.Proof.azl ℝ q3 q250)
                                                                                   have q589 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q3 q252)
                                                                                   have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q591 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q590
                                                                                   have q592 := @RankCircuits.Cash.Proof.ajs ℝ q3 q250 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q98)
                                                                                   have q593 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q285 q591 q592
                                                                                   have q594 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q593 (cast_N p)
                                                                                   have q595 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q587 q297 q145
                                                                                   have q596 := RankCircuits.Cash.L.negD _ _ 4 q595 (RankCircuits.Cash.L.packD _ _ q594)
                                                                                   have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q590 q597 q145
                                                                                   have q600 := fun (q585 : RankCircuits.Cash.L.D q586 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q254 q104 q588 q589 _ _ 4 _
                                                                                     (@RankCircuits.Cash.L.topD ℝ q3 q250) (@RankCircuits.Cash.L.topD ℝ q3 q99) (RankCircuits.Cash.L.negD _ _ 4 q598 q596) q585 (@Eq.refl Bool true)
                                                                                   have q601 := @RankCircuits.Cash.L.unpackD ℝ q3 q586 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q600)
                                                                                   have q602 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
                                                                                   have q603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q100) rfl
                                                                                   let q604 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q251
                                                                                   let q605 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q100
                                                                                   have q606 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q602 q603 (@RankCircuits.Cash.Proof.aj ℝ q3 q604 q605)
                                                                                   have q607 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q118
                                                                                   have q608 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q372 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q609 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q372 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q610 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q611 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q610
                                                                                   have q612 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q609 (@RankCircuits.Cash.Proof.azl ℝ q3 q611)
                                                                                   have q613 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q369 q607 q21 q608 q612
                                                                                   have q614 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q610 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q615 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q609 q614 q145
                                                                                   have q616 := RankCircuits.Cash.L.negD _ _ 4 q615 (RankCircuits.Cash.L.packD _ _ q613)
                                                                                   have q617 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q372) rfl
                                                                                   have q618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q610) rfl
                                                                                   have q619 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q617 q618 (@RankCircuits.Cash.Proof.aj ℝ _ q373 _)
                                                                                   have q620 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q368 q619 q616
                                                                                   have q621 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q373 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 1⟩ q610)) RankCircuits.Cash.Proof.Kind.eq q620
                                                                                   have q622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q372) rfl
                                                                                   have q623 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q610) rfl
                                                                                   have q624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q622 q623 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q625 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q601 q606) (RankCircuits.Cash.Proof.heqMul _ _ _ q621 q624)
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ q604 q605 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q604 _) (@RankCircuits.Cash.Proof.aj ℝ _ q605 _)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   have q626 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q610 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q610 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q628 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q610) q330 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ q610) RankCircuits.Cash.Proof.z q330 q627 (@RankCircuits.Cash.Proof.azl ℝ q3 q330)
                                                                                   have q629 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q607 q328 q24 q626 q628
                                                                                   have q630 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q326 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q627 q630 q145
                                                                                   have q632 := RankCircuits.Cash.L.negD _ _ 4 q631 (RankCircuits.Cash.L.packD _ _ q629)
                                                                                   have q633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q610) rfl
                                                                                   have q634 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q326) rfl
                                                                                   have q635 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q633 q634 (@RankCircuits.Cash.Proof.aj ℝ _ q611 _)
                                                                                   have q636 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q368 q635 q632
                                                                                   have q637 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q611 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 1⟩ q326)) RankCircuits.Cash.Proof.Kind.eq q636
                                                                                   have q638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q610) rfl
                                                                                   have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q326) rfl
                                                                                   have q640 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q638 q639 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q642 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                                   let q643 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q179
                                                                                   let q644 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q642 q643) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q645 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q642
                                                                                   have q646 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q647 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q180 q642 _ q180 q189
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ _ q180)) q646 (@RankCircuits.Cash.Proof.azr ℝ q3 q180)
                                                                                   have q648 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q348 q12 q173 q139 q645 q647
                                                                                   have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q653 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q179 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q652 q653 q145
                                                                                   have q655 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q651 q145
                                                                                   let q659 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q326
                                                                                   let q660 := RankCircuits.Cash.Proof.node q659 q642
                                                                                   have q661 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q659 q642) (@RankCircuits.Cash.Proof.aj ℝ q3 q660 q643)
                                                                                   let q662 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q610
                                                                                   let q663 := RankCircuits.Cash.Proof.node q660 q643
                                                                                   have q664 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q661 (@RankCircuits.Cash.Proof.aj ℝ q3 q662 q663)
                                                                                   have q665 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q662 q663) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q666 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q664 q665
                                                                                   have q669 := RankCircuits.Cash.L.posScaleD _ _ _ _ q129 q133 (@RankCircuits.Cash.L.topD ℝ q3 q8)
                                                                                   have q671 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.azr ℝ q3 q221)
                                                                                   have q675 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 34 1 q14
                                                                                   have q676 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q675 rfl
                                                                                   let q678 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 34 RankCircuits.Cash.Proof.eps)
                                                                                   have q679 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 17 17 q14
                                                                                   have q680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q679 rfl
                                                                                   have q683 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q680)
                                                                                   have q689 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q484)
                                                                                   have q693 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q440
                                                                                   have q694 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q693 q437
                                                                                   have q695 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q694 q63
                                                                                   have q696 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q695 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q428
                                                                                   have q697 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q696 q680
                                                                                   have q698 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q697 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q676
                                                                                   have q699 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q698 q484
                                                                                   have q700 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q699 q224
                                                                                   have q701 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q700 (RankCircuits.Cash.Proof.normNeg _ _ _ q141 q144) (@RankCircuits.Cash.Proof.aj ℝ q3 q221 q151)
                                                                                   have q702 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q701 (cast_spec p)
                                                                                   have q708 := @RankCircuits.Cash.Proof.left1 ℝ _ q660 q643 q180 RankCircuits.Cash.Proof.z q660 q653 (@RankCircuits.Cash.Proof.azr ℝ q3 q660)
                                                                                   let q709 := RankCircuits.Cash.Proof.node q662 q660
                                                                                   have q710 := @RankCircuits.Cash.Proof.left1 ℝ _ q662 q663 q180 q660 q709 q708 (@RankCircuits.Cash.Proof.aj ℝ q3 q662 q660)
                                                                                   have q711 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q183
                                                                                   let q712 := RankCircuits.Cash.Proof.node q183 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q713 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q710 q711 (@RankCircuits.Cash.Proof.aj ℝ q3 q709 q712)
                                                                                   have q715 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q610 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                   have q716 := @RankCircuits.Cash.Proof.left1 ℝ _ q605 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q610) q662 RankCircuits.Cash.Proof.z q605 q715
                                                                                     (@RankCircuits.Cash.Proof.azr ℝ q3 q605)
                                                                                   have q717 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q716 (@RankCircuits.Cash.Proof.aj ℝ q3 q605 q660)
                                                                                   let q718 := RankCircuits.Cash.Proof.node q605 q660
                                                                                   have q719 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q717 (@RankCircuits.Cash.Proof.aj ℝ q3 q718 q712)
                                                                                   let q720 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q372
                                                                                   have q721 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q604 q720) (RankCircuits.Cash.Proof.node q718 q712)
                                                                                   have q722 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q719 q721
                                                                                   have q724 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q678
                                                                                   have q725 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q423 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q726 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q423 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q727 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q678) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q728 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q727
                                                                                   have q729 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q726 (@RankCircuits.Cash.Proof.azl ℝ q3 q728)
                                                                                   have q730 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q426 q724 q680 q725 q729
                                                                                   have q731 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q727 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q732 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q726 q731 q145
                                                                                   have q733 := RankCircuits.Cash.L.negD _ _ 4 q732 (RankCircuits.Cash.L.packD _ _ q730)
                                                                                   have q734 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q423) rfl
                                                                                   have q735 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q727) rfl
                                                                                   have q736 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q734 q735 (@RankCircuits.Cash.Proof.aj ℝ _ q430 _)
                                                                                   have q737 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q368 q736 q733
                                                                                   have q738 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q430 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 1⟩ q727)) RankCircuits.Cash.Proof.Kind.eq q737
                                                                                   have q739 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q423) rfl
                                                                                   have q740 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q727) rfl
                                                                                   have q741 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q739 q740 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q743 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q485
                                                                                   let q744 := RankCircuits.Cash.Proof.node q107 (RankCircuits.Cash.Proof.node q728 q743)
                                                                                   have q745 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q727 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q746 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q485
                                                                                   have q747 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q745 (@RankCircuits.Cash.Proof.azl ℝ q3 q746)
                                                                                   have q748 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q108 q747 (@RankCircuits.Cash.Proof.azl ℝ q3 q746)
                                                                                   have q749 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q724 q104 q482 q676 (@RankCircuits.Cash.Proof.ajs ℝ q3 q728 q107) q748
                                                                                   have q750 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q485 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q751 := @RankCircuits.Cash.Proof.both ℝ _ q728 q743 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q727) q746 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q731 q750 q145
                                                                                   have q752 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q457 q751 q145
                                                                                   have q756 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q100) rfl
                                                                                   have q757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q727) rfl
                                                                                   have q758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q485) rfl
                                                                                   let q759 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q727
                                                                                   let q760 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q485
                                                                                   have q761 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q757 q758 (@RankCircuits.Cash.Proof.aj ℝ q3 q759 q760)
                                                                                   let q762 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q100
                                                                                   have q763 := @RankCircuits.Cash.Proof.aj ℝ q3 q762 (RankCircuits.Cash.Proof.node q759 q760)
                                                                                   have q764 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q756 q761 q763
                                                                                   have q765 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q727 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                   have q766 := @RankCircuits.Cash.Proof.right0 ℝ _ q759 q760 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q727) RankCircuits.Cash.Proof.z q760 q765
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ q3 q760)
                                                                                   have q767 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q766 (@RankCircuits.Cash.Proof.aj ℝ q3 q762 q760)
                                                                                   let q768 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q423
                                                                                   have q769 := @RankCircuits.Cash.Proof.aj ℝ q3 q768 (RankCircuits.Cash.Proof.node q762 q760)
                                                                                   have q770 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q767 q769
                                                                                   let q773 := RankCircuits.Cash.Proof.node q229 q183
                                                                                   have q775 := fun (q772 : RankCircuits.Cash.L.D q773 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q222 q175 q671
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q229 q183 _ _ q229 q178 (@RankCircuits.Cash.Proof.azr ℝ q3 q229)) _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q3 q221)
                                                                                     (@RankCircuits.Cash.L.topD ℝ q3 q174) (RankCircuits.Cash.L.packD _ _ q702) q772 rfl
                                                                                   have q776 := @RankCircuits.Cash.L.unpackD ℝ q3 q773 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q775)
                                                                                   have q777 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) (@Eq.refl Bool true)
                                                                                   have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q177) (@Eq.refl Bool true)
                                                                                   let q779 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q228
                                                                                   let q780 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177
                                                                                   have q781 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q777 q778 (@RankCircuits.Cash.Proof.aj ℝ q3 q779 q780)
                                                                                   have q783 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                                                                   have q784 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                   have q785 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q786 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q784 q785
                                                                                   have q787 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q44 q786)
                                                                                   have q788 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q789 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q784 q788 q145
                                                                                   have q790 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                   have q791 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q49 rfl
                                                                                   have q792 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q790 q791 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q793 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q783 q792 (RankCircuits.Cash.L.negD _ _ 1 q789 q787)
                                                                                   have q794 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                                   have q795 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q794 q145
                                                                                   have q796 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q795 q793)
                                                                                   have q797 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨79796234422367787993801, 0, 1041649999999⟩)
                                                                                     (⟨0, 79796234422367787993801, 1041649999999⟩) q14 rfl
                                                                                   have q798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨79796234422367787993801, 0, 1041649999999⟩)
                                                                                     (⟨2302432635515239, 0, 20832⟩) q49 rfl
                                                                                   have q799 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q797 q798 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q800 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q796 q54 q799
                                                                                   have q801 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q97 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q802 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q97 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q803 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q498
                                                                                   have q804 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q802 (@RankCircuits.Cash.Proof.azl ℝ q3 q803)
                                                                                   have q805 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q103 q497 q440 q801 q804
                                                                                   have q806 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q498 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q807 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q97) q803 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q97)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q498) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q802 q806 q145
                                                                                   have q808 := RankCircuits.Cash.L.negD _ _ 4 q807 (RankCircuits.Cash.L.packD _ _ q805)
                                                                                   have q809 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q97) rfl
                                                                                   have q810 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q498) rfl
                                                                                   let q811 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q498
                                                                                   have q812 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q809 q810 (@RankCircuits.Cash.Proof.aj ℝ q3 q106 q811)
                                                                                   have q813 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q368 q812 q808
                                                                                   have q814 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q106 q811) RankCircuits.Cash.Proof.Kind.eq q813
                                                                                   have q815 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q97) rfl
                                                                                   have q816 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q498) rfl
                                                                                   let q817 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q97
                                                                                   let q818 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q498
                                                                                   have q819 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q815 q816 (@RankCircuits.Cash.Proof.aj ℝ q3 q817 q818)
                                                                                   have q820 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q800 (RankCircuits.Cash.Proof.heqMul _ _ _ q814 q819)
                                                                                     (@RankCircuits.Cash.Proof.right0 ℝ _ q817 q818 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q817 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q817)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q818))
                                                                                   have q821 := @RankCircuits.Cash.Proof.ajs ℝ q3 q779 (RankCircuits.Cash.Proof.leaf ⟨0, 79796234422367787993801, 1041649999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                   let q822 := RankCircuits.Cash.Proof.node q768 q817
                                                                                   have q823 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2302432635515239, 0, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q822
                                                                                   have q824 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q768 q817) q823
                                                                                   let q825 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 79796234422367787993801, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q779
                                                                                   let q826 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2302432635515239, 0, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q822
                                                                                   have q827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q821 q824 (@RankCircuits.Cash.Proof.aj ℝ q3 q825 q826)
                                                                                   let q828 := RankCircuits.Cash.Proof.node q760 q780
                                                                                   let q829 := RankCircuits.Cash.Proof.node q828 q818
                                                                                   have q830 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q828 q818) (@RankCircuits.Cash.Proof.aj ℝ q3 q762 q829)
                                                                                   have q831 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q825 q826) (RankCircuits.Cash.Proof.node q762 q829)
                                                                                   have q832 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q827 q830 q831
                                                                                   have q834 := @RankCircuits.Cash.Proof.ajs ℝ q3 q720 (RankCircuits.Cash.Proof.leaf ⟨2302432635515239, 0, 20832⟩ (RankCircuits.Cash.Proof.pre
                                                                                     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                   let q835 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2302432635515239, 0, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q720
                                                                                   have q836 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q834 (@RankCircuits.Cash.Proof.aj ℝ q3 q604 q835)
                                                                                   let q837 := RankCircuits.Cash.Proof.node q604 q835
                                                                                   have q838 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q836 (@RankCircuits.Cash.Proof.aj ℝ q3 q837 q822)
                                                                                   have q839 := @RankCircuits.Cash.Proof.aj ℝ q3 q825 (RankCircuits.Cash.Proof.node q837 q822)
                                                                                   have q840 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q838 q839
                                                                                   have q841 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q100 (⟨40, 0, 0⟩) (⟨0, 4, 0⟩) (⟨36, 0, 0⟩) rfl
                                                                                   let q842 := RankCircuits.Cash.Proof.leaf ⟨36, 0, 0⟩ q100
                                                                                   have q843 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q841 (@RankCircuits.Cash.Proof.aj ℝ q3 q842 q660)
                                                                                   have q844 := @RankCircuits.Cash.Proof.right1 ℝ _ q760 q780 q183 RankCircuits.Cash.Proof.z q760 q178 (@RankCircuits.Cash.Proof.azr ℝ q3 q760)
                                                                                   have q845 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q818
                                                                                   let q846 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q818
                                                                                   have q847 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q844 q845 (@RankCircuits.Cash.Proof.aj ℝ q3 q760 q846)
                                                                                   let q848 := RankCircuits.Cash.Proof.node q842 q660
                                                                                   let q849 := RankCircuits.Cash.Proof.node q760 q846
                                                                                   have q850 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q843 q847 (@RankCircuits.Cash.Proof.aj ℝ q3 q848 q849)
                                                                                   have q851 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q840 q850 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q853 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                                                                   have q854 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2302432635515239, 20832⟩) (⟨2302432635515239, 0, 20832⟩) rfl
                                                                                   have q855 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q372 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                                   have q856 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q854 q855 q145
                                                                                   have q857 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q853 q856 q145
                                                                                   have q858 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q423 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                                   have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q97 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                                                                   have q860 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q858 q859 q145
                                                                                   have q861 := @RankCircuits.Cash.Proof.both ℝ _ q573 q574 q837 q822 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q857 q860 q145
                                                                                   have q862 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨79796234422367787993801, 0, 1041649999999⟩)
                                                                                     (⟨0, 79796234422367787993801, 1041649999999⟩) rfl
                                                                                   have q863 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q864 := @RankCircuits.Cash.Proof.left1 ℝ _ q89 q229 q779 RankCircuits.Cash.Proof.z q89 q863 (@RankCircuits.Cash.Proof.azr ℝ q3 q89)
                                                                                   have q865 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨79796234422367787993801, 0, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q556
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 79796234422367787993801, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q779 RankCircuits.Cash.Proof.z q89 q89 q862 q864
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ q3 q89)
                                                                                   have q866 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q865 q861 (@RankCircuits.Cash.Proof.azr ℝ q3 q89)
                                                                                   have q867 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q100 (⟨0, 36, 0⟩) (⟨36, 0, 0⟩) rfl
                                                                                   have q868 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q326 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                   have q869 := @RankCircuits.Cash.Proof.right0 ℝ _ q659 q642 q343 RankCircuits.Cash.Proof.z q642 q868 (@RankCircuits.Cash.Proof.azl ℝ q3 q642)
                                                                                   have q870 := @RankCircuits.Cash.Proof.both ℝ _ q578 q343 q842 q660 RankCircuits.Cash.Proof.z q642 q642 q867 q869 (@RankCircuits.Cash.Proof.azl ℝ q3 q642)
                                                                                   have q871 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q485 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                   have q872 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q498 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                   have q873 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q508 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q818 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q646 q872 q145
                                                                                   have q874 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q871 q873 q145
                                                                                   have q875 := @RankCircuits.Cash.Proof.both ℝ _ q580 q547 q848 q849 q642 RankCircuits.Cash.Proof.z q642 q870 q874 (@RankCircuits.Cash.Proof.azr ℝ q3 q642)
                                                                                   have q876 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q866 q875 (@RankCircuits.Cash.Proof.aj ℝ q3 q89 q642)
                                                                                   have q879 := fun (q1 : ¬47 * w p ≤ spec p) => have q154 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) (spec p)
                                                                                     (47 * w p) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q155 := (RankCircuits.Cash.Proof.certify _ _ _ _ q153 q154 :);
                                                                                     have q161 := (RankCircuits.Cash.L.negD _ _ 5 q160 (RankCircuits.Cash.L.packD _ _ q155) :); have q171 := (fun (q130 : RankCircuits.Cash.L.D
                                                                                     (RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 46⟩ q131)) 6) =>
                                                                                     have q136 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q129 q135 q130 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q166 q132 q168
                                                                                     (@RankCircuits.Cash.Proof.azr ℝ q3 q169) _ 1 5 _ q136 (RankCircuits.Cash.L.packD _ _ q137) (RankCircuits.Cash.L.negD _ _ 6 q164 q161)
                                                                                     (@RankCircuits.Cash.L.topD ℝ q3 q169) (@Eq.refl Bool true) :) :); have q172 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q129 q135
                                                                                     (RankCircuits.Cash.L.refute _ _ q171) :); have q186 := (fun (q127 : RankCircuits.Cash.L.D q8 6) =>
                                                                                     have q182 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q129 q133 q127 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q173 q175 q176 q181 _ 5 _ _ q182
                                                                                     (RankCircuits.Cash.L.packD _ _ q128) q172 (@RankCircuits.Cash.L.topD ℝ q3 q184) (@Eq.refl Bool true) :) :); have q192 := (fun
                                                                                     (q126 : RankCircuits.Cash.L.D q4 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q12 q188 q190 _ _ 4 _ q126
                                                                                     (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.packD _ _ q39) (@RankCircuits.Cash.L.topD ℝ q3 q10) (@Eq.refl Bool true) :); have q194 := (fun
                                                                                     (q124 : RankCircuits.Cash.L.D q77 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ 5 _ q124 q125 (RankCircuits.Cash.L.refute _ _ q192) rfl :);
                                                                                     have q196 := (fun (q122 : RankCircuits.Cash.L.D q123 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ q122 (@RankCircuits.Cash.L.topD ℝ q3 q123)
                                                                                     (RankCircuits.Cash.L.refute _ _ q194) rfl :); have q198 := (fun (q120 : RankCircuits.Cash.L.D q121 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ q120 (@RankCircuits.Cash.L.topD ℝ q3 q99) (RankCircuits.Cash.L.refute _ _ q196) rfl :);
                                                                                     have q200 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q198) q199 :); have q202 := (fun (q117 : RankCircuits.Cash.L.D q118 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ 5 _ q117 q119 q200 rfl :); have q204 := (fun (q114 : RankCircuits.Cash.L.D q115 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ 5 _ q114 q116 (RankCircuits.Cash.L.refute _ _ q202) rfl :); have q206 := (fun
                                                                                     (q113 : RankCircuits.Cash.L.D q93 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ q113 (@RankCircuits.Cash.L.topD ℝ q3 q93)
                                                                                     (RankCircuits.Cash.L.refute _ _ q204) rfl :); have q208 := (fun (q92 : RankCircuits.Cash.L.D q102 3) => RankCircuits.Cash.L.orClash _ _ _ _ q112
                                                                                     (RankCircuits.Cash.L.refute _ _ q206) q92 :); have q209 := (@RankCircuits.Cash.L.unpackD ℝ q3 q102 RankCircuits.Cash.Proof.Kind.eq
                                                                                     (RankCircuits.Cash.L.refute _ _ q208) :); have q233 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q209 q218) q232
                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q216 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q213 q214 q229 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q213 q229)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ q214 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q216)) :);
                                                                                     have q246 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q91 q233 q245 :);
                                                                                     have q247 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q58 q246
                                                                                     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q216 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q241 q242 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q241)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q242) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q216)) :); have q336 := (fun
                                                                                     (q323 : RankCircuits.Cash.L.D q327 3) => RankCircuits.Cash.L.orClash _ _ _ _ q334 (RankCircuits.Cash.L.refute _ _ q196) q323 :);
                                                                                     have q337 := (@RankCircuits.Cash.L.unpackD ℝ q3 q327 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q336) :);
                                                                                     have q346 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q322 (RankCircuits.Cash.Proof.heqMul _ _ _ q337 q345)
                                                                                     (@RankCircuits.Cash.Proof.right0 ℝ _ q342 q344 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q319 _ q342 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q319 q342)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q344)) :);
                                                                                     have q402 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q346 q390 q401 :); have q443 := (fun
                                                                                     (q441 : RankCircuits.Cash.L.D q96 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ q441 (@RankCircuits.Cash.L.topD ℝ q3 q99)
                                                                                     (RankCircuits.Cash.L.refute _ _ q206) rfl :); have q445 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q443) q444 :);
                                                                                     have q447 := (fun (q438 : RankCircuits.Cash.L.D q439 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q440 _ _ _ q445 q445 q438 rfl :); have q449 := (fun
                                                                                     (q436 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q437 _ _ _ (RankCircuits.Cash.L.refute _ _ q447)
                                                                                     (RankCircuits.Cash.L.refute _ _ q447) q436 rfl :); have q451 := (fun (q435 : RankCircuits.Cash.L.D q61 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q63 _ _ _ (RankCircuits.Cash.L.refute _ _ q449) (RankCircuits.Cash.L.refute _ _ q449) q435 rfl :);
                                                                                     have q454 := (fun (q452 : RankCircuits.Cash.L.D q99 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _ q452
                                                                                     (@RankCircuits.Cash.L.topD ℝ q3 q99) q445 rfl :); have q456 := (fun (q434 : RankCircuits.Cash.L.D q422 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q428 _ _ _ (RankCircuits.Cash.L.refute _ _ q451) (RankCircuits.Cash.L.refute _ _ q454) q434 rfl :);
                                                                                     have q463 := (fun (q421 : RankCircuits.Cash.L.D q425 3) => RankCircuits.Cash.L.orClash _ _ _ _ q433 (RankCircuits.Cash.L.refute _ _ q456)
                                                                                     (RankCircuits.Cash.L.negD _ _ _ q461 q421) :); have q464 := (@RankCircuits.Cash.L.unpackD ℝ q3 q425 RankCircuits.Cash.Proof.Kind.eq
                                                                                     (RankCircuits.Cash.L.refute _ _ q463) :); have q480 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q416 q420)
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q464 q473) q479 :);
                                                                                     have q531 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q480 q519 q530 :);
                                                                                     have q551 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q402 q531 q550 :);
                                                                                     have q584 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q247 q551 q583 :);
                                                                                     have q649 := (@RankCircuits.Cash.L.weaken ℝ _ q8 1 3 rfl (RankCircuits.Cash.L.refute _ _ q186) :);
                                                                                     have q650 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q129 q133 q649 :); have q657 := (fun (q641 : RankCircuits.Cash.L.D q644 3) =>
                                                                                     RankCircuits.Cash.L.orClash _ _ _ _ q648 q650 (RankCircuits.Cash.L.negD _ _ _ q655 q641) :);
                                                                                     have q658 := (@RankCircuits.Cash.L.unpackD ℝ q3 q644 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q657) :);
                                                                                     have q667 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q637 q640) q658 q666 :); have q682 := (fun
                                                                                     (q677 : RankCircuits.Cash.L.D q678 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q680 _ _ _ (RankCircuits.Cash.L.refute _ _ q456)
                                                                                     (RankCircuits.Cash.L.refute _ _ q456) q677 rfl :); have q684 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q682) q683 :);
                                                                                     have q686 := (fun (q674 : RankCircuits.Cash.L.D q481 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q676 _ _ _ q684
                                                                                     (RankCircuits.Cash.L.refute _ _ q454) q674 rfl :); have q688 := (fun (q673 : RankCircuits.Cash.L.D q219 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q484 _ _ _ (RankCircuits.Cash.L.refute _ _ q686) (RankCircuits.Cash.L.refute _ _ q686) q673 rfl :);
                                                                                     have q690 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q688) q689 :); have q692 := (fun (q672 : RankCircuits.Cash.L.D q221 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q224 _ _ _ q690 q690 q672 rfl :); have q704 := (fun (q670 : RankCircuits.Cash.L.D q174 6) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q222 q175 q671 (@RankCircuits.Cash.Proof.left1 ℝ _ q229 q183 _ _ q229 q178
                                                                                     (@RankCircuits.Cash.Proof.azr ℝ q3 q229)) _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q692) q670 (RankCircuits.Cash.L.packD _ _ q702)
                                                                                     (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q706 := (fun (q668 : RankCircuits.Cash.L.D q184 6) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q173 q175 q176 q181 _ _ _ _ q669 (RankCircuits.Cash.L.refute _ _ q704) q172 q668 rfl :);
                                                                                     have q707 := (@RankCircuits.Cash.L.unpackD ℝ q3 q184 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q706) :);
                                                                                     have q714 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q667 q707 q713 :);
                                                                                     have q723 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q625 q714 q722 :); have q754 := (fun
                                                                                     (q742 : RankCircuits.Cash.L.D q744 3) => RankCircuits.Cash.L.orClash _ _ _ _ q749 (RankCircuits.Cash.L.refute _ _ q686)
                                                                                     (RankCircuits.Cash.L.negD _ _ _ q752 q742) :); have q755 := (@RankCircuits.Cash.L.unpackD ℝ q3 q744 RankCircuits.Cash.Proof.Kind.eq
                                                                                     (RankCircuits.Cash.L.refute _ _ q754) :); have q771 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q738 q741)
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q755 q764) q770 :); have q782 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q771
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q776 q781) (@RankCircuits.Cash.Proof.both ℝ _ q768 _ q779 q780 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q768 q779)
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q762 q760 q780 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q760 q780) (@RankCircuits.Cash.Proof.aj ℝ _ q762 _))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q833 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q782 q820 q832 :);
                                                                                     have q852 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q723 q833 q851 :);
                                                                                     have q877 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q584 q852 q876 :);
                                                                                     have q878 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 q877 (@RankCircuits.Cash.Proof.both ℝ _ q6 _ q89 q642 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) q189 q145) :); (RankCircuits.Cash.Proof.hfalse q878 :)
                                                                                   exact Classical.byContradiction q879)
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 := spec p
                                                                                   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                   let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 120 RankCircuits.Cash.Proof.eps)
                                                                                   let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                   let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (marker p)) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                                   let q10 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q11 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                                   let q12 := RankCircuits.Cash.Proof.node q7 q11
                                                                                   have q13 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q5
                                                                                   have q14 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q9
                                                                                   have q15 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p))
                                                                                   have q16 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                                   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q16) rfl
                                                                                   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q17
                                                                                   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q16) rfl
                                                                                   have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q19
                                                                                   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q16) rfl
                                                                                   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                                                   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q16) rfl
                                                                                   have q24 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q23
                                                                                   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q16) rfl
                                                                                   have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                                                                                   have q27 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q16
                                                                                   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                                   have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q28
                                                                                   have q30 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q16
                                                                                   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                                                   have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q31
                                                                                   have q33 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 30 q16
                                                                                   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                                                   have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q34
                                                                                   have q36 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 60 60 q16
                                                                                   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                                                   have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q37
                                                                                   have q39 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (marker p))
                                                                                   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q41 := @RankCircuits.Cash.Proof.aj ℝ q4 q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                                                   have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q38 (RankCircuits.Cash.Proof.normNeg _ _ _ q39 q40) q41
                                                                                   have q43 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q42 (cast_marker p)
                                                                                   have q45 := fun (q3 : RankCircuits.Cash.L.D q12 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q5 _ q9 _ q5 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q5))
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q7 q11 _ _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q7)) _ _ 4 _
                                                                                     (@RankCircuits.Cash.L.topD ℝ q4 q5) (@RankCircuits.Cash.L.topD ℝ q4 q9) (RankCircuits.Cash.L.packD _ _ q43) q3 rfl
                                                                                   have q46 := @RankCircuits.Cash.L.unpackD ℝ q4 q12 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q45)
                                                                                   let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 17 RankCircuits.Cash.Proof.eps)
                                                                                   have q48 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q47
                                                                                   let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 34 RankCircuits.Cash.Proof.eps)
                                                                                   have q50 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q49
                                                                                   have q51 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 17 17 q16
                                                                                   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                                                                   let q53 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q47) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q56 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                                                                   have q58 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.azr ℝ q4 q57)
                                                                                   have q59 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q48 q50 q52 q54 q58
                                                                                   have q60 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q59)
                                                                                   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24, 0, 6⟩) (⟨24, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) (@Eq.refl Bool true)
                                                                                   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨24, 0, 6⟩) (⟨0, 48, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) (@Eq.refl Bool true)
                                                                                   let q63 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 6⟩ q56
                                                                                   let q64 := RankCircuits.Cash.Proof.leaf ⟨0, 48, 6⟩ q53
                                                                                   have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@RankCircuits.Cash.Proof.aj ℝ q4 q63 q64)
                                                                                   let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)
                                                                                   let q68 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                                                                   let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
                                                                                   let q71 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
                                                                                   let q73 := RankCircuits.Cash.Proof.node q69 q72
                                                                                   let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                                                                                   let q75 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q74) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q76 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75
                                                                                   let q77 := RankCircuits.Cash.Proof.node q73 q76
                                                                                   have q78 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q70
                                                                                   have q79 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q74
                                                                                   have q80 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q67
                                                                                   let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                                                                                   let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75
                                                                                   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q84 := @RankCircuits.Cash.Proof.left1 ℝ _ q69 q72 q81 RankCircuits.Cash.Proof.z q69 q83 (@RankCircuits.Cash.Proof.azr ℝ q4 q69)
                                                                                   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q86 := @RankCircuits.Cash.Proof.both ℝ _ q73 q76 q81 q82 q69 RankCircuits.Cash.Proof.z q69 q84 q85 (@RankCircuits.Cash.Proof.azr ℝ q4 q69)
                                                                                   have q87 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q78 q79 q80 q23 (@RankCircuits.Cash.Proof.aj ℝ q4 q81 q82) q86
                                                                                   let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)
                                                                                   let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)
                                                                                   let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)
                                                                                   have q95 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q31)
                                                                                   let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 60 RankCircuits.Cash.Proof.eps)
                                                                                   have q98 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q34)
                                                                                   have q101 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q4 q2)
                                                                                   let q103 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q104 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103
                                                                                   let q105 := RankCircuits.Cash.Proof.node q9 q104
                                                                                   have q106 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q105
                                                                                   have q107 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                                                                   have q108 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                                                                   have q109 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
                                                                                   have q110 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q109 (@RankCircuits.Cash.Proof.normOne ℝ q4)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                   have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q113 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                                   have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q112 q113
                                                                                   have q115 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q110 q114
                                                                                   have q116 := @RankCircuits.Cash.Proof.ajs ℝ q4 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                   let q117 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q9
                                                                                   have q118 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q116 (@RankCircuits.Cash.Proof.aj ℝ q4 q117 q104)
                                                                                   have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 q115 q118
                                                                                   have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q123 q40 q113
                                                                                   have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q122 q113
                                                                                   have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q127 q113
                                                                                   have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q128 q112 q113
                                                                                   have q130 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azl ℝ q4 q9)
                                                                                   have q131 := @RankCircuits.Cash.Proof.left0 ℝ _ q117 q104 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q9 q105 q130
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ q4 q9 q104)
                                                                                   let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q105) 1 RankCircuits.Cash.Proof.eps)
                                                                                   let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                                                                   have q136 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q135
                                                                                   have q137 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q4 q9)
                                                                                   let q138 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q135) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                                   have q141 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.azl ℝ q4 q140)
                                                                                   have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q143 q113
                                                                                   let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138
                                                                                   let q146 := RankCircuits.Cash.Proof.node q145 q11
                                                                                   have q147 := RankCircuits.Cash.L.negD _ _ _ q144 (@RankCircuits.Cash.L.topD ℝ q4 q146)
                                                                                   have q150 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.azr ℝ q4 q5)
                                                                                   have q151 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 q11 q140 RankCircuits.Cash.Proof.z q7 q143 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
                                                                                   have q162 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q25)
                                                                                   have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                                                                   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) (@Eq.refl Bool true)
                                                                                   have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q71) (@Eq.refl Bool true)
                                                                                   let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q68
                                                                                   let q173 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q71
                                                                                   have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q4 q172 q173)
                                                                                   let q175 := RankCircuits.Cash.Proof.node q172 q173
                                                                                   let q176 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q75
                                                                                   have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q169 (@RankCircuits.Cash.Proof.aj ℝ q4 q175 q176)
                                                                                   let q178 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
                                                                                   have q179 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q178
                                                                                   let q180 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q178) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q181 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q180 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q180 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q183 := @RankCircuits.Cash.Proof.left1 ℝ _ q81 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q180) (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ q180) RankCircuits.Cash.Proof.z q81 q182 (@RankCircuits.Cash.Proof.azr ℝ q4 q81)
                                                                                   have q184 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q179 q78 q21 q181 q183
                                                                                   have q185 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q184)
                                                                                   have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q71) rfl
                                                                                   have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q180) (@Eq.refl Bool true)
                                                                                   let q188 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q71
                                                                                   let q189 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q180
                                                                                   have q190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@RankCircuits.Cash.Proof.aj ℝ q4 q188 q189)
                                                                                   have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q71 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                                   have q192 := @RankCircuits.Cash.Proof.left1 ℝ _ q172 q173 q188 RankCircuits.Cash.Proof.z q172 q191 (@RankCircuits.Cash.Proof.azr ℝ q4 q172)
                                                                                   let q193 := RankCircuits.Cash.Proof.node q172 q189
                                                                                   have q194 := @RankCircuits.Cash.Proof.right0 ℝ _ q188 q189 q175 q172 q193 q192 (@RankCircuits.Cash.Proof.aj ℝ q4 q172 q189)
                                                                                   have q195 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.aj ℝ q4 q193 q176)
                                                                                   let q198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)
                                                                                   have q199 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q198
                                                                                   have q200 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q75 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q202 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q198) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202
                                                                                   have q204 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.azr ℝ q4 q203)
                                                                                   have q205 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q79 q199 q17 q200 q204
                                                                                   have q206 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q205)
                                                                                   have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160, 0, 6⟩) (⟨160, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) (@Eq.refl Bool true)
                                                                                   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨160, 0, 6⟩) (⟨0, 320, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                                                                   have q209 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨160, 0, 6⟩ q202) (RankCircuits.Cash.Proof.leaf ⟨0, 320, 6⟩ q75)
                                                                                   have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q208 q209
                                                                                   have q211 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q94
                                                                                   have q212 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q97
                                                                                   let q213 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q94) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q214 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q213 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q213 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q97) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216
                                                                                   have q218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q215 (@RankCircuits.Cash.Proof.azr ℝ q4 q217)
                                                                                   have q219 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q211 q212 q34 q214 q218
                                                                                   have q220 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q219)
                                                                                   have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q216) (@Eq.refl Bool true)
                                                                                   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q213) (@Eq.refl Bool true)
                                                                                   let q223 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q216
                                                                                   let q224 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q213
                                                                                   have q225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q221 q222 (@RankCircuits.Cash.Proof.aj ℝ q4 q223 q224)
                                                                                   let q228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 140 RankCircuits.Cash.Proof.eps)
                                                                                   have q229 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q228
                                                                                   have q230 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q4 q228)
                                                                                   have q232 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 70 70 q16
                                                                                   have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q232 rfl
                                                                                   let q235 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 70 RankCircuits.Cash.Proof.eps)
                                                                                   have q236 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 35 35 q16
                                                                                   have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 rfl
                                                                                   let q239 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 35 RankCircuits.Cash.Proof.eps)
                                                                                   have q240 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 34 1 q16
                                                                                   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 rfl
                                                                                   have q244 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 16 1 q16
                                                                                   have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 rfl
                                                                                   let q247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 16 RankCircuits.Cash.Proof.eps)
                                                                                   have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 8 8 q16) rfl
                                                                                   let q250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 8 RankCircuits.Cash.Proof.eps)
                                                                                   have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 4 4 q16) rfl
                                                                                   let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 4 RankCircuits.Cash.Proof.eps)
                                                                                   have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 2 q16) rfl
                                                                                   have q260 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q21)
                                                                                   have q266 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q17)
                                                                                   have q281 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q52)
                                                                                   have q287 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q237)
                                                                                   have q291 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q254
                                                                                   have q292 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q291 q251
                                                                                   have q293 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q292 q248
                                                                                   have q294 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q245
                                                                                   have q295 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q294 q52
                                                                                   have q296 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q295 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (N p)) q241
                                                                                   have q297 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q296 q237
                                                                                   have q298 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q297 q233
                                                                                   have q299 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q298 (RankCircuits.Cash.Proof.normNeg _ _ _ q109 q112) (@RankCircuits.Cash.Proof.aj ℝ q4 q228 q104)
                                                                                   have q300 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q299 (cast_spec p)
                                                                                   let q301 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q228) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q302 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301)
                                                                                   have q303 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q139 q302
                                                                                   have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q304 q113
                                                                                   let q306 := RankCircuits.Cash.Proof.node q145 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q301)
                                                                                   have q307 := RankCircuits.Cash.L.negD _ _ _ q305 (@RankCircuits.Cash.L.topD ℝ q4 q306)
                                                                                   let q313 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q138
                                                                                   have q315 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                                                                   have q316 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q90
                                                                                   have q317 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q319 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q90) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q319
                                                                                   have q321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q318 (@RankCircuits.Cash.Proof.azl ℝ q4 q320)
                                                                                   have q322 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q80 q316 q25 q317 q321
                                                                                   have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q319 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q318 q323 q113
                                                                                   have q325 := RankCircuits.Cash.L.negD _ _ 4 q324 (RankCircuits.Cash.L.packD _ _ q322)
                                                                                   have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
                                                                                   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q319) rfl
                                                                                   let q328 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q319
                                                                                   have q329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q326 q327 (@RankCircuits.Cash.Proof.aj ℝ q4 q69 q328)
                                                                                   have q330 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q329 q325
                                                                                   have q331 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q69 q328) RankCircuits.Cash.Proof.Kind.eq q330
                                                                                   have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
                                                                                   have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q319) rfl
                                                                                   let q334 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q68
                                                                                   let q335 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q319
                                                                                   have q336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q333 (@RankCircuits.Cash.Proof.aj ℝ q4 q334 q335)
                                                                                   have q340 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q342 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q216
                                                                                   have q343 := @RankCircuits.Cash.Proof.left0 ℝ _ q223 q7 q342 RankCircuits.Cash.Proof.z q7 q341 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
                                                                                   have q344 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q212 q13 q37 q340 q343
                                                                                   have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q341 q345 q113
                                                                                   have q347 := RankCircuits.Cash.L.negD _ _ 4 q346 (RankCircuits.Cash.L.packD _ _ q344)
                                                                                   have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q216) rfl
                                                                                   have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
                                                                                   let q350 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q6
                                                                                   have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q349 (@RankCircuits.Cash.Proof.aj ℝ q4 q217 q350)
                                                                                   have q352 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q351 q347
                                                                                   have q353 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q217 q350) RankCircuits.Cash.Proof.Kind.eq q352
                                                                                   have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q216) rfl
                                                                                   have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
                                                                                   let q356 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                                   have q357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q355 (@RankCircuits.Cash.Proof.aj ℝ q4 q342 q356)
                                                                                   have q358 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q239
                                                                                   have q359 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q235
                                                                                   let q360 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q239) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q361 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q360 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q363 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q235) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q364 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q363
                                                                                   have q365 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q362 (@RankCircuits.Cash.Proof.azl ℝ q4 q364)
                                                                                   have q366 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q358 q359 q237 q361 q365
                                                                                   have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q363 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q362 q367 q113
                                                                                   have q369 := RankCircuits.Cash.L.negD _ _ 4 q368 (RankCircuits.Cash.L.packD _ _ q366)
                                                                                   have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q360) rfl
                                                                                   have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q363) rfl
                                                                                   have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q370 q371 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q373 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q372 q369
                                                                                   let q374 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q360
                                                                                   have q375 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q374 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 1⟩ q363)) RankCircuits.Cash.Proof.Kind.eq q373
                                                                                   have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24, 6⟩) (⟨0, 24, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q360) rfl
                                                                                   have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 24, 6⟩) (⟨12, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q363) rfl
                                                                                   have q378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q379 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q353 q357) (RankCircuits.Cash.Proof.heqMul _ _ _ q375 q378)
                                                                                     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q342 q356 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q356 _)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q342 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   let q381 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q180
                                                                                   let q382 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q203 q381) q82
                                                                                   have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q384 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q180
                                                                                   have q385 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q383 (@RankCircuits.Cash.Proof.azl ℝ q4 q384)
                                                                                   have q386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q385 q85 (@RankCircuits.Cash.Proof.azr ℝ q4 q384)
                                                                                   have q387 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q199 q79 q179 q19 (@RankCircuits.Cash.Proof.aj ℝ q4 q203 q82) q386
                                                                                   have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q389 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q390 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q391 := @RankCircuits.Cash.Proof.both ℝ _ q203 q381 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q202) q384 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q389 q390 q113
                                                                                   have q392 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q388 q113
                                                                                   have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                                                                   have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) rfl
                                                                                   have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q180) rfl
                                                                                   let q399 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q202
                                                                                   let q400 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q180
                                                                                   have q401 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@RankCircuits.Cash.Proof.aj ℝ q4 q399 q400)
                                                                                   have q402 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q399 q400) (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q75)
                                                                                   have q403 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q396 q402
                                                                                   let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                                                                   let q406 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q247) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q407 := RankCircuits.Cash.Proof.node q405 (RankCircuits.Cash.Proof.node q76 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q406))
                                                                                   have q408 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q247
                                                                                   let q409 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q406
                                                                                   have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q406 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q411 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q410 q113
                                                                                   have q412 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q411 (@RankCircuits.Cash.Proof.azr ℝ q4 q405)
                                                                                   have q413 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q408 q79 q48 q245 (@RankCircuits.Cash.Proof.ajs ℝ q4 q409 q82) q412
                                                                                   have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨48, 0, 6⟩) (⟨48, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
                                                                                   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨48, 0, 6⟩) (⟨0, 48, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                                                                   have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨48, 0, 6⟩) (⟨0, 48, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q406) rfl
                                                                                   have q420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q418 q419 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q421 := RankCircuits.Cash.Proof.leaf ⟨48, 0, 6⟩ q53
                                                                                   let q422 := RankCircuits.Cash.Proof.leaf ⟨0, 48, 6⟩ q406
                                                                                   have q423 := @RankCircuits.Cash.Proof.aj ℝ q4 q421 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 48, 6⟩ q75) q422)
                                                                                   have q424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q417 q420 q423
                                                                                   let q425 := RankCircuits.Cash.Proof.node q400 q421
                                                                                   have q426 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q400 q421) (@RankCircuits.Cash.Proof.aj ℝ q4 q399 q425)
                                                                                   have q427 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q75 (⟨32, 0, 0⟩) (⟨0, 48, 6⟩) (⟨176, 0, 6⟩) rfl
                                                                                   let q428 := RankCircuits.Cash.Proof.leaf ⟨176, 0, 6⟩ q75
                                                                                   have q429 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q427 (@RankCircuits.Cash.Proof.aj ℝ q4 q428 q422)
                                                                                   have q430 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q399 q425) (RankCircuits.Cash.Proof.node q428 q422)
                                                                                   have q431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q426 q429 q430
                                                                                   have q433 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q253
                                                                                   have q434 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q250
                                                                                   let q435 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q253) 1 RankCircuits.Cash.Proof.eps
                                                                                   have q436 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q435 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q435 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q438 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q250) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q439 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q438
                                                                                   have q440 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q437 (@RankCircuits.Cash.Proof.azr ℝ q4 q439)
                                                                                   have q441 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q433 q434 q251 q436 q440
                                                                                   have q442 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q441)
                                                                                   have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨96, 0, 6⟩) (⟨96, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q438) (@Eq.refl Bool true)
                                                                                   have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨96, 0, 6⟩) (⟨0, 192, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q435) (@Eq.refl Bool true)
                                                                                   let q445 := RankCircuits.Cash.Proof.leaf ⟨96, 0, 6⟩ q438
                                                                                   let q446 := RankCircuits.Cash.Proof.leaf ⟨0, 192, 6⟩ q435
                                                                                   have q447 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q444 (@RankCircuits.Cash.Proof.aj ℝ q4 q445 q446)
                                                                                   have q450 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q202 (⟨160, 0, 6⟩) (⟨32, 0, 0⟩) (⟨384, 0, 6⟩) rfl
                                                                                   let q451 := RankCircuits.Cash.Proof.node q313 q335
                                                                                   have q452 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.azl ℝ q4 q451)
                                                                                   let q453 := RankCircuits.Cash.Proof.leaf ⟨384, 0, 6⟩ q202
                                                                                   have q454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q450 q452 (@RankCircuits.Cash.Proof.aj ℝ q4 q453 q451)
                                                                                   let q455 := RankCircuits.Cash.Proof.node q453 q451
                                                                                   let q456 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 6⟩ q360
                                                                                   let q457 := RankCircuits.Cash.Proof.node q356 q456
                                                                                   let q458 := RankCircuits.Cash.Proof.node q457 (RankCircuits.Cash.Proof.node q425 q445)
                                                                                   have q459 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.aj ℝ q4 q455 q458)
                                                                                   have q460 := @RankCircuits.Cash.Proof.aj ℝ q4 q334 (RankCircuits.Cash.Proof.node q455 q458)
                                                                                   have q461 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q459 q460
                                                                                   have q462 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q75 (⟨0, 320, 6⟩) (⟨176, 0, 6⟩) (⟨0, 144, 6⟩) rfl
                                                                                   let q463 := RankCircuits.Cash.Proof.leaf ⟨0, 144, 6⟩ q75
                                                                                   have q464 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q462 (@RankCircuits.Cash.Proof.aj ℝ q4 q224 q463)
                                                                                   let q465 := RankCircuits.Cash.Proof.node q224 q463
                                                                                   have q466 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q464 (@RankCircuits.Cash.Proof.aj ℝ q4 q446 q465)
                                                                                   let q467 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 6⟩ q363
                                                                                   let q468 := RankCircuits.Cash.Proof.node q467 q140
                                                                                   have q469 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q140 q467) (@RankCircuits.Cash.Proof.aj ℝ q4 q468 q422)
                                                                                   let q470 := RankCircuits.Cash.Proof.node q468 q422
                                                                                   have q471 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q446 q465) q470
                                                                                   have q472 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q466 q469 q471
                                                                                   have q473 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q461 q472 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q475 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                                   have q476 := @RankCircuits.Cash.Proof.left1 ℝ _ q63 q172 q334 RankCircuits.Cash.Proof.z q63 q475 (@RankCircuits.Cash.Proof.azr ℝ q4 q63)
                                                                                   have q477 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q180 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                   have q478 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 48, 6⟩) (⟨48, 0, 6⟩) rfl
                                                                                   have q479 := @RankCircuits.Cash.Proof.both ℝ _ q189 q64 q400 q421 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q477 q478 q113
                                                                                   have q480 := @RankCircuits.Cash.Proof.right0 ℝ _ q425 q445 (RankCircuits.Cash.Proof.node q189 q64) RankCircuits.Cash.Proof.z q445 q479
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ q4 q445)
                                                                                   have q481 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q480 (@RankCircuits.Cash.Proof.aj ℝ q4 q457 q445)
                                                                                   let q482 := RankCircuits.Cash.Proof.node q457 q445
                                                                                   have q483 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q481 (@RankCircuits.Cash.Proof.aj ℝ q4 q455 q482)
                                                                                   let q484 := RankCircuits.Cash.Proof.node q455 q482
                                                                                   have q485 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q476 q483 (@RankCircuits.Cash.Proof.aj ℝ q4 q63 q484)
                                                                                   have q486 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q75 (⟨16, 0, 0⟩) (⟨0, 144, 6⟩) (⟨0, 32, 6⟩) rfl
                                                                                   let q487 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 6⟩ q75
                                                                                   have q488 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q486 (@RankCircuits.Cash.Proof.aj ℝ q4 q224 q487)
                                                                                   let q489 := RankCircuits.Cash.Proof.node q224 q487
                                                                                   have q490 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q488 (@RankCircuits.Cash.Proof.aj ℝ q4 q446 q489)
                                                                                   have q491 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q446 q489) q470
                                                                                   have q492 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q490 q491
                                                                                   have q493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q485 q492 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q495 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q202 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q496 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q202 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q497 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q435
                                                                                   have q498 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q496 (@RankCircuits.Cash.Proof.azl ℝ q4 q497)
                                                                                   have q499 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q199 q433 q254 q495 q498
                                                                                   have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q501 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q202) q497 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q202)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q435) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q496 q500 q113
                                                                                   have q502 := RankCircuits.Cash.L.negD _ _ 4 q501 (RankCircuits.Cash.L.packD _ _ q499)
                                                                                   have q503 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) rfl
                                                                                   have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q435) rfl
                                                                                   let q505 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q435
                                                                                   have q506 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q503 q504 (@RankCircuits.Cash.Proof.aj ℝ q4 q203 q505)
                                                                                   have q507 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q506 q502
                                                                                   have q508 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q203 q505) RankCircuits.Cash.Proof.Kind.eq q507
                                                                                   have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 384, 6⟩) (⟨0, 384, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q202) rfl
                                                                                   have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 384, 6⟩) (⟨192, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q435) rfl
                                                                                   let q511 := RankCircuits.Cash.Proof.leaf ⟨0, 384, 6⟩ q202
                                                                                   let q512 := RankCircuits.Cash.Proof.leaf ⟨192, 0, 6⟩ q435
                                                                                   have q513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q509 q510 (@RankCircuits.Cash.Proof.aj ℝ q4 q511 q512)
                                                                                   let q515 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
                                                                                   let q516 := RankCircuits.Cash.Proof.node q320 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q515) q82)
                                                                                   have q517 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q92
                                                                                   have q518 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q319 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q519 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q515
                                                                                   have q520 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.azr ℝ q4 q519)
                                                                                   have q521 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q518 q520 (@RankCircuits.Cash.Proof.azl ℝ q4 q519)
                                                                                   have q522 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q316 q79 q517 q28 (@RankCircuits.Cash.Proof.aj ℝ q4 q320 q82) q521
                                                                                   have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q524 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q523 q388 q113
                                                                                   have q525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q323 q524 q113
                                                                                   have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q319) rfl
                                                                                   have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) rfl
                                                                                   have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                                                                   have q532 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q530 q531 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   let q533 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q319
                                                                                   let q534 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q515
                                                                                   have q535 := @RankCircuits.Cash.Proof.aj ℝ q4 q533 (RankCircuits.Cash.Proof.node q534 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q75))
                                                                                   have q536 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q529 q532 q535
                                                                                   have q538 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q515 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q539 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q540 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213
                                                                                   have q541 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q539 (@RankCircuits.Cash.Proof.azl ℝ q4 q540)
                                                                                   have q542 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q517 q211 q31 q538 q541
                                                                                   have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q544 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q515) q540 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q515)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q213) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q539 q543 q113
                                                                                   have q545 := RankCircuits.Cash.L.negD _ _ 4 q544 (RankCircuits.Cash.L.packD _ _ q542)
                                                                                   have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) rfl
                                                                                   have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q213) rfl
                                                                                   let q548 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q213
                                                                                   have q549 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@RankCircuits.Cash.Proof.aj ℝ q4 q519 q548)
                                                                                   have q550 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q549 q545
                                                                                   have q551 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q519 q548) RankCircuits.Cash.Proof.Kind.eq q550
                                                                                   have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) rfl
                                                                                   have q553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q213) rfl
                                                                                   let q554 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q515
                                                                                   let q555 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q213
                                                                                   have q556 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q552 q553 (@RankCircuits.Cash.Proof.aj ℝ q4 q554 q555)
                                                                                   let q558 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q360
                                                                                   let q559 := RankCircuits.Cash.Proof.node q57 q558
                                                                                   let q560 := RankCircuits.Cash.Proof.node q559 q82
                                                                                   have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                                                                   have q563 := @RankCircuits.Cash.Proof.left0 ℝ _ q562 q374 q57 RankCircuits.Cash.Proof.z q374 q561 (@RankCircuits.Cash.Proof.azl ℝ q4 q374)
                                                                                   have q564 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q563 q85 (@RankCircuits.Cash.Proof.azr ℝ q4 q374)
                                                                                   have q565 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q50 q79 q358 q241 (@RankCircuits.Cash.Proof.aj ℝ q4 q57 q82) q564
                                                                                   have q566 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q567 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q568 := @RankCircuits.Cash.Proof.both ℝ _ q57 q558 q562 q374 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q566 q567 q113
                                                                                   have q569 := @RankCircuits.Cash.Proof.both ℝ _ q559 q82
                                                                                     (RankCircuits.Cash.Proof.node q562 q374) q76 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q568 q388 q113
                                                                                   have q573 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24, 6⟩) (⟨0, 24, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q75) rfl
                                                                                   have q574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24, 6⟩) (⟨0, 24, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) rfl
                                                                                   have q575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 24, 6⟩) (⟨24, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q360) rfl
                                                                                   let q576 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 6⟩ q56
                                                                                   let q577 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 6⟩ q360
                                                                                   have q578 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q574 q575 (@RankCircuits.Cash.Proof.aj ℝ q4 q576 q577)
                                                                                   have q579 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q576 q577) (RankCircuits.Cash.Proof.leaf ⟨0, 24, 6⟩ q75)
                                                                                   have q580 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q578 q573 q579
                                                                                   let q582 := RankCircuits.Cash.Proof.node q511 q533
                                                                                   let q583 := RankCircuits.Cash.Proof.node q582 q577
                                                                                   have q584 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q582 q577) (@RankCircuits.Cash.Proof.aj ℝ q4 q576 q583)
                                                                                   have q585 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                   have q586 := @RankCircuits.Cash.Proof.left1 ℝ _ q512 q534 q554 RankCircuits.Cash.Proof.z q512 q585 (@RankCircuits.Cash.Proof.azr ℝ q4 q512)
                                                                                   have q587 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q75 (⟨8, 0, 0⟩) (⟨0, 24, 6⟩) (⟨32, 0, 6⟩) rfl
                                                                                   let q588 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 6⟩ q75
                                                                                   have q589 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q587 (@RankCircuits.Cash.Proof.aj ℝ q4 q555 q588)
                                                                                   let q590 := RankCircuits.Cash.Proof.node q555 q588
                                                                                   have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q586 q589 (@RankCircuits.Cash.Proof.aj ℝ q4 q512 q590)
                                                                                   let q592 := RankCircuits.Cash.Proof.node q512 q590
                                                                                   have q593 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q576 q583) q592
                                                                                   have q594 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q584 q591 q593
                                                                                   have q596 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q363 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q363 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q598 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q597 q302
                                                                                   have q599 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q359 q229 q233 q596 q598
                                                                                   have q600 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q601 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q597 q600 q113
                                                                                   have q602 := RankCircuits.Cash.L.negD _ _ 4 q601 (RankCircuits.Cash.L.packD _ _ q599)
                                                                                   have q603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q363) rfl
                                                                                   have q604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                   have q605 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q603 q604 (@RankCircuits.Cash.Proof.aj ℝ _ q364 _)
                                                                                   have q606 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q605 q602
                                                                                   have q607 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q364 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 1⟩ q301)) RankCircuits.Cash.Proof.Kind.eq q606
                                                                                   have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 6⟩) (⟨0, 12, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q363) rfl
                                                                                   have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12, 6⟩) (⟨6, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                   have q610 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q608 q609 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q613 := fun (q611 : RankCircuits.Cash.L.D q306 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q229 q136 q230 q303 _ _ 4 3
                                                                                     (@RankCircuits.Cash.L.topD ℝ q4 q228) (@RankCircuits.Cash.L.topD ℝ q4 q135) (RankCircuits.Cash.L.packD _ _ q300)
                                                                                     (@RankCircuits.Cash.L.negD ℝ _ q306 _ 3 q305 q611) rfl
                                                                                   have q614 := @RankCircuits.Cash.L.unpackD ℝ q4 q306 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q613)
                                                                                   have q615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 6⟩) (⟨6, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q138) rfl
                                                                                   have q616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 6⟩) (⟨0, 6, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q301) rfl
                                                                                   have q617 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q615 q616 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q618 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q607 q610) (RankCircuits.Cash.Proof.heqMul _ _ _ q614 q617)
                                                                                     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q301 _ _
                                                                                     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                   have q620 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azl ℝ q4 q135)
                                                                                   have q621 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q122 q113
                                                                                   have q624 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q109 q112)
                                                                                     (@RankCircuits.Cash.Proof.azl ℝ q4 q104)
                                                                                   have q640 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 6⟩) rfl
                                                                                   have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q138) rfl
                                                                                   have q644 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q438 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q645 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q438 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q646 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q438) q409 (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨2, 0, 0⟩ q438) RankCircuits.Cash.Proof.z q409 q645 (@RankCircuits.Cash.Proof.azl ℝ q4 q409)
                                                                                   have q647 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q434 q408 q248 q644 q646
                                                                                   have q648 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q406 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q645 q648 q113
                                                                                   have q650 := RankCircuits.Cash.L.negD _ _ 4 q649 (RankCircuits.Cash.L.packD _ _ q647)
                                                                                   have q651 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q438) rfl
                                                                                   have q652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q406) rfl
                                                                                   let q653 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q406
                                                                                   have q654 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q651 q652 (@RankCircuits.Cash.Proof.aj ℝ q4 q439 q653)
                                                                                   have q655 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q654 q650
                                                                                   have q656 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q439 q653) RankCircuits.Cash.Proof.Kind.eq q655
                                                                                   have q657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 96, 6⟩) (⟨0, 96, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q438) rfl
                                                                                   have q658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 96, 6⟩) (⟨48, 0, 6⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q406) rfl
                                                                                   let q659 := RankCircuits.Cash.Proof.leaf ⟨0, 96, 6⟩ q438
                                                                                   let q660 := RankCircuits.Cash.Proof.leaf ⟨48, 0, 6⟩ q406
                                                                                   have q661 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q657 q658 (@RankCircuits.Cash.Proof.aj ℝ q4 q659 q660)
                                                                                   let q663 := RankCircuits.Cash.Proof.node q145 q533
                                                                                   have q664 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q533 q145) (@RankCircuits.Cash.Proof.aj ℝ q4 q511 q663)
                                                                                   let q665 := RankCircuits.Cash.Proof.node q511 q663
                                                                                   let q666 := RankCircuits.Cash.Proof.node q577 q659
                                                                                   have q667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q664 (@RankCircuits.Cash.Proof.aj ℝ q4 q577 q659) (@RankCircuits.Cash.Proof.aj ℝ q4 q665 q666)
                                                                                   let q668 := RankCircuits.Cash.Proof.node q665 q666
                                                                                   have q669 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q667 (@RankCircuits.Cash.Proof.aj ℝ q4 q576 q668)
                                                                                   let q670 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 12, 6⟩ q363) q660
                                                                                   have q671 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q576 q668) (RankCircuits.Cash.Proof.node q592 q670)
                                                                                   have q672 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q669 (@RankCircuits.Cash.Proof.aj ℝ q4 q592 q670) q671
                                                                                   have q674 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨24, 0, 6⟩) (⟨0, 24, 6⟩) rfl
                                                                                   have q675 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q202 (⟨384, 0, 6⟩) (⟨0, 384, 6⟩) rfl
                                                                                   have q676 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q319 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                   have q677 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q676 q113
                                                                                   have q678 := @RankCircuits.Cash.Proof.both ℝ _ q453 q451 q511 q663 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q675 q677 q113
                                                                                   have q679 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨0, 24, 6⟩) (⟨24, 0, 6⟩) rfl
                                                                                   have q680 := @RankCircuits.Cash.Proof.left1 ℝ _ q356 q456 q577 RankCircuits.Cash.Proof.z q356 q679 (@RankCircuits.Cash.Proof.azr ℝ q4 q356)
                                                                                   have q681 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q438 (⟨96, 0, 6⟩) (⟨0, 96, 6⟩) rfl
                                                                                   have q682 := @RankCircuits.Cash.Proof.both ℝ _ q457 q445 q577 q659 q356 RankCircuits.Cash.Proof.z q356 q680 q681 (@RankCircuits.Cash.Proof.azr ℝ q4 q356)
                                                                                   have q683 := @RankCircuits.Cash.Proof.both ℝ _ q455 q482 q665 q666 RankCircuits.Cash.Proof.z q356 q356 q678 q682 (@RankCircuits.Cash.Proof.azl ℝ q4 q356)
                                                                                   have q684 := @RankCircuits.Cash.Proof.both ℝ _ q63 q484 q576 q668 RankCircuits.Cash.Proof.z q356 q356 q674 q683 (@RankCircuits.Cash.Proof.azl ℝ q4 q356)
                                                                                   have q685 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q435 (⟨0, 192, 6⟩) (⟨192, 0, 6⟩) rfl
                                                                                   have q686 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q213 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                   have q687 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 32, 6⟩) (⟨32, 0, 6⟩) rfl
                                                                                   have q688 := @RankCircuits.Cash.Proof.both ℝ _ q224 q487 q555 q588 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q686 q687 q113
                                                                                   have q689 := @RankCircuits.Cash.Proof.both ℝ _ q446 q489 q512 q590 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q685 q688 q113
                                                                                   have q690 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q406 (⟨0, 48, 6⟩) (⟨48, 0, 6⟩) rfl
                                                                                   have q691 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q363 (⟨12, 0, 6⟩) (⟨0, 12, 6⟩) rfl
                                                                                   have q692 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q691 (@RankCircuits.Cash.Proof.azl ℝ q4 q140)
                                                                                   have q693 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q692 q690 (@RankCircuits.Cash.Proof.azr ℝ q4 q140)
                                                                                   have q694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q689 q693 (@RankCircuits.Cash.Proof.azl ℝ q4 q140)
                                                                                   have q695 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q684 q694 (@RankCircuits.Cash.Proof.aj ℝ q4 q356 q140)
                                                                                   have q697 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q345 q143 q113
                                                                                   have q699 := fun (q1 : ¬marker p ≤ q2) => have q120 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (marker p) rfl
                                                                                     (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q121 := (RankCircuits.Cash.Proof.certify _ _ _ _ q119 q120 :);
                                                                                     have q126 := (RankCircuits.Cash.L.negD _ _ 5 q125 (RankCircuits.Cash.L.packD _ _ q121) :); have q134 := (fun (q102 : RankCircuits.Cash.L.D q105 6) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q106 q107 q131 (@RankCircuits.Cash.Proof.azr ℝ q4 q132) _ 1 5 _ q102 (RankCircuits.Cash.L.packD _ _ q108)
                                                                                     (RankCircuits.Cash.L.negD _ _ 6 q129 q126) (@RankCircuits.Cash.L.topD ℝ q4 q132) (@Eq.refl Bool true) :); have q149 := (fun
                                                                                     (q100 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q136 q137 q141 _ 5 _ 7 q100
                                                                                     (RankCircuits.Cash.L.packD _ _ q101) (RankCircuits.Cash.L.refute _ _ q134) q147 (@Eq.refl Bool true) :); have q153 := (fun
                                                                                     (q99 : RankCircuits.Cash.L.D q5 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14 q150 q151 _ _ 4 _ q99 (RankCircuits.Cash.L.refute _ _ q149)
                                                                                     (RankCircuits.Cash.L.packD _ _ q43) (@RankCircuits.Cash.L.topD ℝ q4 q12) (@Eq.refl Bool true) :); have q155 := (fun (q96 : RankCircuits.Cash.L.D q97 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ 5 _ q96 q98 (RankCircuits.Cash.L.refute _ _ q153) rfl :); have q157 := (fun
                                                                                     (q93 : RankCircuits.Cash.L.D q94 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ 5 _ q93 q95 (RankCircuits.Cash.L.refute _ _ q155) rfl :);
                                                                                     have q159 := (fun (q91 : RankCircuits.Cash.L.D q92 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ q91 (@RankCircuits.Cash.L.topD ℝ q4 q92)
                                                                                     (RankCircuits.Cash.L.refute _ _ q157) rfl :); have q161 := (fun (q89 : RankCircuits.Cash.L.D q90 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ q89 (@RankCircuits.Cash.L.topD ℝ q4 q74) (RankCircuits.Cash.L.refute _ _ q159) rfl :);
                                                                                     have q163 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q161) q162 :); have q165 := (fun (q88 : RankCircuits.Cash.L.D q67 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ q88 (@RankCircuits.Cash.L.topD ℝ q4 q67) q163 rfl :); have q167 := (fun
                                                                                     (q66 : RankCircuits.Cash.L.D q77 3) => RankCircuits.Cash.L.orClash _ _ _ _ q87 (RankCircuits.Cash.L.refute _ _ q165) q66 :);
                                                                                     have q168 := (@RankCircuits.Cash.L.unpackD ℝ q4 q77 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q167) :);
                                                                                     have q196 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q168 q177)
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q185 q190) q195 :); have q197 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q60 q65) q196 (@RankCircuits.Cash.Proof.right0 ℝ _ q193 q176 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ q63 q64 q172 q189 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q63 q172) (@RankCircuits.Cash.Proof.ajs ℝ _ q64 q189)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q176)) :); have q259 := (fun (q257 : RankCircuits.Cash.L.D q70 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ q257 (@RankCircuits.Cash.L.topD ℝ q4 q74) (RankCircuits.Cash.L.refute _ _ q165) rfl :);
                                                                                     have q261 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q259) q260 :); have q263 := (fun (q256 : RankCircuits.Cash.L.D q178 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ q256 (@RankCircuits.Cash.L.topD ℝ q4 q178) q261 rfl :); have q265 := (fun
                                                                                     (q255 : RankCircuits.Cash.L.D q198 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ q255 (@RankCircuits.Cash.L.topD ℝ q4 q74)
                                                                                     (RankCircuits.Cash.L.refute _ _ q263) rfl :); have q267 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q265) q266 :);
                                                                                     have q269 := (fun (q252 : RankCircuits.Cash.L.D q253 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q254 _ _ _ q267 q267 q252 rfl :); have q271 := (fun
                                                                                     (q249 : RankCircuits.Cash.L.D q250 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q251 _ _ _ (RankCircuits.Cash.L.refute _ _ q269)
                                                                                     (RankCircuits.Cash.L.refute _ _ q269) q249 rfl :); have q273 := (fun (q246 : RankCircuits.Cash.L.D q247 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q248 _ _ _ (RankCircuits.Cash.L.refute _ _ q271) (RankCircuits.Cash.L.refute _ _ q271) q246 rfl :);
                                                                                     have q276 := (fun (q274 : RankCircuits.Cash.L.D q74 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ q274
                                                                                     (@RankCircuits.Cash.L.topD ℝ q4 q74) q267 rfl :); have q278 := (fun (q243 : RankCircuits.Cash.L.D q47 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q245 _ _ _ (RankCircuits.Cash.L.refute _ _ q273) (RankCircuits.Cash.L.refute _ _ q276) q243 rfl :);
                                                                                     have q280 := (fun (q242 : RankCircuits.Cash.L.D q49 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _ (RankCircuits.Cash.L.refute _ _ q278)
                                                                                     (RankCircuits.Cash.L.refute _ _ q278) q242 rfl :); have q282 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q280) q281 :);
                                                                                     have q284 := (fun (q238 : RankCircuits.Cash.L.D q239 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q241 _ _ _ q282
                                                                                     (RankCircuits.Cash.L.refute _ _ q276) q238 rfl :); have q286 := (fun (q234 : RankCircuits.Cash.L.D q235 4) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q237 _ _ _ (RankCircuits.Cash.L.refute _ _ q284) (RankCircuits.Cash.L.refute _ _ q284) q234 rfl :);
                                                                                     have q288 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q286) q287 :); have q290 := (fun (q231 : RankCircuits.Cash.L.D q228 6) =>
                                                                                     RankCircuits.Cash.L.Product.conflict _ _ _ q233 _ _ _ q288 q288 q231 rfl :); have q309 := (fun (q227 : RankCircuits.Cash.L.D q135 6) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q229 q136 q230 q303 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q290) q227
                                                                                     (RankCircuits.Cash.L.packD _ _ q300) q307 (@Eq.refl Bool true) :); have q311 := (fun (q226 : RankCircuits.Cash.L.D q146 5) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q136 q137 q141 _ _ _ 6 (@RankCircuits.Cash.L.topD ℝ q4 q9) (RankCircuits.Cash.L.refute _ _ q309)
                                                                                     (RankCircuits.Cash.L.refute _ _ q134) (@RankCircuits.Cash.L.negD ℝ _ q146 _ 5 q144 q226) rfl :); have q312 := (RankCircuits.Cash.L.negD _ _ _ q144
                                                                                     (RankCircuits.Cash.L.refute _ _ q311) :); have q314 := (@RankCircuits.Cash.L.unpackD ℝ q4
                                                                                     (RankCircuits.Cash.Proof.node q313 q140) RankCircuits.Cash.Proof.Kind.gt q312 :); have q337 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q314
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q331 q336) (@RankCircuits.Cash.Proof.left0 ℝ _ q313 q140 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.right1 ℝ _ q334 q335 q313 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q313 q335) (@RankCircuits.Cash.Proof.aj ℝ _ q334 _))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q140)) :); have q338 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q220 q225) q337 (@RankCircuits.Cash.Proof.both ℝ _ q223 q224 _ q140 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.right1 ℝ _ q334 _ q223 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q223 _) (@RankCircuits.Cash.Proof.aj ℝ _ q334 _))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q224 q140) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q339 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q206 q210) q338
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q334 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q334 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q224 q140 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q224)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q140)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q394 := (fun (q380 : RankCircuits.Cash.L.D q382 3) =>
                                                                                     RankCircuits.Cash.L.orClash _ _ _ _ q387 (RankCircuits.Cash.L.refute _ _ q263) (RankCircuits.Cash.L.negD _ _ _ q392 q380) :);
                                                                                     have q395 := (@RankCircuits.Cash.L.unpackD ℝ q4 q382 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q394) :); have q415 := (fun
                                                                                     (q404 : RankCircuits.Cash.L.D q407 3) => RankCircuits.Cash.L.orClash _ _ _ _ q413 (RankCircuits.Cash.L.refute _ _ q278) q404 :);
                                                                                     have q416 := (@RankCircuits.Cash.L.unpackD ℝ q4 q407 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q415) :);
                                                                                     have q432 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q395 q403)
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q416 q424) q431 :); have q448 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q432
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q442 q447) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q445 q446 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q399 q425 q445 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q425 q445) (@RankCircuits.Cash.Proof.aj ℝ _ q399 _))
                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ q428 q422 q446 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q428 q446) (@RankCircuits.Cash.Proof.aj ℝ _ _ q422))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q449 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q379 q448
                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q342 _ q399 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q342 q399)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q422 _ _ _
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q422) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q474 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q339 q449 q473 :);
                                                                                     have q494 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q197 q474 q493 :); have q527 := (fun
                                                                                     (q514 : RankCircuits.Cash.L.D q516 3) => RankCircuits.Cash.L.orClash _ _ _ _ q522 (RankCircuits.Cash.L.refute _ _ q159)
                                                                                     (RankCircuits.Cash.L.negD _ _ _ q525 q514) :); have q528 := (@RankCircuits.Cash.L.unpackD ℝ q4 q516 RankCircuits.Cash.Proof.Kind.eq
                                                                                     (RankCircuits.Cash.L.refute _ _ q527) :); have q537 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q508 q513)
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q528 q536) (@RankCircuits.Cash.Proof.both ℝ _ q511 q512 q533 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q511 q533)
                                                                                     (@RankCircuits.Cash.Proof.right0 ℝ _ q534 _ q512 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q512 q534) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q571 := (fun (q557 : RankCircuits.Cash.L.D q560 3) => RankCircuits.Cash.L.orClash _ _ _ _ q565
                                                                                     (RankCircuits.Cash.L.refute _ _ q284) (RankCircuits.Cash.L.negD _ _ _ q569 q557) :);
                                                                                     have q572 := (@RankCircuits.Cash.L.unpackD ℝ q4 q560 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q571) :);
                                                                                     have q581 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q551 q556) (RankCircuits.Cash.Proof.heqMul _ _ _ q572 q580)
                                                                                     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q554 q555 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q555 _)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q554 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q595 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q537 q581 q594 :);
                                                                                     have q627 := (@RankCircuits.Cash.L.weaken ℝ _ q135 1 3 rfl (RankCircuits.Cash.L.refute _ _ q309) :); have q629 := (fun (q623 : @Eq ℝ (Nat.cast q2) 0) =>
                                                                                     have q625 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q624 q623 :);
                                                                                     have q626 := (@RankCircuits.Cash.L.packD ℝ _ q104 RankCircuits.Cash.Proof.Kind.eq q625 :); have q628 := (RankCircuits.Cash.L.intersect _ 4 3 q626
                                                                                     (RankCircuits.Cash.L.negD _ _ _ q112 q627) :); (RankCircuits.Cash.L.botD _ q628 :) :); have q635 := (fun (q622 : RankCircuits.Cash.L.D
                                                                                     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q104) 1) => have q633 := (fun (q630 : @LE.le ℝ _ 1
                                                                                     (Nat.cast q2)) => have q631 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q135 _ _ q109 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q111)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ q135 _)) q630 :); have q632 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q631)
                                                                                     (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q621 q622) :); (RankCircuits.Cash.L.botD _ q632 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap q2) q629 q633 :) :);
                                                                                     have q636 := (RankCircuits.Cash.L.negD _ _ _ q621 (RankCircuits.Cash.L.refute _ _ q635) :); have q638 := (fun (q619 : RankCircuits.Cash.L.D q145 2) =>
                                                                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q136 q107 q620 (@RankCircuits.Cash.Proof.azr ℝ q4 q145) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q135)
                                                                                     (RankCircuits.Cash.L.packD _ _ q108) q636 q619 rfl :); have q639 := (@RankCircuits.Cash.L.unpackD ℝ q4 q145 RankCircuits.Cash.Proof.Kind.ge
                                                                                     (RankCircuits.Cash.L.refute _ _ q638) :); have q642 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q639 q640 q641 :);
                                                                                     have q643 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q618 q642
                                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q145 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q138 _ _ _ (@Eq.refl Bool true))
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ q145 _)) :); have q662 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q643
                                                                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q656 q661) (@RankCircuits.Cash.Proof.both ℝ _ q145 _ q659 q660 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q145 q659)
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q660) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                     have q673 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q595 q662 q672 :);
                                                                                     have q696 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q494 q673 q695 :);
                                                                                     have q698 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q696 q697 :); (RankCircuits.Cash.Proof.hfalse q698 :)
                                                                                   exact Classical.byContradiction q699)
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                   have q3 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (spec p))
                                                                                   have q5 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q4 (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                   have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (spec p)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q8 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                   have q9 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6 q7 q8
                                                                                   have q10 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (spec p)) RankCircuits.Cash.Proof.eps) _ _ q5 q9
                                                                                   have q11 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                   have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q10 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q7 q11)
                                                                                   have q15 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                                                   have q17 := fun (q1 : ¬spec p ≤ spec p) => have q13 := (@RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) (spec p) (spec p) rfl
                                                                                     (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q14 := (RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q12 q13) :);
                                                                                     have q16 := (RankCircuits.Cash.L.intersect _ 6 1 (RankCircuits.Cash.L.negD _ _ 5 q3 q14) (RankCircuits.Cash.L.packD _ _ q15) :);
                                                                                     (RankCircuits.Cash.L.botD _ q16 :)
                                                                                   exact Classical.byContradiction q17))
set_option maxHeartbeats 4000000 in
theorem full_mark {i} (hi : i ≠ fog) : p.full i ≤ p.marker := by
  cases i; · simp only [full]; (set_option backward.isDefEq.respectTransparency false in
                                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                                let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                                let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                have q8 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q5
                                have q9 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q11 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q3 q5)
                                have q12 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (w p))
                                have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q17 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) q17
                                have q21 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (marker p)
                                have q22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                  (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q21
                                let q24 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (marker p)) 1 RankCircuits.Cash.Proof.eps
                                let q25 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                have q26 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (marker p))
                                have q27 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q26 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q30 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                have q31 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q29 q30
                                have q32 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (marker p)) RankCircuits.Cash.Proof.eps) _ _ q27 q31
                                have q33 := @RankCircuits.Cash.Proof.ajs ℝ q3 q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                have q34 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q5) q25
                                have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 q32 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q33 q34)
                                have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q5 _ _ _ _ _ q10 q16 q30) q38 q30
                                have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q40 q30
                                have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q29 q30
                                let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                have q47 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q46
                                have q48 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.azr ℝ q3 q5)
                                let q49 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
                                have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q51 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                                have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q53 q30
                                let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                let q57 := RankCircuits.Cash.Proof.node q55 q56
                                have q58 := RankCircuits.Cash.L.negD _ _ _ q54 (@RankCircuits.Cash.L.topD ℝ q3 q57)
                                let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)
                                let q76 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q75) 1 RankCircuits.Cash.Proof.eps
                                let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)
                                let q79 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q78) 1 RankCircuits.Cash.Proof.eps
                                let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                                let q81 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q80) 1 RankCircuits.Cash.Proof.eps
                                let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81
                                let q83 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79)) q82
                                have q84 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q78
                                have q85 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q80
                                have q86 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q75
                                have q87 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                have q88 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q87
                                have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81
                                have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q94 := @RankCircuits.Cash.Proof.left1 ℝ _ q77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79) q90 RankCircuits.Cash.Proof.z q77 q93 (@RankCircuits.Cash.Proof.azr ℝ q3 q77)
                                have q95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q92 (@RankCircuits.Cash.Proof.azr ℝ q3 q77)
                                have q96 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q84 q85 q86 q89 (@RankCircuits.Cash.Proof.aj ℝ q3 q90 q91) q95
                                have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q87) rfl
                                let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)
                                have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q87) rfl
                                let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
                                have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 6 q87) rfl
                                have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q87) rfl
                                have q107 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q106)
                                let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 12 RankCircuits.Cash.Proof.eps)
                                have q110 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 12 12 q87
                                have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                have q112 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q105)
                                let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 24 RankCircuits.Cash.Proof.eps)
                                have q115 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 24 1 q87
                                have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 25 RankCircuits.Cash.Proof.eps)
                                have q119 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 25 25 q87
                                have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 50 RankCircuits.Cash.Proof.eps)
                                have q123 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 50 50 q87
                                have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                have q125 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q120)
                                let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 100 RankCircuits.Cash.Proof.eps)
                                have q128 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q127
                                have q129 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p))
                                have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q87) rfl
                                have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q130
                                have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q87) rfl
                                have q133 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q131 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q132
                                have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q106
                                have q135 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q134 q105
                                have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q111
                                have q137 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q116
                                have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q120
                                have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q124
                                have q140 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q139 (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) (@RankCircuits.Cash.Proof.aj ℝ _ q127 _)
                                have q141 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q140 (cast_w p)
                                have q150 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q111)
                                let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)
                                let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)
                                have q165 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q130)
                                have q173 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q99)
                                have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q76) (@Eq.refl Bool true)
                                have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q79) (@Eq.refl Bool true)
                                let q183 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q76
                                let q184 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q79
                                have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ q3 q183 q184)
                                have q186 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q183 q184) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q81)
                                have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q180 q186
                                have q188 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                have q189 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q118
                                have q190 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q122
                                let q191 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
                                have q192 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q191 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q191 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q194 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q122) 1 RankCircuits.Cash.Proof.eps
                                let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194
                                have q196 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.azl ℝ q3 q195)
                                have q197 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q189 q190 q120 q192 q196
                                have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q199 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q193 q198 q30
                                have q200 := RankCircuits.Cash.L.negD _ _ 4 q199 (RankCircuits.Cash.L.packD _ _ q197)
                                have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q191) (@Eq.refl Bool true)
                                have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q191
                                let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q194
                                have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@RankCircuits.Cash.Proof.aj ℝ q3 q203 q204)
                                have q206 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q205 q200
                                have q207 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q203 q204) RankCircuits.Cash.Proof.Kind.eq q206
                                have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24, 0, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q191) rfl
                                have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨24, 0, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q194
                                have q211 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q191) q210
                                have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 q211
                                let q214 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q114) 1 RankCircuits.Cash.Proof.eps
                                let q215 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q203 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214)) q82
                                have q216 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q114
                                let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214
                                have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q219 := @RankCircuits.Cash.Proof.left1 ℝ _ q203 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214) q217 RankCircuits.Cash.Proof.z q203 q218 (@RankCircuits.Cash.Proof.azr ℝ q3 q203)
                                have q220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q92 (@RankCircuits.Cash.Proof.azr ℝ q3 q203)
                                have q221 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q216 q85 q189 q116 (@RankCircuits.Cash.Proof.aj ℝ q3 q217 q91) q220
                                have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q191) rfl
                                have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 24, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q214) (@Eq.refl Bool true)
                                let q228 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q191
                                let q229 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q214
                                have q230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@RankCircuits.Cash.Proof.aj ℝ q3 q228 q229)
                                let q231 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q81
                                have q232 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q228 q229) q231
                                have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q225 q232
                                have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q191 (⟨24, 0, 0⟩) (⟨0, 24, 0⟩) rfl
                                have q235 := @RankCircuits.Cash.Proof.right0 ℝ _ q228 q229 (RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q191) RankCircuits.Cash.Proof.z q229 q234 (@RankCircuits.Cash.Proof.azl ℝ q3 q229)
                                have q236 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.aj ℝ q3 q229 q210)
                                have q237 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q229 q210) q231
                                have q238 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q236 q237
                                have q240 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨0, 40, 0⟩) (⟨24, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                let q241 := RankCircuits.Cash.Proof.node q183 q229
                                let q242 := RankCircuits.Cash.Proof.node q210 q184
                                have q243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q183 q229) (@RankCircuits.Cash.Proof.ajs ℝ q3 q184 q210) (@RankCircuits.Cash.Proof.aj ℝ q3 q241 q242)
                                let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q81
                                have q245 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q241 q242) q244
                                have q246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q243 q240 q245
                                let q249 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q158) 1 RankCircuits.Cash.Proof.eps
                                let q250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249
                                let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                let q252 := RankCircuits.Cash.Proof.node q250 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251) q91)
                                have q253 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q158
                                have q254 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q160
                                have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                                have q257 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.azr ℝ q3 q256)
                                have q258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q255 q257 (@RankCircuits.Cash.Proof.azl ℝ q3 q256)
                                have q259 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q253 q85 q254 q132 (@RankCircuits.Cash.Proof.aj ℝ q3 q250 q91) q258
                                have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q263 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251) q91 q256 q82 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q261 q262 q30
                                have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q260 q263 q30
                                have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) (@Eq.refl Bool true)
                                have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) (@Eq.refl Bool true)
                                have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                let q271 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q251
                                let q272 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q81
                                have q273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q270 (@RankCircuits.Cash.Proof.aj ℝ q3 q271 q272)
                                let q274 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q249
                                have q275 := @RankCircuits.Cash.Proof.aj ℝ q3 q274 (RankCircuits.Cash.Proof.node q271 q272)
                                have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q273 q275
                                let q279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 120 RankCircuits.Cash.Proof.eps)
                                have q280 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q279
                                have q281 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.azr ℝ q3 q279)
                                have q283 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 60 60 q87
                                have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q283 rfl
                                let q286 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 60 RankCircuits.Cash.Proof.eps)
                                have q287 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 30 q87
                                have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
                                let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)
                                have q291 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q87
                                have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q291 rfl
                                have q295 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q292)
                                have q301 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q102
                                have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q301 q99
                                have q303 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q89
                                have q304 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q303 q292
                                have q305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q304 q288
                                have q306 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q305 q284
                                have q307 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q306 (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q29) (@RankCircuits.Cash.Proof.aj ℝ q3 q279 q25)
                                have q308 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q307 (cast_marker p)
                                let q309 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q279) 1 RankCircuits.Cash.Proof.eps
                                have q310 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q309)
                                have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q309 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q312 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q311 q30
                                let q313 := RankCircuits.Cash.Proof.node q55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q309)
                                have q314 := RankCircuits.Cash.L.negD _ _ _ q312 (@RankCircuits.Cash.L.topD ℝ q3 q313)
                                have q321 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl
                                have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q49) rfl
                                have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                                have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q322 q323 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q326 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q194 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q194 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q328 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q127) 1 RankCircuits.Cash.Proof.eps
                                let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q328
                                have q330 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q327 (@RankCircuits.Cash.Proof.azl ℝ q3 q329)
                                have q331 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q190 q128 q124 q326 q330
                                have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q328 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q327 q332 q30
                                have q334 := RankCircuits.Cash.L.negD _ _ 4 q333 (RankCircuits.Cash.L.packD _ _ q331)
                                have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q328) rfl
                                have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q336 (@RankCircuits.Cash.Proof.aj ℝ _ q195 _)
                                have q338 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q337 q334
                                have q339 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q195 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q328)) RankCircuits.Cash.Proof.Kind.eq q338
                                have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q194) rfl
                                have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨12, 0, 0⟩) (⟨0, 6, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q328) rfl
                                have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                let q344 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ q49
                                let q345 := RankCircuits.Cash.Proof.node q344 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q194)
                                let q346 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ q328
                                let q347 := RankCircuits.Cash.Proof.node q271 q346
                                have q348 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q271 q346) (@RankCircuits.Cash.Proof.aj ℝ q3 q347 q272)
                                let q349 := RankCircuits.Cash.Proof.node q347 q272
                                let q350 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q6
                                have q351 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q348 (@RankCircuits.Cash.Proof.aj ℝ q3 q349 q350)
                                have q352 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q274 q345) (RankCircuits.Cash.Proof.node q349 q350)
                                have q353 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q274 q345) q351 q352
                                have q355 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q290
                                have q356 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q76 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q358 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q290) 1 RankCircuits.Cash.Proof.eps
                                let q359 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q358
                                have q360 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.azl ℝ q3 q359)
                                have q361 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q86 q355 q292 q356 q360
                                have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q358 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q362 q30
                                have q364 := RankCircuits.Cash.L.negD _ _ 4 q363 (RankCircuits.Cash.L.packD _ _ q361)
                                have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q76) rfl
                                have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                let q367 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q358
                                have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q366 (@RankCircuits.Cash.Proof.aj ℝ q3 q77 q367)
                                have q369 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q368 q364
                                have q370 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q77 q367) RankCircuits.Cash.Proof.Kind.eq q369
                                have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q76) rfl
                                have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                let q373 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q358
                                have q374 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q76) q373
                                have q375 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q372 q374
                                have q376 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q109
                                let q377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
                                have q378 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q380 := @RankCircuits.Cash.Proof.left1 ℝ _ q217 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q377) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q377) RankCircuits.Cash.Proof.z q217 q379
                                  (@RankCircuits.Cash.Proof.azr ℝ q3 q217)
                                have q381 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q376 q216 q111 q378 q380
                                have q382 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q381)
                                have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 24, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q214) rfl
                                have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 24, 0⟩) (⟨48, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q377) (@Eq.refl Bool true)
                                let q385 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q214
                                have q386 := @RankCircuits.Cash.Proof.aj ℝ q3 q385 (RankCircuits.Cash.Proof.leaf ⟨48, 0, 0⟩ q377)
                                have q387 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q383 q384 q386
                                have q388 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q101
                                let q389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q101) 1 RankCircuits.Cash.Proof.eps
                                have q390 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q389 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q389 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q392 := @RankCircuits.Cash.Proof.left1 ℝ _ q90 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q389) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q389) RankCircuits.Cash.Proof.z q90 q391
                                  (@RankCircuits.Cash.Proof.azr ℝ q3 q90)
                                have q393 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q388 q84 q99 q390 q392
                                have q394 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q393)
                                have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q79) rfl
                                have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40, 0, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q389) (@Eq.refl Bool true)
                                let q397 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q79
                                let q398 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q389
                                have q399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q395 q396 (@RankCircuits.Cash.Proof.aj ℝ q3 q397 q398)
                                have q400 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q382 q387) (RankCircuits.Cash.Proof.heqMul _ _ _ q394 q399) (@RankCircuits.Cash.Proof.right0 ℝ _ q397 q398 _ _ _
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ q385 _ q397 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q397) (@RankCircuits.Cash.Proof.aj ℝ _ q385 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q398))
                                have q401 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q104
                                let q402 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q104) 1 RankCircuits.Cash.Proof.eps
                                have q403 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q402 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q405 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377)
                                have q406 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q404 q405
                                have q407 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q401 q376 q105 q403 q406
                                have q408 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q407)
                                have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 48, 0⟩) (⟨0, 48, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q377) rfl
                                have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 48, 0⟩) (⟨96, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) (@Eq.refl Bool true)
                                let q411 := RankCircuits.Cash.Proof.leaf ⟨96, 0, 0⟩ q402
                                have q412 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 48, 0⟩ q377) q411
                                have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q409 q410 q412
                                have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q377 (⟨48, 0, 0⟩) (⟨0, 48, 0⟩) rfl
                                have q415 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨48, 0, 0⟩ q377) q397 (RankCircuits.Cash.Proof.leaf ⟨0, 48, 0⟩ q377) RankCircuits.Cash.Proof.z q397 q414
                                  (@RankCircuits.Cash.Proof.azl ℝ q3 q397)
                                have q416 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q415 (@RankCircuits.Cash.Proof.aj ℝ q3 q397 q411)
                                let q417 := RankCircuits.Cash.Proof.node q397 q411
                                have q418 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q416 (@RankCircuits.Cash.Proof.aj ℝ q3 q385 q417)
                                have q419 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q385 q417) q398
                                have q420 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q418 q419
                                have q421 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q400 (RankCircuits.Cash.Proof.heqMul _ _ _ q408 q413) q420
                                have q422 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q370 q375) q421 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q398 _ _ _
                                  (@RankCircuits.Cash.Proof.both ℝ _ _ q373 q385 q417 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q385) (@RankCircuits.Cash.Proof.aj ℝ _ q373 q417) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ q398))
                                have q424 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q194 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                                have q425 := @RankCircuits.Cash.Proof.right1 ℝ _ q344 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q194) q210 RankCircuits.Cash.Proof.z q344 q424 (@RankCircuits.Cash.Proof.azr ℝ q3 q344)
                                have q426 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q425 (@RankCircuits.Cash.Proof.aj ℝ q3 q274 q344)
                                have q427 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q79 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                have q428 := @RankCircuits.Cash.Proof.right0 ℝ _ q397 q411 q184 RankCircuits.Cash.Proof.z q411 q427 (@RankCircuits.Cash.Proof.azl ℝ q3 q411)
                                let q429 := RankCircuits.Cash.Proof.node q373 q411
                                have q430 := @RankCircuits.Cash.Proof.right1 ℝ _ q373 q417 q184 q411 q429 q428 (@RankCircuits.Cash.Proof.aj ℝ q3 q373 q411)
                                let q431 := RankCircuits.Cash.Proof.node q274 q344
                                have q432 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q426 q430 (@RankCircuits.Cash.Proof.aj ℝ q3 q431 q429)
                                have q433 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                have q434 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q214 (⟨24, 0, 0⟩) (⟨0, 24, 0⟩) rfl
                                have q435 := @RankCircuits.Cash.Proof.both ℝ _ q183 q229 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q76) q385 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q433 q434 q30
                                let q436 := RankCircuits.Cash.Proof.node q431 q429
                                have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q435 q432 (@RankCircuits.Cash.Proof.azl ℝ q3 q436)
                                have q438 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (⟨16, 0, 0⟩) rfl
                                let q439 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q81
                                have q440 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q438 (@RankCircuits.Cash.Proof.aj ℝ q3 q347 q439)
                                let q441 := RankCircuits.Cash.Proof.node q347 q439
                                let q442 := RankCircuits.Cash.Proof.node q350 q398
                                have q443 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q440 (@RankCircuits.Cash.Proof.aj ℝ q3 q441 q442)
                                have q444 := @RankCircuits.Cash.Proof.aj ℝ q3 q436 (RankCircuits.Cash.Proof.node q441 q442)
                                have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q437 q443 q444
                                have q447 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q251 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q449 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q402
                                have q450 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q448 (@RankCircuits.Cash.Proof.azr ℝ q3 q449)
                                have q451 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q254 q401 q106 q447 q450
                                have q452 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q451)
                                have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) rfl
                                have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
                                let q455 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q251
                                have q456 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q402) q455
                                have q457 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q453 q454 q456
                                let q459 := RankCircuits.Cash.Proof.node q329 q56
                                have q460 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.azr ℝ q3 q329)
                                have q462 := fun (q458 : RankCircuits.Cash.L.D q459 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q128 q8 (@RankCircuits.Cash.Proof.left1 ℝ _ q127 _ q5 _ q127 q40
                                  (@RankCircuits.Cash.Proof.azr ℝ _ q127)) q460 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q3 q127) (@RankCircuits.Cash.L.topD ℝ q3 q5) (RankCircuits.Cash.L.packD _ _ q141) q458 rfl
                                have q463 := @RankCircuits.Cash.L.unpackD ℝ q3 q459 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q462)
                                have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q328) rfl
                                have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                                have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q464 q465 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q467 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q452 q457) (RankCircuits.Cash.Proof.heqMul _ _ _ q463 q466) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q455 _ _ _
                                  (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q455 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q455 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q468 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q469 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q470 := @RankCircuits.Cash.Proof.left1 ℝ _ q250 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q81) RankCircuits.Cash.Proof.z q250 q469
                                  (@RankCircuits.Cash.Proof.azr ℝ q3 q250)
                                have q471 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q85 q253 q130 q468 q470
                                have q472 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q471)
                                have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) rfl
                                have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                let q475 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q249
                                have q476 := @RankCircuits.Cash.Proof.aj ℝ q3 q475 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q81)
                                have q477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q473 q474 q476
                                have q478 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q467 (RankCircuits.Cash.Proof.heqMul _ _ _ q472 q477) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q475 _ _ _ _
                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ q475) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q479 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q286
                                have q480 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q358 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q358 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q482 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q286) 1 RankCircuits.Cash.Proof.eps
                                let q483 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q482
                                have q484 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q481 (@RankCircuits.Cash.Proof.azl ℝ q3 q483)
                                have q485 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q355 q479 q288 q480 q484
                                have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q482 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q481 q486 q30
                                have q488 := RankCircuits.Cash.L.negD _ _ 4 q487 (RankCircuits.Cash.L.packD _ _ q485)
                                have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                have q491 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q489 q490 (@RankCircuits.Cash.Proof.aj ℝ _ q359 _)
                                have q492 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q491 q488
                                have q493 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q359 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q482)) RankCircuits.Cash.Proof.Kind.eq q492
                                have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q358) rfl
                                have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q494 q495 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q497 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q482 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q482 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q499 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q498 q310
                                have q500 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q479 q280 q284 q497 q499
                                have q501 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q309 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q498 q501 q30
                                have q503 := RankCircuits.Cash.L.negD _ _ 4 q502 (RankCircuits.Cash.L.packD _ _ q500)
                                have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q309) rfl
                                have q506 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q504 q505 (@RankCircuits.Cash.Proof.aj ℝ _ q483 _)
                                have q507 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q188 q506 q503
                                have q508 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q483 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q309)) RankCircuits.Cash.Proof.Kind.eq q507
                                have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q482) rfl
                                have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q309) rfl
                                have q511 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q509 q510 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q512 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q493 q496) (RankCircuits.Cash.Proof.heqMul _ _ _ q508 q511) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q482 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                have q515 := fun (q513 : RankCircuits.Cash.L.D q313 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q280 q47 q281 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q50 q310) _ _ 4 3
                                  (@RankCircuits.Cash.L.topD ℝ q3 q279) (@RankCircuits.Cash.L.topD ℝ q3 q46) (RankCircuits.Cash.L.packD _ _ q308) (@RankCircuits.Cash.L.negD ℝ _ q313 _ 3 q312 q513) rfl
                                have q516 := @RankCircuits.Cash.L.unpackD ℝ q3 q313 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q515)
                                have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q49) rfl
                                have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q309) rfl
                                have q519 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q517 q518 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                have q520 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q512 (RankCircuits.Cash.Proof.heqMul _ _ _ q516 q519) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q309 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                let q522 := RankCircuits.Cash.Proof.node q449 (RankCircuits.Cash.Proof.node q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389))
                                have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q524 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q389)
                                have q525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q523 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q92 q524) q524
                                have q526 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q401 q85 q388 q102 (@RankCircuits.Cash.Proof.aj ℝ q3 q449 q91) q525
                                have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q528 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q529 := @RankCircuits.Cash.Proof.both ℝ _ q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389) q82 (RankCircuits.Cash.Proof.leaf
                                  ⟨1, 0, 0⟩ q389) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q262 q528 q30
                                have q530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q527 q529 q30
                                have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) rfl
                                have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q81) rfl
                                have q536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q389) rfl
                                let q537 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q81
                                let q538 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ q389
                                have q539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q535 q536 (@RankCircuits.Cash.Proof.aj ℝ q3 q537 q538)
                                have q540 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q402) (RankCircuits.Cash.Proof.node q537 q538)
                                have q541 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q534 q539 q540
                                let q543 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q49
                                have q544 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q402 (⟨0, 16, 0⟩) (⟨0, 80, 0⟩) (⟨0, 96, 0⟩) rfl
                                let q545 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q358
                                let q546 := RankCircuits.Cash.Proof.leaf ⟨0, 96, 0⟩ q402
                                have q547 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q544 (@RankCircuits.Cash.Proof.aj ℝ q3 q545 q546)
                                let q548 := RankCircuits.Cash.Proof.node q475 q543
                                let q549 := RankCircuits.Cash.Proof.node q545 q546
                                have q550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q475 q543) q547 (@RankCircuits.Cash.Proof.aj ℝ q3 q548 q549)
                                have q551 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q81 (⟨64, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 16, 0⟩) rfl
                                let q552 := RankCircuits.Cash.Proof.node q455 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q328)
                                have q553 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q551 (@RankCircuits.Cash.Proof.aj ℝ q3 q552 q244)
                                let q554 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ q6
                                let q555 := RankCircuits.Cash.Proof.node q552 q244
                                let q556 := RankCircuits.Cash.Proof.node q554 q538
                                have q557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 (@RankCircuits.Cash.Proof.aj ℝ q3 q554 q538) (@RankCircuits.Cash.Proof.aj ℝ q3 q555 q556)
                                have q558 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q548 q549) (RankCircuits.Cash.Proof.node q555 q556)
                                have q559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q550 q557 q558
                                have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                have q562 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q49 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                have q563 := @RankCircuits.Cash.Proof.both ℝ _ q274 q344 q475 q543 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q561 q562 q30
                                have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q358 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                have q565 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨96, 0, 0⟩) (⟨0, 96, 0⟩) rfl
                                have q566 := @RankCircuits.Cash.Proof.both ℝ _ q373 q411 q545 q546 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q564 q565 q30
                                have q567 := @RankCircuits.Cash.Proof.both ℝ _ q431 q429 q548 q549 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q563 q566 q30
                                have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q81 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q328 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                have q571 := @RankCircuits.Cash.Proof.both ℝ _ q271 q346 q455 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q328) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q569 q570 q30
                                have q572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q571 q568 q30
                                have q573 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q6 (⟨5, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q389 (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) rfl
                                have q575 := @RankCircuits.Cash.Proof.both ℝ _ q350 q398 q554 q538 q56 RankCircuits.Cash.Proof.z q56 q573 q574 (@RankCircuits.Cash.Proof.azr ℝ q3 q56)
                                have q576 := @RankCircuits.Cash.Proof.both ℝ _ q441 q442 q555 q556 RankCircuits.Cash.Proof.z q56 q56 q572 q575 (@RankCircuits.Cash.Proof.azl ℝ q3 q56)
                                have q577 := @RankCircuits.Cash.Proof.both ℝ _ q436 (RankCircuits.Cash.Proof.node q441 q442) (RankCircuits.Cash.Proof.node q548 q549)
                                  (RankCircuits.Cash.Proof.node q555 q556) RankCircuits.Cash.Proof.z q56 q56 q567 q576 (@RankCircuits.Cash.Proof.azl ℝ q3 q56)
                                have q579 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q581 := fun (q1 : ¬w p ≤ marker p) => have q36 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) (marker p) (w p) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                  have q37 := (RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q35 q36) :); have q43 := (RankCircuits.Cash.L.negD _ _ 6 q42 (RankCircuits.Cash.L.negD _ _ 5 q39 q37) :); have q45 := (fun
                                  (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q5 q25) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q9
                                  (@RankCircuits.Cash.Proof.left0 ℝ _ _ q25 _ q5 _ q11 (@RankCircuits.Cash.Proof.aj ℝ _ q5 q25)) (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q23 (RankCircuits.Cash.L.packD _ _ q12) q43
                                  (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q60 := (fun (q20 : RankCircuits.Cash.L.D q5 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q47 q48 q51 _ 5 _ 7 q20
                                  (RankCircuits.Cash.L.packD _ _ q22) (RankCircuits.Cash.L.refute _ _ q45) q58 (@Eq.refl Bool true) :); have q61 := (@RankCircuits.Cash.L.weaken ℝ _ q5 1 3 rfl (RankCircuits.Cash.L.refute _ _ q60) :);
                                  have q63 := (fun (q14 : @Eq ℝ (Nat.cast (w p)) 0) => have q19 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q18 q14 :); have q62 := (RankCircuits.Cash.L.intersect _ 4 3
                                  (RankCircuits.Cash.L.packD _ _ q19) (RankCircuits.Cash.L.negD _ _ _ q16 q61) :); (RankCircuits.Cash.L.botD _ q62 :) :); have q69 := (fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node
                                  (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)) 1) => have q67 := (fun (q64 : @LE.le ℝ _ 1 (Nat.cast (w p))) =>
                                  have q65 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q5 _ _ q15 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                  (@RankCircuits.Cash.Proof.normOne ℝ q3) q28) q33) q64 :); have q66 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q65) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q41 q13) :);
                                  (RankCircuits.Cash.L.botD _ q66 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap (w p)) q63 q67 :) :); have q70 := (RankCircuits.Cash.L.negD _ _ _ q41 (RankCircuits.Cash.L.refute _ _ q69) :);
                                  have q72 := (fun (q2 : RankCircuits.Cash.L.D q7 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q9 q11 (@RankCircuits.Cash.Proof.azr ℝ q3 q7) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q3 q5)
                                  (RankCircuits.Cash.L.packD _ _ q12) q70 q2 rfl :); have q73 := (@RankCircuits.Cash.L.unpackD ℝ q3 q7 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q72) :); have q143 := (fun
                                  (q126 : RankCircuits.Cash.L.D q127 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q128 q8 (@RankCircuits.Cash.Proof.left1 ℝ _ q127 _ q5 _ q127 q40 (@RankCircuits.Cash.Proof.azr ℝ _ q127))
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ _ q56 q7 _ _ q53 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ 4 _ q126 (RankCircuits.Cash.L.refute _ _ q60) (RankCircuits.Cash.L.packD _ _ q141)
                                  (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q145 := (fun (q121 : RankCircuits.Cash.L.D q122 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q124 _ 5 _ q121 q125
                                  (RankCircuits.Cash.L.refute _ _ q143) rfl :); have q147 := (fun (q117 : RankCircuits.Cash.L.D q118 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ q117 (@RankCircuits.Cash.L.topD ℝ q3 q118)
                                  (RankCircuits.Cash.L.refute _ _ q145) rfl :); have q149 := (fun (q113 : RankCircuits.Cash.L.D q114 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q116 _ _ _ q113 (@RankCircuits.Cash.L.topD ℝ q3 q80)
                                  (RankCircuits.Cash.L.refute _ _ q147) rfl :); have q151 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q149) q150 :); have q153 := (fun (q108 : RankCircuits.Cash.L.D q109 6) =>
                                  RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ 5 _ q108 q112 q151 rfl :); have q155 := (fun (q103 : RankCircuits.Cash.L.D q104 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ 5 _ q103 q107
                                  (RankCircuits.Cash.L.refute _ _ q153) rfl :); have q162 := (fun (q159 : RankCircuits.Cash.L.D q160 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q106 _ _ _ q159 (@RankCircuits.Cash.L.topD ℝ q3 q160)
                                  (RankCircuits.Cash.L.refute _ _ q155) rfl :); have q164 := (fun (q157 : RankCircuits.Cash.L.D q158 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q132 _ _ _ q157 (@RankCircuits.Cash.L.topD ℝ q3 q80)
                                  (RankCircuits.Cash.L.refute _ _ q162) rfl :); have q166 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q164) q165 :); have q168 := (fun (q156 : RankCircuits.Cash.L.D q80 4) =>
                                  RankCircuits.Cash.L.Product.conflict _ _ _ q130 _ _ _ q156 (@RankCircuits.Cash.L.topD ℝ q3 q80) q166 rfl :); have q170 := (fun (q100 : RankCircuits.Cash.L.D q101 4) =>
                                  RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q155) (RankCircuits.Cash.L.refute _ _ q168) q100 rfl :); have q172 := (fun (q98 : RankCircuits.Cash.L.D q78 4) =>
                                  RankCircuits.Cash.L.Product.conflict _ _ _ q99 _ _ _ (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q170) q98 rfl :); have q174 := (RankCircuits.Cash.L.intersect _ _ 5
                                  (RankCircuits.Cash.L.refute _ _ q172) q173 :); have q176 := (fun (q97 : RankCircuits.Cash.L.D q75 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q89 _ _ _ q174
                                  (RankCircuits.Cash.L.refute _ _ q168) q97 rfl :); have q178 := (fun (q74 : RankCircuits.Cash.L.D q83 3) => RankCircuits.Cash.L.orClash _ _ _ _ q96 (RankCircuits.Cash.L.refute _ _ q176) q74 :);
                                  have q179 := (@RankCircuits.Cash.L.unpackD ℝ q3 q83 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q178) :); have q223 := (fun (q213 : RankCircuits.Cash.L.D q215 3) =>
                                  RankCircuits.Cash.L.orClash _ _ _ _ q221 (RankCircuits.Cash.L.refute _ _ q147) q213 :); have q224 := (@RankCircuits.Cash.L.unpackD ℝ q3 q215 RankCircuits.Cash.Proof.Kind.eq
                                  (RankCircuits.Cash.L.refute _ _ q223) :); have q239 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q207 q212) (RankCircuits.Cash.Proof.heqMul _ _ _ q224 q233) q238 :);
                                  have q247 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q179 q187) q239 q246 :); have q266 := (fun (q248 : RankCircuits.Cash.L.D q252 3) =>
                                  RankCircuits.Cash.L.orClash _ _ _ _ q259 (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.negD _ _ _ q264 q248) :);
                                  have q267 := (@RankCircuits.Cash.L.unpackD ℝ q3 q252 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q266) :); have q294 := (fun (q289 : RankCircuits.Cash.L.D q290 4) =>
                                  RankCircuits.Cash.L.Product.conflict _ _ _ q292 _ _ _ (RankCircuits.Cash.L.refute _ _ q176) (RankCircuits.Cash.L.refute _ _ q176) q289 rfl :); have q296 := (RankCircuits.Cash.L.intersect _ _ 5
                                  (RankCircuits.Cash.L.refute _ _ q294) q295 :); have q298 := (fun (q285 : RankCircuits.Cash.L.D q286 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q288 _ _ _ q296 q296 q285 rfl :); have q300 := (fun
                                  (q282 : RankCircuits.Cash.L.D q279 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q284 _ _ _ (RankCircuits.Cash.L.refute _ _ q298) (RankCircuits.Cash.L.refute _ _ q298) q282 rfl :); have q316 := (fun
                                  (q278 : RankCircuits.Cash.L.D q46 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q280 q47 q281 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q50 q310) _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q300) q278
                                  (RankCircuits.Cash.L.packD _ _ q308) q314 (@Eq.refl Bool true) :); have q318 := (fun (q277 : RankCircuits.Cash.L.D q57 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q47 q48 q51 _ _ _ 6
                                  (@RankCircuits.Cash.L.topD ℝ q3 q5) (RankCircuits.Cash.L.refute _ _ q316) (RankCircuits.Cash.L.refute _ _ q45) (@RankCircuits.Cash.L.negD ℝ _ q57 _ 5 q54 q277) rfl :);
                                  have q319 := (RankCircuits.Cash.L.negD _ _ _ q54 (RankCircuits.Cash.L.refute _ _ q318) :); have q320 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ q49) q7) RankCircuits.Cash.Proof.Kind.gt q319 :); have q325 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q320 q321 q324 :);
                                  have q343 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q325 (RankCircuits.Cash.Proof.heqMul _ _ _ q339 q342) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q354 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q267 q276) q343 q353 :); have q423 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q354 q422
                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q398 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ q349 q350 q398 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q350 q398) (@RankCircuits.Cash.Proof.aj ℝ _ q349 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                  have q446 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q247 q423 q445 :); have q532 := (fun (q521 : RankCircuits.Cash.L.D q522 3) =>
                                  RankCircuits.Cash.L.orClash _ _ _ _ q526 (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.negD _ _ _ q530 q521) :);
                                  have q533 := (@RankCircuits.Cash.L.unpackD ℝ q3 q522 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q532) :);
                                  have q542 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q520 (RankCircuits.Cash.Proof.heqMul _ _ _ q533 q541) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                  (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                  have q560 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q478 q542 q559 :);
                                  have q578 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q446 q560 q577 :);
                                  have q580 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q73 q578 q579 :); (RankCircuits.Cash.Proof.hfalse q580 :)
                                exact Classical.byContradiction q581)
  · simp only [full]; (set_option backward.isDefEq.respectTransparency false in
                       let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 100 RankCircuits.Cash.Proof.eps)
                       let q5 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                       let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                       let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                       let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                       let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                       let q10 := RankCircuits.Cash.Proof.node q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                       have q11 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q4
                       have q12 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q8
                       have q13 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p))
                       have q14 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q14) rfl
                       have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q15
                       have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q14) rfl
                       have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q17
                       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q14) rfl
                       have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 6 q14) rfl
                       have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                       have q23 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 12 12 q14
                       have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                       have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q24
                       have q26 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 24 1 q14
                       have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                       have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q27
                       have q29 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 25 25 q14
                       have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                       have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q30
                       have q32 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 50 50 q14
                       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                       have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q33
                       have q35 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (w p))
                       have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q37 := @RankCircuits.Cash.Proof.aj ℝ q3 q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                       have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q36) q37
                       have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q38 (cast_w p)
                       have q41 := fun (q2 : RankCircuits.Cash.L.D q10 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q12 (@RankCircuits.Cash.Proof.left1 ℝ _ q4 _ q8 _ q4 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl)
                         (@RankCircuits.Cash.Proof.azr ℝ _ q4)) (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q6)) _ _ 4 _
                         (@RankCircuits.Cash.L.topD ℝ q3 q4) (@RankCircuits.Cash.L.topD ℝ q3 q8) (RankCircuits.Cash.L.packD _ _ q39) q2 rfl
                       have q42 := @RankCircuits.Cash.L.unpackD ℝ q3 q10 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q41)
                       have q43 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                       have q44 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                         (⟨1, 0, 0⟩) rfl
                       have q46 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                       have q47 := RankCircuits.Cash.L.log2Upper _ _ q44 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q45 q46)
                       have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q14 rfl
                       have q49 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                       have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q49 rfl
                       have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q52 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q43 q51 (RankCircuits.Cash.L.packD _ _ q47)
                       have q53 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q52
                       have q54 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨39759123353609202559401, 0, 1041649999999⟩) rfl
                       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39759123353609202559401, 0, 1041649999999⟩) (⟨39759123353609202559401, 0, 1041649999999⟩) q14 rfl
                       have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨39759123353609202559401, 0, 1041649999999⟩) (⟨0, 1147205786222958, 20832⟩) q49 rfl
                       have q57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q58 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q53 q54 q57
                       let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)
                       let q61 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q60) 1 RankCircuits.Cash.Proof.eps
                       let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                       let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)
                       let q64 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q63) 1 RankCircuits.Cash.Proof.eps
                       let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                       let q66 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps
                       let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                       let q68 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q62 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)) q67
                       have q69 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q63
                       have q70 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q65
                       have q71 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q60
                       have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q14) rfl
                       let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                       have q74 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q73
                       have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q77 := @RankCircuits.Cash.Proof.left1 ℝ _ q62 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64) RankCircuits.Cash.Proof.z q62 q76 (@RankCircuits.Cash.Proof.azr ℝ q3 q62)
                       have q78 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q75 (@RankCircuits.Cash.Proof.azr ℝ q3 q62)
                       have q79 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q69 q70 q71 q72 q74 q78
                       have q82 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q19)
                       let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 12 RankCircuits.Cash.Proof.eps)
                       have q85 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q21)
                       let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 24 RankCircuits.Cash.Proof.eps)
                       let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 25 RankCircuits.Cash.Proof.eps)
                       let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 50 RankCircuits.Cash.Proof.eps)
                       have q92 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q30)
                       have q95 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (marker p)
                       have q96 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q95
                       have q97 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨47, 0, 0⟩) rfl
                       let q99 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (marker p)) 1 RankCircuits.Cash.Proof.eps
                       have q100 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                       have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨47, 0, 0⟩) (⟨47, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                       have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 46⟩) (⟨47, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q99) rfl
                       have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q105 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                       have q106 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 47 (w p)
                       have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨47, 0, 0⟩) (⟨1, 0, 0⟩) (⟨47, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q7) rfl
                       have q108 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 47) q35 q107
                       have q109 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (marker p))
                       have q110 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q109 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q113 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                       have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q112 q113
                       have q115 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (marker p)) RankCircuits.Cash.Proof.eps) _ _ q110 q114
                       let q116 := RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ q7
                       have q117 := @RankCircuits.Cash.Proof.ajs ℝ q3 q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q118 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q116) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99)
                       have q119 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q117 q118
                       have q120 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q106 q108) q115 q119
                       have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨47, 0, 0⟩) (⟨0, 47, 0⟩) rfl
                       have q126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q125 q113
                       have q127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q126 q123 q113
                       have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 47, 0⟩) (⟨47, 0, 0⟩) rfl
                       have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q129 q113
                       have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 q112 q113
                       have q135 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q116
                       let q136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                       have q137 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q136
                       have q138 := @RankCircuits.Cash.Proof.left1 ℝ _ q116 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99) q136 RankCircuits.Cash.Proof.z q116 q123 (@RankCircuits.Cash.Proof.azr ℝ q3 q116)
                       let q139 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q136) 1 RankCircuits.Cash.Proof.eps
                       have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       let q141 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
                       let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q141
                       have q143 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.azr ℝ q3 q142)
                       let q145 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q139
                       let q146 := RankCircuits.Cash.Proof.node q142 q145
                       have q157 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q24)
                       have q166 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps))
                       have q171 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q15)
                       have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                       have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q61) (@Eq.refl Bool true)
                       have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q64) (@Eq.refl Bool true)
                       let q183 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q61
                       let q184 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q64
                       have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ q3 q183 q184)
                       let q186 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q66
                       have q187 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q183 q184) q186
                       have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q180 q187
                       have q189 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q84
                       have q190 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q64 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q64 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       let q192 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q84) 1 RankCircuits.Cash.Proof.eps
                       let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q192
                       have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q191 (@RankCircuits.Cash.Proof.azr ℝ q3 q193)
                       have q195 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q69 q189 q21 q190 q194
                       have q196 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q195)
                       have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q192) (@Eq.refl Bool true)
                       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q64) rfl
                       let q199 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q192
                       have q200 := @RankCircuits.Cash.Proof.aj ℝ q3 q199 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q64)
                       have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q200
                       let q202 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 60 RankCircuits.Cash.Proof.eps)
                       have q203 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q202
                       let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 120 RankCircuits.Cash.Proof.eps)
                       have q205 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q204
                       have q206 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 60 60 q14
                       have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
                       let q208 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q202) 1 RankCircuits.Cash.Proof.eps
                       have q209 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q208 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q208 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       let q211 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q204) 1 RankCircuits.Cash.Proof.eps
                       let q212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q211
                       have q213 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q210 (@RankCircuits.Cash.Proof.azr ℝ q3 q212)
                       have q214 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q203 q205 q207 q209 q213
                       have q215 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q214)
                       have q216 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q196 q201) q215 (@RankCircuits.Cash.Proof.both ℝ _ q199 _ q212 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q199 q212)
                         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       let q217 := RankCircuits.Cash.Proof.node q199 q212
                       have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q64 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                       let q219 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q208
                       have q220 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q218 (@RankCircuits.Cash.Proof.azr ℝ q3 q219)
                       let q221 := RankCircuits.Cash.Proof.node q183 q217
                       have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q183 q217) q220 (@RankCircuits.Cash.Proof.aj ℝ q3 q221 q219)
                       have q223 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q221 q219) q186
                       have q224 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q222 q223
                       have q227 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q91
                       let q228 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q91) 1 RankCircuits.Cash.Proof.eps
                       have q229 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q228 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q228 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       let q231 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q228
                       let q232 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q228
                       have q233 := @RankCircuits.Cash.Proof.left1 ℝ _ q6 q231 q232 RankCircuits.Cash.Proof.z q6 q230 (@RankCircuits.Cash.Proof.azr ℝ q3 q6)
                       have q234 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q227 q11 q33 q229 q233
                       have q235 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q234)
                       have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q5) (@Eq.refl Bool true)
                       have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) (@Eq.refl Bool true)
                       let q238 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                       have q239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q236 q237 (@RankCircuits.Cash.Proof.aj ℝ q3 q238 q232)
                       have q240 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 231437⟩) rfl
                       have q241 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q242 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                       have q243 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                       have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨41666, 0, 0⟩) (⟨1, 0, 0⟩) (⟨41666, 0, 0⟩) q243 rfl
                       have q245 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                       have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨231438, 0, 0⟩) (⟨1, 0, 0⟩) (⟨231438, 0, 0⟩) q245 rfl
                       have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         (⟨0, 41666, 0⟩) (⟨41666, 0, 0⟩) rfl
                       have q248 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨231438, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q249 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q247 q248
                       have q250 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q241 q44 q97 q242 q244 q246 q249 (@Eq.refl Bool true)
                       have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨231438, 0, 0⟩) (⟨1, 0, 231437⟩) (⟨1, 0, 0⟩) q49 rfl
                       have q252 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                       have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 41666, 0⟩) (⟨1, 0, 231437⟩) (⟨0, 20833, 115718⟩) q252 rfl
                       have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q251 q253 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q255 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q240 q254 (RankCircuits.Cash.L.packD _ _ q250)
                       have q256 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20833, 115718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q255
                       have q257 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨115719, 0, 20832⟩) rfl
                       have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨115719, 0, 20832⟩) (⟨115719, 0, 20832⟩) q49 rfl
                       have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 20833, 115718⟩) (⟨115719, 0, 20832⟩) (⟨0, 1, 0⟩) q252 rfl
                       have q260 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q259 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q261 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q256 q257 q260
                       have q262 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                       have q263 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q87
                       have q264 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q192 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q192 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       let q266 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q87) 1 RankCircuits.Cash.Proof.eps
                       let q267 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q266
                       have q268 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q265 (@RankCircuits.Cash.Proof.azl ℝ q3 q267)
                       have q269 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q189 q263 q24 q264 q268
                       have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q266 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q265 q270 q113
                       have q272 := RankCircuits.Cash.L.negD _ _ 4 q271 (RankCircuits.Cash.L.packD _ _ q269)
                       have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q192) rfl
                       have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q266) rfl
                       let q275 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q266
                       have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q273 q274 (@RankCircuits.Cash.Proof.aj ℝ q3 q193 q275)
                       have q277 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q262 q276 q272
                       have q278 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q193 q275) RankCircuits.Cash.Proof.Kind.eq q277
                       have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q192) rfl
                       have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q266) rfl
                       let q281 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q192
                       let q282 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q266
                       have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q280 (@RankCircuits.Cash.Proof.aj ℝ q3 q281 q282)
                       have q284 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q261 (RankCircuits.Cash.Proof.heqMul _ _ _ q278 q283) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.right1 ℝ _ q281 q282 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q282) (@RankCircuits.Cash.Proof.aj ℝ _ q281 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q285 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q235 q239) q284 (@RankCircuits.Cash.Proof.both ℝ _ q238 q232 _ _ _ _ _
                         (@RankCircuits.Cash.Proof.right1 ℝ _ q281 _ q238 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q238 _) (@RankCircuits.Cash.Proof.aj ℝ _ q281 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q232 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       let q287 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                       let q288 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287
                       let q289 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q288) 1 RankCircuits.Cash.Proof.eps
                       have q290 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q288
                       have q291 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl
                       have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q14 rfl
                       have q293 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩)
                         (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                       have q294 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                       have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q14 rfl
                       have q296 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                         (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                       have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q14 rfl
                       have q298 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                         (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q299 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q44 q44 q242 q242 q297 q298
                       have q300 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q299 q299 q294 q294 q295 q296
                       have q301 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q300 q44 q291 q242 q292 q293
                       have q302 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl
                       have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q14 rfl
                       have q304 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩)
                         (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                       have q305 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q301 q301 q302 q302 q303 q304
                       have q306 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl
                       have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q14 rfl
                       have q308 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩)
                         (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                       have q309 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q305 q305 q306 q306 q307 q308
                       have q310 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl
                       have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q14 rfl
                       have q312 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩)
                         (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                       have q313 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q309 q309 q310 q310 q311 q312
                       have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                       have q315 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q288 (RankCircuits.Cash.Proof.leaf
                         ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q288 q314 (@RankCircuits.Cash.Proof.azl ℝ q3 q288)
                       have q316 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1099511627776, 0, 0⟩) rfl
                       have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q14 rfl
                       have q318 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q316 q317 (RankCircuits.Cash.L.packD _ _ q105)
                       have q319 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1099511627775⟩) rfl
                       have q320 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)
                       have q321 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2)
                       have q322 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q321 q297
                       have q323 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q322 q295
                       have q324 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q323 (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q292
                       have q325 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q324 q303
                       have q326 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q325 q307
                       have q327 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q326 q311
                       have q328 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                       have q329 := @RankCircuits.Cash.Proof.ajs ℝ q3 q288 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q330 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q320 (RankCircuits.Cash.Proof.normNeg _ _ _ q327 q328) q329
                       have q331 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q330 (lower p)
                       have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q287 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q314 q332 q113
                       have q334 := RankCircuits.Cash.L.negD _ _ 5 q333 (RankCircuits.Cash.L.packD _ _ q331)
                       have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q14 rfl
                       have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q287) rfl
                       have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q336 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q338 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q319 q337 q334
                       have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q287 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                       have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q339 q113
                       have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q14 rfl
                       have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q287) rfl
                       have q343 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q288
                       have q344 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q342 q343
                       have q345 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q316 q344 (RankCircuits.Cash.L.negD _ _ _ q340 q338)
                       have q346 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨40, 0, 0⟩) rfl
                       have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q49 rfl
                       have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q289) rfl
                       have q349 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q347 q348 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                         (⟨0, 1, 0⟩) rfl
                       have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q289 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
                       have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q350 q351 q113
                       have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩)
                         (⟨40, 0, 0⟩) rfl
                       let q355 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
                       have q356 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q354 (@RankCircuits.Cash.Proof.azl ℝ q3 q355)
                       have q358 := fun (q286 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q289)) 1) => have q353 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q346 q349
                         (RankCircuits.Cash.L.negD _ _ _ q352 q286) :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q290 q313 q315 q356 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q3 q288) q318 q345 q353 (@Eq.refl Bool true) :)
                       have q359 := RankCircuits.Cash.L.negD _ _ _ q352 (RankCircuits.Cash.L.refute _ _ q358)
                       have q360 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 39⟩ q289)) RankCircuits.Cash.Proof.Kind.ge q359
                       have q361 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨800, 0, 0⟩) rfl
                       have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨800, 0, 0⟩) (⟨0, 800, 0⟩) q49 rfl
                       have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨800, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q289) rfl
                       have q364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q362 q363 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q365 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q360 q361 q364
                       let q366 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)
                       have q367 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q366
                       have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q14) rfl
                       have q369 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q61 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q61 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       let q371 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q366) 1 RankCircuits.Cash.Proof.eps
                       let q372 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q371
                       have q373 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q370 (@RankCircuits.Cash.Proof.azl ℝ q3 q372)
                       have q374 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q71 q367 q368 q369 q373
                       have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q371 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q370 q375 q113
                       have q377 := RankCircuits.Cash.L.negD _ _ 4 q376 (RankCircuits.Cash.L.packD _ _ q374)
                       have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q61) rfl
                       have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q371) rfl
                       let q380 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q371
                       have q381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q379 (@RankCircuits.Cash.Proof.aj ℝ q3 q62 q380)
                       have q382 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q262 q381 q377
                       have q383 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q62 q380) RankCircuits.Cash.Proof.Kind.eq q382
                       have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q61) rfl
                       have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q371) rfl
                       let q386 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q61
                       let q387 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q371
                       have q388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q384 q385 (@RankCircuits.Cash.Proof.aj ℝ q3 q386 q387)
                       have q389 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q365 (RankCircuits.Cash.Proof.heqMul _ _ _ q383 q388) (@RankCircuits.Cash.Proof.right1 ℝ _ q386 q387 _ _ _
                         (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q387 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q387) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q386 _))
                       let q390 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)
                       have q391 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q390
                       have q392 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 30 q14
                       have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q392 rfl
                       let q394 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q390) 1 RankCircuits.Cash.Proof.eps
                       have q395 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q394 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q394 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q397 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q208)
                       have q398 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q396 q397
                       have q399 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q391 q203 q393 q395 q398
                       have q400 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q399)
                       have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q208) (@Eq.refl Bool true)
                       have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q394) (@Eq.refl Bool true)
                       let q403 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q208
                       let q404 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q394
                       have q405 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q402 (@RankCircuits.Cash.Proof.aj ℝ q3 q403 q404)
                       let q406 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q289) q387
                       let q407 := RankCircuits.Cash.Proof.node q406 q403
                       have q408 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 800, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q407
                       have q409 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q406 q403) q408
                       let q410 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 800, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q407
                       have q411 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q409 (@RankCircuits.Cash.Proof.aj ℝ q3 q386 q410)
                       have q412 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q386 q410) q404
                       have q413 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q411 q412
                       have q414 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q389 (RankCircuits.Cash.Proof.heqMul _ _ _ q400 q405) q413
                       have q415 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         (⟨115719, 0, 20832⟩) (⟨0, 800, 0⟩) (⟨0, 16550681, 20832⟩) rfl
                       have q416 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 16550681, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q282
                       have q417 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q415 q416
                       let q418 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 16550681, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q282
                       have q419 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q417 (@RankCircuits.Cash.Proof.aj ℝ q3 q238 q418)
                       let q420 := RankCircuits.Cash.Proof.node q238 q418
                       have q421 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q419 (@RankCircuits.Cash.Proof.aj ℝ q3 q420 q407)
                       let q422 := RankCircuits.Cash.Proof.node q386 q281
                       let q423 := RankCircuits.Cash.Proof.node q420 q407
                       have q424 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q281 q386) q421 (@RankCircuits.Cash.Proof.aj ℝ q3 q422 q423)
                       have q425 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q404
                       let q426 := RankCircuits.Cash.Proof.node q404 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q427 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q425 (@RankCircuits.Cash.Proof.aj ℝ q3 q232 q426)
                       have q428 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q422 q423) (RankCircuits.Cash.Proof.node q232 q426)
                       have q429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q424 q427 q428
                       have q430 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q285 q414 q429
                       have q431 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q61 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                       have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q192 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                       have q433 := @RankCircuits.Cash.Proof.left0 ℝ _ q199 q212 q281 RankCircuits.Cash.Proof.z q212 q432 (@RankCircuits.Cash.Proof.azl ℝ q3 q212)
                       have q434 := @RankCircuits.Cash.Proof.both ℝ _ q183 q217 q386 q281 RankCircuits.Cash.Proof.z q212 q212 q431 q433 (@RankCircuits.Cash.Proof.azl ℝ q3 q212)
                       have q435 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨39759123353609202559401, 0, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q212
                       have q436 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q434 q435
                       have q437 := @RankCircuits.Cash.Proof.right1 ℝ _ q406 q403 q219 RankCircuits.Cash.Proof.z q406 q210 (@RankCircuits.Cash.Proof.azr ℝ q3 q406)
                       have q438 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         (⟨0, 1147205786222958, 20832⟩) (⟨0, 16550681, 20832⟩) (⟨0, 1147205802773639, 20832⟩) rfl
                       have q439 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1147205802773639, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q282
                       have q440 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q438 q439
                       let q441 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1147205802773639, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q282
                       have q442 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q440 (@RankCircuits.Cash.Proof.aj ℝ q3 q238 q441)
                       let q443 := RankCircuits.Cash.Proof.node q238 q441
                       have q444 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q442 q437 (@RankCircuits.Cash.Proof.aj ℝ q3 q443 q406)
                       have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q436 q444 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       let q446 := RankCircuits.Cash.Proof.node q186 q232
                       have q447 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q186 q232) (@RankCircuits.Cash.Proof.aj ℝ q3 q446 q426)
                       have q448 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨39759123353609202559401, 0, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q212)
                         (RankCircuits.Cash.Proof.node q443 q406)) (RankCircuits.Cash.Proof.node q446 q426)
                       have q449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q447 q448
                       let q452 := RankCircuits.Cash.Proof.node q355 q67
                       have q453 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q454 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q453 (@RankCircuits.Cash.Proof.azl ℝ q3 q288)
                       have q455 := @RankCircuits.Cash.Proof.left1 ℝ _ q355 q67 q73 RankCircuits.Cash.Proof.z q355 q75 (@RankCircuits.Cash.Proof.azr ℝ q3 q355)
                       have q456 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q457 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q456
                       have q458 := @RankCircuits.Cash.Proof.ajs ℝ q3 q288 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps))
                       have q459 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q320 q457 q458
                       have q460 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q459 (cast_N p)
                       have q461 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q453 q332 q113
                       have q462 := RankCircuits.Cash.L.negD _ _ 4 q461 (RankCircuits.Cash.L.packD _ _ q460)
                       have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q456 q463 q113
                       have q466 := fun (q451 : RankCircuits.Cash.L.D q452 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q290 q70 q454 q455 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q3 q288) (@RankCircuits.Cash.L.topD ℝ q3 q65)
                         (RankCircuits.Cash.L.negD _ _ 4 q464 q462) q451 (@Eq.refl Bool true)
                       have q467 := @RankCircuits.Cash.L.unpackD ℝ q3 q452 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q466)
                       have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q289) rfl
                       have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                       have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       let q472 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q89) 1 RankCircuits.Cash.Proof.eps
                       let q473 := RankCircuits.Cash.Proof.node q267 (RankCircuits.Cash.Proof.node q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q472))
                       have q474 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q89
                       have q475 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q266 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       let q476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q472
                       have q477 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.azl ℝ q3 q476)
                       have q478 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q475 q477 (@RankCircuits.Cash.Proof.azl ℝ q3 q476)
                       have q479 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q263 q70 q474 q27 (@RankCircuits.Cash.Proof.aj ℝ q3 q267 q73) q478
                       have q480 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q472 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q480 q481 q113
                       have q483 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q482 q113
                       have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q266) rfl
                       have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                       have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q472) rfl
                       have q490 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q488 q489 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       let q491 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q266
                       let q492 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q472
                       have q493 := @RankCircuits.Cash.Proof.aj ℝ q3 q491 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q66) q492)
                       have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q487 q490 q493
                       let q495 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q289
                       have q496 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨20, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) rfl
                       let q497 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q66
                       have q498 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q496 (@RankCircuits.Cash.Proof.aj ℝ q3 q497 q492)
                       let q499 := RankCircuits.Cash.Proof.node q491 q495
                       have q500 := @RankCircuits.Cash.Proof.aj ℝ q3 q499 (RankCircuits.Cash.Proof.node q497 q492)
                       have q501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q495 q491) q498 q500
                       have q503 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q472 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q504 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q472 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q505 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228)
                       have q506 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q504 q505
                       have q507 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q474 q227 q30 q503 q506
                       have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q509 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q472) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q472) (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1, 0⟩ q228) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q504 q508 q113
                       have q510 := RankCircuits.Cash.L.negD _ _ 4 q509 (RankCircuits.Cash.L.packD _ _ q507)
                       have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q472) rfl
                       have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) rfl
                       let q513 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q228
                       have q514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q511 q512 (@RankCircuits.Cash.Proof.aj ℝ q3 q476 q513)
                       have q515 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q262 q514 q510
                       have q516 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q476 q513) RankCircuits.Cash.Proof.Kind.eq q515
                       have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q472) rfl
                       have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) rfl
                       let q519 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q472
                       have q520 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q517 q518 (@RankCircuits.Cash.Proof.aj ℝ q3 q519 q231)
                       let q522 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                       let q523 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q141
                       let q524 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q522 q523) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q525 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q522
                       have q526 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                         (⟨1, 0, 0⟩) rfl
                       have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q528 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q142 q522 RankCircuits.Cash.Proof.z q142 q527 (@RankCircuits.Cash.Proof.azl ℝ q3 q142)
                       have q529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q528 q526 (@RankCircuits.Cash.Proof.azr ℝ q3 q142)
                       have q530 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q241 q12 q135 q107 q525 q529
                       have q533 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                         (⟨0, 1, 0⟩) rfl
                       have q534 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q535 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q536 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q534 q535 q113
                       have q537 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q536 q533 q113
                       let q541 := RankCircuits.Cash.Proof.node q231 q522
                       have q542 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q231 q522) (@RankCircuits.Cash.Proof.aj ℝ q3 q541 q523)
                       let q543 := RankCircuits.Cash.Proof.node q541 q523
                       have q544 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.aj ℝ q3 q519 q543)
                       have q545 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q519 q543) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q546 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q544 q545
                       have q549 := RankCircuits.Cash.L.posScaleD _ _ _ _ q97 q101 (@RankCircuits.Cash.L.topD ℝ q3 q8)
                       have q554 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q14
                       have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q554 rfl
                       let q557 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)
                       have q558 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q14
                       have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q558 rfl
                       have q563 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q368)
                       have q569 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q555)
                       have q575 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q72
                       have q576 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q575 q368
                       have q577 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (N p)) q559
                       have q578 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q577 q555
                       have q579 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q578 q393
                       have q580 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q579 q207
                       have q581 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q580 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q136 _ q109 q112) (@RankCircuits.Cash.Proof.aj ℝ _ q204 _)
                       have q582 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q581 (cast_marker p)
                       have q588 := @RankCircuits.Cash.Proof.left1 ℝ _ q541 q523 q142 RankCircuits.Cash.Proof.z q541 q535 (@RankCircuits.Cash.Proof.azr ℝ q3 q541)
                       have q589 := @RankCircuits.Cash.Proof.left1 ℝ _ q519 q543 q142 q541 (RankCircuits.Cash.Proof.node q519 q541) q588 (@RankCircuits.Cash.Proof.aj ℝ q3 q519 q541)
                       have q590 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q145
                       let q591 := RankCircuits.Cash.Proof.node q145 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q592 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q519 q541) q591
                       have q593 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q589 q590 q592
                       have q595 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q472 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                       have q596 := @RankCircuits.Cash.Proof.left1 ℝ _ q497 q492 q519 RankCircuits.Cash.Proof.z q497 q595 (@RankCircuits.Cash.Proof.azr ℝ q3 q497)
                       let q597 := RankCircuits.Cash.Proof.node q497 q541
                       have q598 := @RankCircuits.Cash.Proof.right0 ℝ _ q519 q541 (RankCircuits.Cash.Proof.node q497 q492) q497 q597 q596 (@RankCircuits.Cash.Proof.aj ℝ q3 q497 q541)
                       have q599 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q598 (@RankCircuits.Cash.Proof.aj ℝ q3 q597 q591)
                       have q600 := @RankCircuits.Cash.Proof.aj ℝ q3 q499 (RankCircuits.Cash.Proof.node q597 q591)
                       have q601 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q599 q600
                       let q604 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q557) 1 RankCircuits.Cash.Proof.eps
                       let q605 := RankCircuits.Cash.Proof.node q372 (RankCircuits.Cash.Proof.node q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q604))
                       have q606 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q557
                       have q607 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q371 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       let q608 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q604
                       have q609 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.azl ℝ q3 q608)
                       have q610 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q607 q609 (@RankCircuits.Cash.Proof.azl ℝ q3 q608)
                       have q611 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q367 q70 q606 q559 (@RankCircuits.Cash.Proof.aj ℝ q3 q372 q73) q610
                       have q612 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q604 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q480 q612 q113
                       have q614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q613 q113
                       have q618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q371) rfl
                       have q619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                       have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q604) rfl
                       have q621 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q619 q620 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       let q622 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q371
                       let q623 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q66
                       have q624 := @RankCircuits.Cash.Proof.aj ℝ q3 q622 (RankCircuits.Cash.Proof.node q623 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q604))
                       have q625 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q618 q621 q624
                       have q626 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q604 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q604 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                       have q628 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394)
                       have q629 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q627 q628
                       have q630 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q606 q391 q555 q626 q629
                       have q631 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q394 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q632 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q604) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q604) (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1, 0⟩ q394) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q627 q631 q113
                       have q633 := RankCircuits.Cash.L.negD _ _ 4 q632 (RankCircuits.Cash.L.packD _ _ q630)
                       have q634 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q604) rfl
                       have q635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q394) rfl
                       let q636 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q394
                       have q637 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q634 q635 (@RankCircuits.Cash.Proof.aj ℝ q3 q608 q636)
                       have q638 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q262 q637 q633
                       have q639 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q608 q636) RankCircuits.Cash.Proof.Kind.eq q638
                       have q640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q604) rfl
                       have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q394) rfl
                       let q642 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q394
                       have q643 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q604) q642
                       have q644 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q640 q641 q643
                       have q645 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q604 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                       have q646 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q604) q642 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q604) RankCircuits.Cash.Proof.z q642 q645
                         (@RankCircuits.Cash.Proof.azl ℝ q3 q642)
                       have q647 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q646 (@RankCircuits.Cash.Proof.aj ℝ q3 q623 q642)
                       have q648 := @RankCircuits.Cash.Proof.aj ℝ q3 q622 (RankCircuits.Cash.Proof.node q623 q642)
                       have q649 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q647 q648
                       let q652 := RankCircuits.Cash.Proof.node q212 q145
                       have q654 := fun (q651 : RankCircuits.Cash.L.D q652 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q205 q137 (@RankCircuits.Cash.Proof.left1 ℝ _ q204 _ q136 _ q204 q123
                         (@RankCircuits.Cash.Proof.azr ℝ _ q204)) (@RankCircuits.Cash.Proof.left1 ℝ _ q212 q145 _ _ q212 q140 (@RankCircuits.Cash.Proof.azr ℝ q3 q212)) _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q3 q204)
                         (@RankCircuits.Cash.L.topD ℝ q3 q136) (RankCircuits.Cash.L.packD _ _ q582) q651 rfl
                       have q655 := @RankCircuits.Cash.L.unpackD ℝ q3 q652 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q654)
                       have q656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q211) (@Eq.refl Bool true)
                       have q657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q139) (@Eq.refl Bool true)
                       let q658 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q211
                       have q659 := @RankCircuits.Cash.Proof.aj ℝ q3 q658 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
                       have q660 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q656 q657 q659
                       have q662 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                       have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                       have q664 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q665 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q663 q664
                       have q666 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q44 q665)
                       have q667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q663 q350 q113
                       have q668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q14 rfl
                       have q669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q49 rfl
                       have q670 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q668 q669 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q671 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q662 q670 (RankCircuits.Cash.L.negD _ _ 1 q667 q666)
                       have q672 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                       have q673 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q672 q113
                       have q674 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                         (RankCircuits.Cash.L.negD _ _ _ q673 q671)
                       have q675 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨39759123353609202559401, 0, 1041649999999⟩) (⟨0, 39759123353609202559401, 1041649999999⟩) q14 rfl
                       have q676 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨39759123353609202559401, 0, 1041649999999⟩) (⟨1147205802773639, 0, 20832⟩) q49 rfl
                       have q677 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q675 q676 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q678 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q674 q54 q677
                       have q680 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨24, 0, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) rfl
                       let q681 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q66
                       have q682 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q680 (@RankCircuits.Cash.Proof.aj ℝ q3 q681 q541)
                       have q683 := @RankCircuits.Cash.Proof.right1 ℝ _ q642 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q139) q145 RankCircuits.Cash.Proof.z q642 q140 (@RankCircuits.Cash.Proof.azr ℝ q3 q642)
                       have q684 := @RankCircuits.Cash.Proof.aj ℝ q3 q642 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q685 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q683 q684
                       let q686 := RankCircuits.Cash.Proof.node q681 q541
                       let q687 := RankCircuits.Cash.Proof.node q642 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       have q688 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q682 q685 (@RankCircuits.Cash.Proof.aj ℝ q3 q686 q687)
                       have q689 := @RankCircuits.Cash.Proof.ajs ℝ q3 q491 (RankCircuits.Cash.Proof.leaf ⟨1147205802773639, 0, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                       let q690 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1147205802773639, 0, 20832⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q491
                       let q691 := RankCircuits.Cash.Proof.node q495 q622
                       have q692 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q689 (@RankCircuits.Cash.Proof.aj ℝ q3 q495 q622) (@RankCircuits.Cash.Proof.aj ℝ q3 q690 q691)
                       let q693 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 39759123353609202559401, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q658
                       let q694 := RankCircuits.Cash.Proof.node q690 q691
                       have q695 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q692 (@RankCircuits.Cash.Proof.aj ℝ q3 q693 q694)
                       have q696 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q693 q694) (RankCircuits.Cash.Proof.node q686 q687)
                       have q697 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q695 q688 q696
                       have q699 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                         (⟨0, 1147205802773639, 20832⟩) (⟨1147205802773639, 0, 20832⟩) rfl
                       have q700 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q266 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                       have q701 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q699 q700 q113
                       have q702 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q701 (@RankCircuits.Cash.Proof.azr ℝ q3 q238)
                       have q703 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q289 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                       have q704 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q371 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                       have q705 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q703 q704 q113
                       have q706 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q702 q705 (@RankCircuits.Cash.Proof.azr ℝ q3 q238)
                       have q707 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨39759123353609202559401, 0, 1041649999999⟩) (⟨0, 39759123353609202559401, 1041649999999⟩) rfl
                       have q708 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q709 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨39759123353609202559401, 0, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q212 (RankCircuits.Cash.Proof.leaf
                         ⟨0, 39759123353609202559401, 1041649999999⟩ RankCircuits.Cash.Proof.eps) q658 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q707 q708 q113
                       have q710 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q709 q706 (@RankCircuits.Cash.Proof.azl ℝ q3 q238)
                       have q711 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q66 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                       have q712 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q228 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                       have q713 := @RankCircuits.Cash.Proof.right0 ℝ _ q231 q522 q232 RankCircuits.Cash.Proof.z q522 q712 (@RankCircuits.Cash.Proof.azl ℝ q3 q522)
                       have q714 := @RankCircuits.Cash.Proof.both ℝ _ q186 q232 q681 q541 RankCircuits.Cash.Proof.z q522 q522 q711 q713 (@RankCircuits.Cash.Proof.azl ℝ q3 q522)
                       have q715 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q394 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                       have q716 := @RankCircuits.Cash.Proof.both ℝ _ q404 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q642 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                         ⟨47, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q715 q526 q113
                       have q717 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q714 q716 (@RankCircuits.Cash.Proof.azr ℝ q3 q522)
                       have q718 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q710 q717 (@RankCircuits.Cash.Proof.aj ℝ q3 q238 q522)
                       have q721 := fun (q1 : ¬47 * w p ≤ marker p) => have q121 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) (marker p) (47 * w p) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q122 := (RankCircuits.Cash.Proof.certify _ _ _ _ q120 q121 :); have q128 := (RankCircuits.Cash.L.negD _ _ 5 q127 (RankCircuits.Cash.L.packD _ _ q122) :); have q133 := (fun (q98 : RankCircuits.Cash.L.D
                         (RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 46⟩ q99)) 6) => have q104 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q97 q103 q98 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                         (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q100 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                         (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q104 (RankCircuits.Cash.L.packD _ _ q105) (RankCircuits.Cash.L.negD _ _ 6 q131 q128)
                         (@RankCircuits.Cash.L.topD ℝ _ _) rfl :) :); have q134 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q97 q103 (RankCircuits.Cash.L.refute _ _ q133) :); have q148 := (fun (q94 : RankCircuits.Cash.L.D q8 6) =>
                         have q144 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q97 q101 q94 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q135 q137 q138 q143 _ 5 _ _ q144 (RankCircuits.Cash.L.packD _ _ q96) q134
                         (@RankCircuits.Cash.L.topD ℝ q3 q146) (@Eq.refl Bool true) :) :); have q150 := (fun (q93 : RankCircuits.Cash.L.D q4 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q12
                         (@RankCircuits.Cash.Proof.left1 ℝ _ q4 _ q8 _ q4 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q4)) (@RankCircuits.Cash.Proof.left1 ℝ _ q6 _ _ _ q6
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q6)) _ _ 4 _ q93 (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.packD _ _ q39)
                         (@RankCircuits.Cash.L.topD ℝ q3 q10) rfl :); have q152 := (fun (q90 : RankCircuits.Cash.L.D q91 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ 5 _ q90 q92 (RankCircuits.Cash.L.refute _ _ q150) rfl :);
                         have q154 := (fun (q88 : RankCircuits.Cash.L.D q89 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ q88 (@RankCircuits.Cash.L.topD ℝ q3 q89) (RankCircuits.Cash.L.refute _ _ q152) rfl :); have q156 := (fun
                         (q86 : RankCircuits.Cash.L.D q87 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ q86 (@RankCircuits.Cash.L.topD ℝ q3 q65) (RankCircuits.Cash.L.refute _ _ q154) rfl :);
                         have q158 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q156) q157 :); have q160 := (fun (q83 : RankCircuits.Cash.L.D q84 6) =>
                         RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ 5 _ q83 q85 q158 rfl :); have q162 := (fun (q81 : RankCircuits.Cash.L.D q63 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ 5 _ q81 q82
                         (RankCircuits.Cash.L.refute _ _ q160) rfl :); have q168 := (fun (q165 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)) 4) =>
                         RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ q165 q166 (RankCircuits.Cash.L.refute _ _ q162) rfl :); have q170 := (fun (q164 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                         (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)) 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ q164 (@RankCircuits.Cash.L.topD ℝ q3 q65) (RankCircuits.Cash.L.refute _ _ q168) rfl :);
                         have q172 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q170) q171 :); have q174 := (fun (q163 : RankCircuits.Cash.L.D q65 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _ q163
                         (@RankCircuits.Cash.L.topD ℝ q3 q65) q172 rfl :); have q176 := (fun (q80 : RankCircuits.Cash.L.D q60 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q72 _ _ _ (RankCircuits.Cash.L.refute _ _ q162)
                         (RankCircuits.Cash.L.refute _ _ q174) q80 rfl :); have q178 := (fun (q59 : RankCircuits.Cash.L.D q68 3) => RankCircuits.Cash.L.orClash _ _ _ _ q79 (RankCircuits.Cash.L.refute _ _ q176) q59 :);
                         have q179 := (@RankCircuits.Cash.L.unpackD ℝ q3 q68 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q178) :); have q225 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                         (RankCircuits.Cash.Proof.heqMul _ _ _ q179 q188) q216 q224 :); have q226 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q58 q225
                         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q186 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q221 q219 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q221) (@RankCircuits.Cash.Proof.aj ℝ _ _ q219)
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q186)) :);
                         have q450 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q226 q430 q449 :); have q485 := (fun (q471 : RankCircuits.Cash.L.D q473 3) =>
                         RankCircuits.Cash.L.orClash _ _ _ _ q479 (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.negD _ _ _ q483 q471) :); have q486 := (@RankCircuits.Cash.L.unpackD ℝ q3 q473 RankCircuits.Cash.Proof.Kind.eq
                         (RankCircuits.Cash.L.refute _ _ q485) :); have q502 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q467 q470) (RankCircuits.Cash.Proof.heqMul _ _ _ q486 q494) q501 :);
                         have q531 := (@RankCircuits.Cash.L.weaken ℝ _ q8 1 3 rfl (RankCircuits.Cash.L.refute _ _ q148) :); have q532 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q97 q101 q531 :); have q539 := (fun
                         (q521 : RankCircuits.Cash.L.D q524 3) => RankCircuits.Cash.L.orClash _ _ _ _ q530 q532 (RankCircuits.Cash.L.negD _ _ _ q537 q521) :);
                         have q540 := (@RankCircuits.Cash.L.unpackD ℝ q3 q524 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q539) :); have q547 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _
                         (RankCircuits.Cash.Proof.heqMul _ _ _ q516 q520) q540 q546 :); have q562 := (fun (q560 : RankCircuits.Cash.L.D q366 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q368 _ _ _ (RankCircuits.Cash.L.refute _ _ q176)
                         (RankCircuits.Cash.L.refute _ _ q176) q560 rfl :); have q564 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q562) q563 :); have q566 := (fun (q556 : RankCircuits.Cash.L.D q557 4) =>
                         RankCircuits.Cash.L.Product.conflict _ _ _ q559 _ _ _ q564 (RankCircuits.Cash.L.refute _ _ q174) q556 rfl :); have q568 := (fun (q553 : RankCircuits.Cash.L.D q390 4) =>
                         RankCircuits.Cash.L.Product.conflict _ _ _ q555 _ _ _ (RankCircuits.Cash.L.refute _ _ q566) (RankCircuits.Cash.L.refute _ _ q566) q553 rfl :); have q570 := (RankCircuits.Cash.L.intersect _ _ 5
                         (RankCircuits.Cash.L.refute _ _ q568) q569 :); have q572 := (fun (q552 : RankCircuits.Cash.L.D q202 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q393 _ _ _ q570 q570 q552 rfl :); have q574 := (fun
                         (q551 : RankCircuits.Cash.L.D q204 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q207 _ _ _ (RankCircuits.Cash.L.refute _ _ q572) (RankCircuits.Cash.L.refute _ _ q572) q551 rfl :); have q584 := (fun
                         (q550 : RankCircuits.Cash.L.D q136 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q205 q137 (@RankCircuits.Cash.Proof.left1 ℝ _ q204 _ q136 _ q204 q123 (@RankCircuits.Cash.Proof.azr ℝ _ q204))
                         (@RankCircuits.Cash.Proof.left1 ℝ _ q212 q145 _ _ q212 q140 (@RankCircuits.Cash.Proof.azr ℝ q3 q212)) _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q574) q550 (RankCircuits.Cash.L.packD _ _ q582)
                         (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q586 := (fun (q548 : RankCircuits.Cash.L.D q146 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q135 q137 q138 q143 _ _ _ _ q549
                         (RankCircuits.Cash.L.refute _ _ q584) q134 q548 rfl :); have q587 := (@RankCircuits.Cash.L.unpackD ℝ q3 q146 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q586) :);
                         have q594 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q547 q587 q593 :);
                         have q602 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q502 q594 q601 :); have q616 := (fun (q603 : RankCircuits.Cash.L.D q605 3) =>
                         RankCircuits.Cash.L.orClash _ _ _ _ q611 (RankCircuits.Cash.L.refute _ _ q566) (RankCircuits.Cash.L.negD _ _ _ q614 q603) :); have q617 := (@RankCircuits.Cash.L.unpackD ℝ q3 q605 RankCircuits.Cash.Proof.Kind.eq
                         (RankCircuits.Cash.L.refute _ _ q616) :); have q650 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q617 q625) (RankCircuits.Cash.Proof.heqMul _ _ _ q639 q644) q649 :);
                         have q661 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q650 (RankCircuits.Cash.Proof.heqMul _ _ _ q655 q660) (@RankCircuits.Cash.Proof.both ℝ _ q622 _ q658 _ _ _ _
                         (@RankCircuits.Cash.Proof.ajs ℝ _ q622 q658) (@RankCircuits.Cash.Proof.left1 ℝ _ q623 q642 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q642 _) (@RankCircuits.Cash.Proof.aj ℝ _ q623 _))
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q679 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q661 q678 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.both ℝ _ q658 q622 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q658 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q622 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q698 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q602 q679 q697 :);
                         have q719 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q450 q698 q718 :);
                         have q720 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 q719 (@RankCircuits.Cash.Proof.both ℝ _ q6 _ q238 q522 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q5 _ _
                         (@Eq.refl Bool true)) q527 q113) :); (RankCircuits.Cash.Proof.hfalse q720 :)
                       exact Classical.byContradiction q721)
  · exact le_rfl
  · contradiction

theorem cast_full (i) :
    (p.w : ℝ) ≤ p.full i ∧ (p.full i : ℝ) ≤ p.spec :=
  ⟨by exact_mod_cast p.full_lo i, by exact_mod_cast p.full_hi i⟩

theorem full_pos (i) : 0 < p.full i := by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                           have q4 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 50 50 q3
                                           have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                           have q7 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 25 25 q3
                                           have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                           have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 24 1 q3) rfl
                                           have q12 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 12 12 q3
                                           have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                           have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 6 q3) rfl
                                           have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q3) rfl
                                           have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q3) rfl
                                           have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q3) rfl
                                           let q23 := RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps
                                           let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                           have q25 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q24
                                           let q27 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                           let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                           have q29 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q28
                                           have q30 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q31 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                           have q32 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                           have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                           have q34 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                           have q35 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                           have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                           have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q38 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q30 q30 q32 q32 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                             (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q30 q30 q32 q32 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                             (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q35 q35 q36 q37
                                           have q39 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q38 q30 q31 q32 q33 q34
                                           have q40 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                           have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                           have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                           have q43 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q39 q39 q40 q40 q41 q42
                                           have q44 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                           have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                           have q46 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                           have q47 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q43 q43 q44 q44 q45 q46
                                           have q48 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                           have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                           have q50 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                           have q51 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q47 q47 q48 q48 q49 q50
                                           have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                           have q53 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q28 (RankCircuits.Cash.Proof.leaf
                                             ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q28 q52 (@RankCircuits.Cash.Proof.azl ℝ q2 q28)
                                           have q54 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                           have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                           have q56 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                           have q57 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q54 q55 (RankCircuits.Cash.L.packD _ _ q56)
                                           have q58 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                           have q59 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                           have q60 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                           have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                           have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q61
                                           have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q36
                                           have q64 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q33
                                           have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q41
                                           have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q45
                                           have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q49
                                           have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                           have q69 := @RankCircuits.Cash.Proof.ajs ℝ q2 q28 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q59 (RankCircuits.Cash.Proof.normNeg _ _ _ q67 q68) q69
                                           have q71 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q70 (lower p)
                                           have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q73 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                           have q74 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q72 q73
                                           have q75 := RankCircuits.Cash.L.negD _ _ 5 q74 (RankCircuits.Cash.L.packD _ _ q71)
                                           have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                           have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q27) rfl
                                           have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q79 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q58 q78 q75
                                           have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                           have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q81 q73
                                           have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                           have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q27) rfl
                                           have q85 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q28
                                           have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q85
                                           have q87 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q54 q86 (RankCircuits.Cash.L.negD _ _ _ q82 q79)
                                           have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                           let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps)
                                           have q90 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.azr ℝ q2 q89)
                                           have q91 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q89 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                           have q93 := fun (q26 : RankCircuits.Cash.L.D q28 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q29 q51 q53 q90 _ _ _ _ q26 q57 q87 q91 (@Eq.refl Bool true)
                                           have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q95 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q94
                                           have q96 := @RankCircuits.Cash.Proof.ajs ℝ q2 q28 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                                           have q97 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q59 q95 q96
                                           have q98 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q97 (cast_N p)
                                           have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q100 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q99 q72 q73
                                           have q101 := RankCircuits.Cash.L.negD _ _ 4 q100 (RankCircuits.Cash.L.packD _ _ q98)
                                           have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q103 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q102 q73
                                           have q104 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q99 (@RankCircuits.Cash.Proof.azl ℝ q2 q28)
                                           let q105 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                                           have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q107 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.azr ℝ q2 q89)
                                           have q108 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q89 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105))
                                           have q110 := fun (q22 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q29 q25 q104 q107 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q93) q22
                                             (RankCircuits.Cash.L.negD _ _ 4 q103 q101) q108 (@Eq.refl Bool true)
                                           have q112 := fun (q20 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q110) (RankCircuits.Cash.L.refute _ _ q110) q20 rfl
                                           have q114 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q112) (RankCircuits.Cash.L.refute _ _ q110) q18 rfl
                                           have q116 := fun (q16 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q114) (RankCircuits.Cash.L.refute _ _ q114) q16 rfl
                                           have q118 := fun (q14 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _ (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.refute _ _ q116) q14 rfl
                                           have q120 := fun (q11 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q11 rfl
                                           have q122 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 25 RankCircuits.Cash.Proof.eps)) 6) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q110) q9 rfl
                                           have q124 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 50 RankCircuits.Cash.Proof.eps)) 6) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q6 rfl
                                           let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 100 RankCircuits.Cash.Proof.eps)
                                           have q127 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q126
                                           let q129 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w p)) 1 RankCircuits.Cash.Proof.eps
                                           let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129
                                           have q131 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q130
                                           have q132 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (full p i)
                                           have q133 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q73) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q132
                                           let q134 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (full p i)) 1 RankCircuits.Cash.Proof.eps
                                           have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q137 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (full p i))
                                           have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q139 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q134
                                           have q140 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q137 q138) (@RankCircuits.Cash.Proof.azl ℝ q2 q139)
                                           have q144 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w p))
                                           have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134
                                           have q147 := @RankCircuits.Cash.Proof.ajs ℝ q2 q146 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129)
                                           have q148 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q137 (RankCircuits.Cash.Proof.normNeg _ _ _ q144 q145) q147
                                           have q149 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q148 (And.left (cast_full p i))
                                           have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q151 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q138 q73
                                           have q152 := RankCircuits.Cash.L.negD _ _ 5 q151 (RankCircuits.Cash.L.packD _ _ q149)
                                           have q153 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q146
                                           have q154 := @RankCircuits.Cash.Proof.left1 ℝ _ q130 q139 q146 RankCircuits.Cash.Proof.z q130 q135 (@RankCircuits.Cash.Proof.azr ℝ q2 q130)
                                           let q155 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q146) 1 RankCircuits.Cash.Proof.eps
                                           have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q157 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q130) 1 RankCircuits.Cash.Proof.eps
                                           let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q157
                                           have q159 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.azr ℝ q2 q158)
                                           have q160 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q158 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q155))
                                           have q163 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q73
                                           have q164 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q144 q163 (@RankCircuits.Cash.Proof.azr ℝ q2 q130)
                                           have q165 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q164 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 (w p))
                                           have q167 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p))
                                           have q168 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q167 q21
                                           have q169 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q168 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q19
                                           have q170 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q169 q17
                                           have q171 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q170 q15
                                           have q172 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q171 q13
                                           have q173 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q172 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q10
                                           have q174 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q173 q8
                                           have q175 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q174 q5
                                           have q176 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q175 (RankCircuits.Cash.Proof.normNeg _ _ _ q144 q145) (@RankCircuits.Cash.Proof.aj ℝ _ q126 _)
                                           have q177 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q176 (cast_w p)
                                           have q178 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q150 (@RankCircuits.Cash.Proof.azr ℝ q2 q126)
                                           have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q180 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q126) 1 RankCircuits.Cash.Proof.eps
                                           let q181 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q180
                                           have q182 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.azl ℝ q2 q181)
                                           have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q185 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q180
                                           have q186 := @RankCircuits.Cash.Proof.both ℝ _ q158 q185 (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 1, 0⟩ q157) q181 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q183 q184 q73
                                           have q187 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q158 q185)
                                           have q191 := fun (q1 : ¬0 < full p i) => have q136 := (@RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (full p i) 0
                                             (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q141 := (RankCircuits.Cash.Proof.certify _ _ _ _ q140 q136 :); have q142 := (RankCircuits.Cash.L.negD _ _ 5 q135
                                             (RankCircuits.Cash.L.packD _ _ q141) :); have q143 := (RankCircuits.Cash.L.intersect _ 5 6 (RankCircuits.Cash.L.packD _ _ q133) q142 :); have q162 := (fun (q128 : RankCircuits.Cash.L.D q130
                                             (nat_lit 1)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q131 q153 q154 q159 _ _ 6 _ q128 q143 q152 q160 (@Eq.refl Bool true) :); have q166 := (RankCircuits.Cash.L.intersect _ _ 5
                                             (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.packD _ _ q165) :); have q189 := (fun (q125 : RankCircuits.Cash.L.D q126 3) =>
                                             RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q127 q131 q178 q182 _ _ 4 7 q125 q166 (RankCircuits.Cash.L.packD _ _ q177) (RankCircuits.Cash.L.negD _ _ _ q186 q187) (@Eq.refl Bool true) :);
                                             (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q189) rfl :)
                                           exact Classical.byContradiction q191)

end Stage

/-- Count data, hitting at least one non-fog maximum. -/
@[ext] structure Shape (p : Stage) where
  n : Hue → ℕ
  le (i) : n i ≤ p.full i
  hit : ∃ i, i ≠ fog ∧ n i = p.full i

namespace Shape

open scoped Stage
variable {p : Stage} (s : Shape p)

theorem bound (i) : (s.n i : ℝ) ≤ p.spec := by
  exact_mod_cast (s.le i).trans (p.full_hi i)

theorem red_bound : (s.n red : ℝ) ≤ p.w := by exact_mod_cast s.le red
theorem blue_bound : (s.n blue : ℝ) ≤ 47*p.w := by exact_mod_cast s.le blue
theorem mark_bound : (s.n mark : ℝ) ≤ p.marker := by exact_mod_cast s.le mark

theorem w_le : p.w ≤ Hue.sum s.n := by
  obtain ⟨i,hi,h⟩ := s.hit
  apply (p.full_lo i).trans
  rw [← h]
  unfold Hue.sum
  cases i <;> omega

/-- Emitted bits, including fog, not counting catalysts. -/
def bits := Hue.sum s.n - p.w

theorem bits_add : s.bits + p.w = Hue.sum s.n := Nat.sub_add_cancel s.w_le

def finish (i : Hue) : Shape p where
  n := Function.update s.n i (p.full i)
  le j := by
    by_cases h : j = i
    · simp [h]
    simpa [h] using s.le j
  hit := by
    obtain ⟨j,hj,he⟩ := s.hit
    exact ⟨j,hj,by by_cases h : j = i <;> simp [h,he]⟩

open scoped Classical in
/-- Erase one count if feasible. -/
def erase (i : Hue) : Shape p :=
  let n := Function.update s.n i 0
  if h : ∃ j, j ≠ fog ∧ n j = p.full j then {
    n
    le j := by
      by_cases hj : j = i
      · simp [n,hj]
      simpa [n,hj] using s.le j
    hit := h
  } else s

theorem erase_off (i j) (h : j ≠ i) : (s.erase i).n j = s.n j := by
  unfold erase; dsimp; split <;> simp [h]

private theorem erases (i) (hi : s.n i < p.full i ∨ i = fog) :
    (s.erase i).n i = 0 := by
  obtain ⟨j,hj,h⟩ := s.hit
  have hj' : j ≠ i := by rintro rfl; rcases hi with hi | hi; exact hi.ne h; contradiction
  unfold erase
  dsimp
  rw [dif_pos ⟨j,hj,by simp [hj', h]⟩]
  simp

@[simp] theorem erase_fog : (s.erase fog).n fog = 0 := erases s fog (.inr rfl)

theorem erase_self (i) (hi : s.n i < p.full i) : (s.erase i).n i = 0 :=
  erases s i (.inl hi)

/-- Move: advance one count (possibly by zero). -/
structure Move (t : Shape p) (i : Hue) (k : ℕ) : Prop where
  off (j) : j ≠ i → t.n j = s.n j
  on : t.n i = s.n i + k

theorem finish_move (i) : s.Move (s.finish i) i (p.full i - s.n i) where
  off _ h := Function.update_of_ne h _ _
  on := (Function.update_self ..).trans (Nat.add_sub_of_le (s.le i)).symm

theorem fog_move : (s.erase fog).Move s fog (s.n fog) where
  off j h := (s.erase_off _ j h).symm
  on := by simp

variable {s t : Shape p} {i : Hue} {k : ℕ}

theorem Move.bits (h : s.Move t i k) : t.bits = s.bits + k := by
  have e := Hue.bump h.off h.on
  have := t.bits_add
  have := s.bits_add
  omega

theorem Move.le (h : s.Move t i k) : s.n i + k ≤ p.full i := h.on ▸ t.le i

theorem Move.lt (h : s.Move t i k) (hk : 0 < k) : s.n i < p.full i := by
  have := h.le; omega

theorem Move.k_le (h : s.Move t i k) : k ≤ p.spec :=
  (Nat.le_add_left _ _).trans (h.le.trans (p.full_hi i))

theorem Move.zero (h : s.Move t i 0) : t = s := by
  ext j
  by_cases hj : j = i
  · simp [hj,h.on]
  · exact h.off j hj

end Shape
end OAI.NumberTheory.EllipticRank.Geo
