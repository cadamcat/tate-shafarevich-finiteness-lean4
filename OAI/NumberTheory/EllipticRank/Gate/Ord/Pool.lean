-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Script
public import OAI.NumberTheory.EllipticRank.Gate.Bound

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Stage
variable (t : Stage) (r : Shard)

lemma vol_s : (t.S r).vol ≤ (t.I.G : ℝ)^2 := by
  rw [vol]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t.toDial
   let q3 : ℝ := Nat.cast q2.I.G
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := RankCircuits.Cash.Proof.pre t.ratio 1 RankCircuits.Cash.Proof.eps
   let q7 := RankCircuits.Cash.Proof.pre q3 1 q6
   let q8 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q9 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q6)
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q11) rfl
   have q13 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps))
   have q14 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q10 q12 q13
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 t.ratio) q15
   have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q16 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q18 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q17 (ratio_le t)
   have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q20 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q21 q20
   have q23 := RankCircuits.Cash.L.negD _ _ 5 q22 (RankCircuits.Cash.L.packD _ _ q18)
   have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) q20) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q5 q2.I.G)
   have q26 := fun (q4 : RankCircuits.Cash.L.D q8 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 6 5 1 q23 (RankCircuits.Cash.L.packD _ _ q24) (@RankCircuits.Cash.L.negD ℝ _ q8 _ 2 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) q20) q4) rfl
   have q27 := @RankCircuits.Cash.L.unpackD ℝ q5 q8 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q26)
   let q29 := RankCircuits.Cash.Proof.pre t.ratio 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2.k) 1 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2.n)⁻¹ 1 RankCircuits.Cash.Proof.eps)))
   let q30 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q31 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2.k) 1 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2.n)⁻¹ 1 RankCircuits.Cash.Proof.eps)))
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR t.ratio _ _ _ 1 q31) (@Eq.refl Bool true)
   have q33 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q35 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q35
   have q37 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q2.k)
   have q38 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log 2)
   have q39 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 RankCircuits.Cash.Proof.eps)
   have q40 := RankCircuits.Cash.Proof.preL (Nat.cast q2.k) _ _ _ 1 q39
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q37 q38 q41
   have q43 := @RankCircuits.Cash.Proof.normAtom ℝ q5 ((Nat.cast q2.n)⁻¹)
   have q44 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2.n)⁻¹ 1 RankCircuits.Cash.Proof.eps)
   have q45 := RankCircuits.Cash.Proof.preL (Real.log 2) _ _ _ 1 q44
   have q46 := RankCircuits.Cash.Proof.preL (Nat.cast q2.k) _ _ _ 1 q45
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 (@Eq.refl Bool true)
   have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q42 q43 q47
   have q49 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q48
   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2.k) 1 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2.n)⁻¹ 1 RankCircuits.Cash.Proof.eps))) (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q49 q50) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 (Dial.width_le q2)
   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2.k) 1 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2.n)⁻¹ 1 RankCircuits.Cash.Proof.eps))) (⟨0, 1, 0⟩)
     (⟨1, 0, 0⟩) rfl
   have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q53 q21 q20
   have q55 := RankCircuits.Cash.L.negD _ _ 5 q54 (RankCircuits.Cash.L.packD _ _ q52)
   let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q58 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q57
   have q59 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
   have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q61 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.azl ℝ q5 q57)
   have q62 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
   have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q63 q19 q20
   have q65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q15 q20
   have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q57 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 t.ratio) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normOne ℝ _) q63) (@RankCircuits.Cash.Proof.ajs ℝ _ q57 _)) (ratio_ge t)
   have q67 := RankCircuits.Cash.L.negD _ _ 5 q65 (RankCircuits.Cash.L.packD _ _ q66)
   have q69 := fun (q56 : RankCircuits.Cash.L.D q57 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q58 q59 q61 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q56 (RankCircuits.Cash.L.packD _ _ q62)
     (RankCircuits.Cash.L.negD _ _ 6 q64 q67) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
   have q71 := fun (q28 : RankCircuits.Cash.L.D q30 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 6 _ 1 q55 (RankCircuits.Cash.L.refute _ _ q69) (@RankCircuits.Cash.L.negD ℝ _ q30 _ 2 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) q20) q28) rfl
   have q72 := @RankCircuits.Cash.L.unpackD ℝ q5 q30 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q71)
   have q73 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ q42 q43 q47)
   have q74 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2.k) 1 (RankCircuits.Cash.Proof.pre (Real.log 2) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2.n)⁻¹ 1 RankCircuits.Cash.Proof.eps)))
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL t.ratio _ _ _ 1 q74) (@Eq.refl Bool true)
   have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 t.ratio) q73 q75
   have q77 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q11) rfl
   have q79 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q78
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps))
   have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q76 (RankCircuits.Cash.Proof.normNeg _ _ _ q79 q80) q81
   have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q84 q20
   have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q88 q20
   have q93 := fun (q1 : (¬t.ratio * Dial.width q2 ≤ q3 ^ 2 :)) => have q83 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q82 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q87 := (RankCircuits.Cash.L.negD _ _ 1 q86 (RankCircuits.Cash.L.packD _ _ q83) :); have q90 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29)) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ 2 q89 q87) :);
     have q91 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q72 q90 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q30 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q92 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 q91 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _
     (@Eq.refl Bool true)) q20) :); (RankCircuits.Cash.Proof.hfalse q92 :)
   exact Classical.byContradiction q93)

lemma vol_pair_eq : (t.Pair r).vol = 2*(t.S r).vol := by
  rw [two_mul]
  exact Gems.Shape.vol_prod ..

set_option maxHeartbeats 4000000 in
lemma vol_pair : (t.Pair r).vol ≤ (t.I.G : ℝ)^3 := by
  rw [vol_pair_eq]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : ℝ := Nat.cast t.I.G
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps
   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := RankCircuits.Cash.Proof.pre (Gems.Shape.vol (S t r)) 1 RankCircuits.Cash.Proof.eps
   let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
   let q13 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q11
   have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
   let q18 := RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps
   let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   have q20 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q20) rfl
   have q22 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q21)
   have q23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q5 t.I.G)
   have q25 := fun (q17 : RankCircuits.Cash.L.D q19 2) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ q6 _ q18 _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 2 1
     (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) 5 5 _ q22 (RankCircuits.Cash.L.packD _ _ q23) q17 rfl
   have q26 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
   have q27 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
   have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q21
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q20) rfl
   have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q29
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q3 ^ 3 :) q19 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18) q30 q31
   have q33 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Gems.Shape.vol (S t r))
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q10) rfl
   have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q33 q34
   let q36 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q10
   have q37 := @RankCircuits.Cash.Proof.aj ℝ q5 q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
   have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q35 q32 q37
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q18) (@Eq.refl Bool true)
   have q42 := @RankCircuits.Cash.Proof.aj ℝ q5 q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q18)
   have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q18) rfl
   have q47 := @RankCircuits.Cash.Proof.mulL ℝ _ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q18) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
     (RankCircuits.Cash.Proof.node q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18)) q45 q46 q37
   have q49 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q36
   have q50 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q19
   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := @RankCircuits.Cash.Proof.left1 ℝ _ q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18) q19 RankCircuits.Cash.Proof.z q36 q51 (@RankCircuits.Cash.Proof.azr ℝ q5 q36)
   let q53 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q19) 1 RankCircuits.Cash.Proof.eps
   have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q55 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
   let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.azl ℝ q5 q56)
   have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q61 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q59 q60 q61
   let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q64 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q65 := RankCircuits.Cash.Proof.node q63 q64
   have q66 := RankCircuits.Cash.L.negD _ _ _ q62 (@RankCircuits.Cash.L.topD ℝ q5 q65)
   have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := @RankCircuits.Cash.Proof.ajs ℝ q5 q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q28 (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q69) q70
   have q72 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q71 (vol_s t r)
   have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q7 q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q73 q74 q61
   have q76 := RankCircuits.Cash.L.negD _ _ 5 q75 (RankCircuits.Cash.L.packD _ _ q72)
   have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q78 := @RankCircuits.Cash.Proof.left1 ℝ _ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q7 RankCircuits.Cash.Proof.z q11 q77 (@RankCircuits.Cash.Proof.azr ℝ q5 q11)
   have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q81 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q79 (@RankCircuits.Cash.Proof.azl ℝ q5 q80)
   have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q84 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q85 := @RankCircuits.Cash.Proof.both ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q84 q80 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q82 q83 q61
   have q89 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q90 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q93 := RankCircuits.Cash.L.log2Upper _ _ q90 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q91 q92)
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q20 rfl
   have q95 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q95 rfl
   have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q96 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q98 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q89 q97 (RankCircuits.Cash.L.packD _ _ q93)
   have q99 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q98
   have q100 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨27317403231861623426799, 0, 892849999999⟩) rfl
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨27317403231861623426799, 0, 892849999999⟩) (⟨27317403231861623426799, 0, 892849999999⟩) q20 rfl
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨27317403231861623426799, 0, 892849999999⟩) (⟨0, 788213632716642, 17856⟩) q95 rfl
   have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q104 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q99 q100 q103
   let q105 := t.I.L
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q105 _ _ _ 2 2 q20) rfl
   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q105 2 RankCircuits.Cash.Proof.eps)
   have q108 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q107
   let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q105 4 RankCircuits.Cash.Proof.eps)
   have q110 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q109
   let q111 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
   have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q111 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q114 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
   let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   have q116 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.azr ℝ q5 q115)
   have q117 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q108 q110 q106 q112 q116
   have q118 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q117)
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q114) (@Eq.refl Bool true)
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q111) (@Eq.refl Bool true)
   have q121 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q114) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q111)
   have q122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q120 q121
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q105 _ _ _ 1 1 q20) rfl
   let q124 := RankCircuits.Cash.Proof.pre q105 1 RankCircuits.Cash.Proof.eps
   let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q124
   have q126 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q125
   let q127 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q125) 1 RankCircuits.Cash.Proof.eps
   have q128 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q127 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q127 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q130 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111)
   have q131 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q129 q130
   have q132 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q126 q108 q123 q128 q131
   have q133 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q132)
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q111) rfl
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q127) (@Eq.refl Bool true)
   have q136 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q111) (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q127)
   have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 q136
   have q138 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q118 q122) (RankCircuits.Cash.Proof.heqMul _ _ _ q133 q137) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q111 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q139 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q104 q138 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q105 _ _ _ 4 4 q20) rfl
   have q141 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q114 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q105 8 RankCircuits.Cash.Proof.eps)
   have q143 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q142
   have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q114 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q145 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q142) 1 RankCircuits.Cash.Proof.eps
   let q146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145
   have q147 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q144 (@RankCircuits.Cash.Proof.azl ℝ q5 q146)
   have q148 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q110 q143 q140 q141 q147
   have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q149 q61
   have q151 := RankCircuits.Cash.L.negD _ _ 4 q150 (RankCircuits.Cash.L.packD _ _ q148)
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q114) rfl
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
   let q154 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q145
   have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@RankCircuits.Cash.Proof.aj ℝ q5 q115 q154)
   have q156 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q27 q155 q151
   have q157 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q115 q154) RankCircuits.Cash.Proof.Kind.eq q156
   have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q114) rfl
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
   let q160 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q145
   have q161 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q114) q160
   have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q159 q161
   have q164 := RankCircuits.Cash.L.posScaleD _ _ _ _ q26 q45 (@RankCircuits.Cash.L.topD ℝ q5 q11)
   let q170 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q170
   let q179 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q127
   let q183 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q182 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q184 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q20 rfl
   have q186 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q187 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
   have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q20 rfl
   have q189 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q20 rfl
   have q191 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q192 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q90 q90 q26 q26 q190 q191
   have q193 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q192 q90 q187 q26 q188 q189
   have q194 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q193 q193 q184 q184 q185 q186
   have q195 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q196 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
   have q197 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q20 rfl
   have q199 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q194 q195 q196 q197 q198 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q201 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.azl ℝ q5 q125)
   have q202 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
   have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) q20 rfl
   have q204 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
   have q205 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q202 q203 (RankCircuits.Cash.L.packD _ _ q204)
   have q206 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
   have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have q208 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q207
   have q209 := @RankCircuits.Cash.Proof.ajs ℝ q5 q125 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
   have q210 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q105) q208 q209
   have q211 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q210 (And.left (Dial.pay t.toDial))
   have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q212 q61
   have q214 := RankCircuits.Cash.L.negD _ _ 5 q213 (RankCircuits.Cash.L.packD _ _ q211)
   have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q20 rfl
   have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q124) rfl
   have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q216 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q218 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q206 q217 q214
   have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q124 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q220 q61
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) q20 rfl
   have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q124) rfl
   have q224 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) q125
   have q225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q223 q224
   have q226 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q202 q225 (RankCircuits.Cash.L.negD _ _ _ q221 q218)
   have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q228 := @RankCircuits.Cash.Proof.left1 ℝ _ q182 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q182 q227 (@RankCircuits.Cash.Proof.azr ℝ q5 q182)
   have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q229 (@RankCircuits.Cash.Proof.azr ℝ q5 q182)
   have q232 := fun (q181 : RankCircuits.Cash.L.D q183 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q126 q199 q201 q230 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q125) q205 q226 q181 (@Eq.refl Bool true)
   have q233 := @RankCircuits.Cash.L.unpackD ℝ q5 q183 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q232)
   have q234 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl
   have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q127) rfl
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨32, 0, 0⟩) (⟨0, 192, 0⟩) q95 rfl
   let q237 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q127
   have q238 := @RankCircuits.Cash.Proof.aj ℝ q5 q237 (RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q236 q238
   have q240 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) q240 (@Eq.refl Bool true)
   have q242 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q237 (RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q239 q241 q242
   have q244 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q233 q234 q243
   let q246 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q171) 1 RankCircuits.Cash.Proof.eps
   let q247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
   let q248 := RankCircuits.Cash.Proof.pre q105 32 RankCircuits.Cash.Proof.eps
   let q249 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q248
   let q250 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q249) 1 RankCircuits.Cash.Proof.eps
   let q251 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250
   let q252 := RankCircuits.Cash.Proof.node q247 q251
   have q253 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q249
   have q254 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q171
   have q256 := RankCircuits.Cash.Proof.preB q105 _ _ _ 16 16 q20
   have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q256 rfl
   let q259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q105 16 RankCircuits.Cash.Proof.eps)
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q105 _ _ _ 8 8 q20) rfl
   have q266 := fun (q264 : RankCircuits.Cash.L.D q125 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q126 q199 q201 q230 _ _ _ _ q264 q205 q226 (@RankCircuits.Cash.L.topD ℝ q5 q183) rfl
   have q268 := fun (q263 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q123 _ _ _ (RankCircuits.Cash.L.refute _ _ q266) (RankCircuits.Cash.L.refute _ _ q266) q263 rfl
   have q270 := fun (q262 : RankCircuits.Cash.L.D q109 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q106 _ _ _ (RankCircuits.Cash.L.refute _ _ q268) (RankCircuits.Cash.L.refute _ _ q268) q262 rfl
   have q272 := fun (q261 : RankCircuits.Cash.L.D q142 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q140 _ _ _ (RankCircuits.Cash.L.refute _ _ q270) (RankCircuits.Cash.L.refute _ _ q270) q261 rfl
   have q274 := fun (q258 : RankCircuits.Cash.L.D q259 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q260 _ _ _ (RankCircuits.Cash.L.refute _ _ q272) (RankCircuits.Cash.L.refute _ _ q272) q258 rfl
   have q276 := fun (q255 : RankCircuits.Cash.L.D q249 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q257 _ _ _ (RankCircuits.Cash.L.refute _ _ q274) (RankCircuits.Cash.L.refute _ _ q274) q255 rfl
   have q277 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q105)
   have q278 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q277 q123
   have q279 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q278 q106
   have q280 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q279 q140
   have q281 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q280 q260
   have q282 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q281 q257
   have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q284 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q282 q283) (@RankCircuits.Cash.Proof.ajs ℝ _ q171 _)
   have q285 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q284 (And.left (And.right (Dial.pay t.toDial)))
   have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q287 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q170 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q288 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248) q171 q249 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q170) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q286 q287 q61
   have q289 := RankCircuits.Cash.L.negD _ _ 5 q288 (RankCircuits.Cash.L.packD _ _ q285)
   have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q291 := @RankCircuits.Cash.Proof.left1 ℝ _ q249 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q170) q171 RankCircuits.Cash.Proof.z q249 q290 (@RankCircuits.Cash.Proof.azr ℝ q5 q249)
   have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q293 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250)
   have q294 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q292 q293
   have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q246 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q296 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q297 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246
   have q298 := @RankCircuits.Cash.Proof.both ℝ _ q247 q251 q297 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q295 q296 q61
   have q300 := fun (q245 : RankCircuits.Cash.L.D q252 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q253 q254 q291 q294 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q276) (@RankCircuits.Cash.L.topD ℝ q5 q171) q289
     (RankCircuits.Cash.L.negD _ _ _ q298 q245) (@Eq.refl Bool true)
   have q301 := @RankCircuits.Cash.L.unpackD ℝ q5 q252 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q300)
   have q302 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q244 q301 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q247 q251 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q237 _ q247 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q237 q247) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q251) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q303 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q305 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q306 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q304 q305
   have q307 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q90 q306)
   have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q304 q308 q61
   have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q20 rfl
   have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q95 rfl
   have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q313 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q303 q312 (RankCircuits.Cash.L.negD _ _ 1 q309 q307)
   have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q315 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q314 q61
   have q316 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q315 q313)
   have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨27317403231861623426799, 0, 892849999999⟩) (⟨0, 27317403231861623426799, 892849999999⟩) q20 rfl
   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨27317403231861623426799, 0, 892849999999⟩) (⟨788213644088161, 0, 17856⟩) q95 rfl
   have q319 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q317 q318 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q320 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q316 q100 q319
   have q321 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 192, 0⟩)
     (⟨788213644088161, 0, 17856⟩) (⟨788213640659617, 0, 17856⟩) rfl
   let q322 := RankCircuits.Cash.Proof.node q237 q247
   have q323 := @RankCircuits.Cash.Proof.aj ℝ q5 q322 (RankCircuits.Cash.Proof.leaf ⟨788213640659617, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q324 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q321 q323
   let q325 := RankCircuits.Cash.Proof.node q322 (RankCircuits.Cash.Proof.leaf ⟨788213640659617, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q326 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 27317403231861623426799, 892849999999⟩ RankCircuits.Cash.Proof.eps) q325
   have q327 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q324 q326
   have q328 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 27317403231861623426799, 892849999999⟩ RankCircuits.Cash.Proof.eps) q325) (RankCircuits.Cash.Proof.node q251
     (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q329 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q327 q328
   have q330 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q302 q320 q329
   have q333 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 788213632716642, 17856⟩)
     (⟨788213640659617, 0, 17856⟩) (⟨7942975, 0, 17856⟩) rfl
   have q334 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q127 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q335 := @RankCircuits.Cash.Proof.right0 ℝ _ q237 q247 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q127) RankCircuits.Cash.Proof.z q247 q334 (@RankCircuits.Cash.Proof.azl ℝ q5 q247)
   have q336 := @RankCircuits.Cash.Proof.aj ℝ q5 q247 (RankCircuits.Cash.Proof.leaf ⟨7942975, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q337 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 q333 q336
   let q338 := RankCircuits.Cash.Proof.node q247 (RankCircuits.Cash.Proof.leaf ⟨7942975, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q339 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q337 (@RankCircuits.Cash.Proof.aj ℝ q5 q179 q338)
   let q340 := RankCircuits.Cash.Proof.node q179 q338
   have q341 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q339 (@RankCircuits.Cash.Proof.aj ℝ q5 q160 q340)
   have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨27317403231861623426799, 0, 892849999999⟩) (⟨0, 27317403231861623426799, 892849999999⟩) rfl
   have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q114 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q344 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨27317403231861623426799, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q114) (RankCircuits.Cash.Proof.leaf
     ⟨0, 27317403231861623426799, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q114) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q342 q343 q61
   let q345 := RankCircuits.Cash.Proof.node q160 q340
   have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q344 q341 (@RankCircuits.Cash.Proof.azl ℝ q5 q345)
   have q347 := @RankCircuits.Cash.Proof.aj ℝ q5 q345 (RankCircuits.Cash.Proof.node q251 (RankCircuits.Cash.Proof.node q56 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
   have q348 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q346 q347
   have q350 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q259
   have q351 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q145 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q353 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q259) 1 RankCircuits.Cash.Proof.eps
   let q354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q353
   have q355 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q352 (@RankCircuits.Cash.Proof.azl ℝ q5 q354)
   have q356 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q143 q350 q260 q351 q355
   have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q353 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q352 q357 q61
   have q359 := RankCircuits.Cash.L.negD _ _ 4 q358 (RankCircuits.Cash.L.packD _ _ q356)
   have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
   have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q353) rfl
   have q362 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q360 q361 (@RankCircuits.Cash.Proof.aj ℝ _ q146 _)
   have q363 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q27 q362 q359
   have q364 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q146 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q353)) RankCircuits.Cash.Proof.Kind.eq q363
   have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
   have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q353) rfl
   have q367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q366 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q368 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q353 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q369 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q353 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q370 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q369 q293
   have q371 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q350 q253 q257 q368 q370
   have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q373 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q369 q372 q61
   have q374 := RankCircuits.Cash.L.negD _ _ 4 q373 (RankCircuits.Cash.L.packD _ _ q371)
   have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q353) rfl
   have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
   have q377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q375 q376 (@RankCircuits.Cash.Proof.aj ℝ _ q354 _)
   have q378 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q27 q377 q374
   have q379 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q354 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q250)) RankCircuits.Cash.Proof.Kind.eq q378
   have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q353) rfl
   have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
   have q382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q380 q381 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q383 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q364 q367) (RankCircuits.Cash.Proof.heqMul _ _ _ q379 q382) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q353 _ _ (@Eq.refl Bool true)) q293) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q385 := RankCircuits.Cash.Proof.node q80 q64
   let q386 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q385
   have q389 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q390 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q389 q60 q61
   have q391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q308 q390 q61
   let q396 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.node q179 q247)
   have q397 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q15 q254 q50 q29 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q247) (@RankCircuits.Cash.Proof.both ℝ _ q84 _ q9 q247 _ q63 q63 q79
     (@RankCircuits.Cash.Proof.left1 ℝ _ q63 q297 q247 _ q63 q292 (@RankCircuits.Cash.Proof.azr ℝ _ q63)) (@RankCircuits.Cash.Proof.azl ℝ _ q63))
   have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) (@Eq.refl Bool true)
   have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q53) rfl
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q246) (@Eq.refl Bool true)
   have q405 := @RankCircuits.Cash.Proof.mulL ℝ _ q179 q247 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q63 q297 (RankCircuits.Cash.Proof.node q63 q297) q403 q404 (@RankCircuits.Cash.Proof.aj ℝ q5 q63 q297)
   have q406 := @RankCircuits.Cash.Proof.aj ℝ q5 q84 (RankCircuits.Cash.Proof.node q63 q297)
   have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q402 q405 q406
   have q408 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q297
   let q409 := RankCircuits.Cash.Proof.node q297 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q410 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q408 (@RankCircuits.Cash.Proof.aj ℝ q5 q63 q409)
   let q411 := RankCircuits.Cash.Proof.node q63 q409
   have q412 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q410 (@RankCircuits.Cash.Proof.aj ℝ q5 q84 q411)
   have q413 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q84 q411) q385
   have q414 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q412 q413
   have q416 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 248775⟩) rfl
   have q417 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q417 rfl
   have q419 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q419 (@Eq.refl Bool true)
   have q421 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q422 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q423 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q421 q422
   have q424 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q90 q195 q26 q197 q418 q420 q423 (@Eq.refl Bool true)
   have q425 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩)
     (⟨0, 17857, 0⟩) rfl
   have q426 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q421 q425 q61
   have q427 := RankCircuits.Cash.L.negD _ _ 1 q426 (RankCircuits.Cash.L.packD _ _ q424)
   have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q95 rfl
   have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q240 rfl
   have q430 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q428 q429 q430
   have q432 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q416 q431 q427
   have q433 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩)
     (⟨17857, 0, 248775⟩) rfl
   have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q308 q433 q61
   have q435 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q434 q432)
   have q436 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨7960832, 0, 17856⟩) rfl
   have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7960832, 0, 17856⟩) (⟨0, 7960832, 17856⟩) q95 rfl
   have q438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨7960832, 0, 17856⟩) (⟨32, 0, 0⟩) q240 rfl
   have q439 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 7960832, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q440 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q437 q438 q439
   have q441 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q435 q436 q440
   have q442 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 7960832, 17856⟩)
     (⟨0, 7942975, 17856⟩) rfl
   have q443 := @RankCircuits.Cash.Proof.aj ℝ q5 q297 (RankCircuits.Cash.Proof.leaf ⟨0, 7942975, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q444 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q442 q443
   let q445 := RankCircuits.Cash.Proof.node q297 (RankCircuits.Cash.Proof.leaf ⟨0, 7942975, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q446 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q444 (@RankCircuits.Cash.Proof.aj ℝ q5 q63 q445)
   let q447 := RankCircuits.Cash.Proof.node q63 q445
   have q448 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q446 (@RankCircuits.Cash.Proof.aj ℝ q5 q84 q447)
   have q449 := @RankCircuits.Cash.Proof.aj ℝ q5 q385 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q450 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q84 q447) (RankCircuits.Cash.Proof.node q385 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q448 q449 q450
   have q454 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨7942975, 0, 17856⟩)
     (⟨0, 7942975, 17856⟩) rfl
   have q456 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q295 q455 q61
   have q457 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q456 q61
   have q458 := @RankCircuits.Cash.Proof.both ℝ _ q160 q340 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q145) q447 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q454 q457 q61
   have q459 := @RankCircuits.Cash.Proof.right1 ℝ _ q84 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q145) q447) q345 RankCircuits.Cash.Proof.z q84 q458 (@RankCircuits.Cash.Proof.azr ℝ q5 q84)
   have q460 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q461 := @RankCircuits.Cash.Proof.right1 ℝ _ q80 q64 q56 RankCircuits.Cash.Proof.z q80 q460 (@RankCircuits.Cash.Proof.azr ℝ q5 q80)
   have q462 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q463 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q461 q462 (@RankCircuits.Cash.Proof.azr ℝ q5 q80)
   have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q296 q463 (@RankCircuits.Cash.Proof.azl ℝ q5 q80)
   have q465 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q459 q464 (@RankCircuits.Cash.Proof.aj ℝ q5 q84 q80)
   have q468 := fun (q1 : (¬2 * Gems.Shape.vol (S t r) ≤ q3 ^ 3 :)) => have q39 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q44 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q27 q43 (RankCircuits.Cash.L.packD _ _ q39) :); have q48 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q26 q47 q44 :); have q68 := (fun (q16 : RankCircuits.Cash.L.D q11 6) =>
     have q58 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q26 q45 q16 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q50 q52 q57 _ _ _ 7 q58 (RankCircuits.Cash.L.refute _ _ q25) q48 q66 (@Eq.refl Bool true) :) :); have q87 := (fun
     (q4 : RankCircuits.Cash.L.D q13 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 q78 q81 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q68) (@RankCircuits.Cash.L.topD ℝ q5 q7) q76 (RankCircuits.Cash.L.negD _ _ _ q85 q4)
     (@Eq.refl Bool true) :); have q88 := (@RankCircuits.Cash.L.unpackD ℝ q5 q13 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q87) :); have q168 := (fun (q166 : RankCircuits.Cash.L.D q7 6) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 q78 q81 _ _ 6 7 (RankCircuits.Cash.L.refute _ _ q68) q166 q76 (@RankCircuits.Cash.L.negD ℝ _ q13 _ 7 q85 (@RankCircuits.Cash.L.topD ℝ _ q13)) rfl :); have q173 := (fun
     (q169 : RankCircuits.Cash.L.D q171 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ 5 _ q169 (RankCircuits.Cash.L.packD _ _ q23) (RankCircuits.Cash.L.refute _ _ q168) rfl :); have q175 := (fun
     (q165 : RankCircuits.Cash.L.D q19 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q173) q165 rfl :); have q177 := (fun
     (q163 : RankCircuits.Cash.L.D q65 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q50 q52 q57 _ _ _ 6 q164 (RankCircuits.Cash.L.refute _ _ q175) q48 (@RankCircuits.Cash.L.negD ℝ _ q65 _ 5 q62 q163) rfl :);
     have q178 := (RankCircuits.Cash.L.negD _ _ _ q62 (RankCircuits.Cash.L.refute _ _ q177) :); have q180 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q179 q56) RankCircuits.Cash.Proof.Kind.gt q178 :);
     have q331 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q180 q330 (@RankCircuits.Cash.Proof.both ℝ _ q179 q56 _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q325 q179 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q179 q325) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ q251 _ q56 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q56 _) (@RankCircuits.Cash.Proof.aj ℝ _ q251 _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q332 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q157 q162) q331 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ _ q160 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q160 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q349 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q139 q332 q348 :); have q387 := (@RankCircuits.Cash.L.weaken ℝ _ q11 1 3 rfl (RankCircuits.Cash.L.refute _ _ q68) :);
     have q388 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q26 q45 q387 :); have q393 := (fun (q384 : RankCircuits.Cash.L.D q386 3) => RankCircuits.Cash.L.orClash _ _ _ _
     (@RankCircuits.Cash.L.prodLinked ℝ _ _ _ q11 q36 _ q80 q56 _ _ q90 q14 q49 q34 (@RankCircuits.Cash.Proof.aj ℝ _ _ q80) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q80 _ q56 q56 q91 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q56 q80 _ q56 q83
     (@RankCircuits.Cash.Proof.azl ℝ q5 q56)) (@RankCircuits.Cash.Proof.azl ℝ q5 q56))) q388 (RankCircuits.Cash.L.negD _ _ _ q391 q384) :); have q394 := (@RankCircuits.Cash.L.unpackD ℝ q5 q386 RankCircuits.Cash.Proof.Kind.eq
     (RankCircuits.Cash.L.refute _ _ q393) :); have q398 := (@RankCircuits.Cash.L.weaken ℝ _ q19 1 3 rfl (RankCircuits.Cash.L.refute _ _ q175) :); have q400 := (fun (q395 : RankCircuits.Cash.L.D q396 3) =>
     RankCircuits.Cash.L.orClash _ _ _ _ q397 q398 (@RankCircuits.Cash.L.negD ℝ _ q396 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ q9 _ q84 _ _ _ _ q82 (@RankCircuits.Cash.Proof.both ℝ _ q179 q247 q63 q297 _ _ _ q54 q295 q61) q61) q395) :);
     have q401 := (@RankCircuits.Cash.L.unpackD ℝ q5 q396 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q400) :); have q415 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q394
     (RankCircuits.Cash.Proof.heqMul _ _ _ q401 q407) q414 :); have q452 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q415 q441 q451 :);
     have q453 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q383 q452 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q84 q447 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q447) (@RankCircuits.Cash.Proof.aj ℝ _ q84 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q466 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q349 q453 q465 :); have q467 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 q466 q85 :);
     (RankCircuits.Cash.Proof.hfalse q467 :)
   exact Classical.byContradiction q468)
