-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Prices

/-!
# Trivial session

Calibrating the market clock by failure of a modular comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

/-- Real-part character. -/
def fourier (t : ℝ) : ℂ →+ UnitAddCircle :=
  (res.comp (AddMonoidHom.mulLeft t)).comp Complex.reAddGroupHom

lemma circle_le_one (x : UnitAddCircle) : ‖x‖ ≤ 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre |1| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|1|)) q4
   have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |1| 1 Cash.Proof.eps))
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
   have q9 := fun (q2 : @Eq ℝ (|1|) 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 q2
   have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q11
   have q13 := Cash.Proof.normSub _ _ _ _ _ q12 q5 (@Cash.Proof.aj ℝ _ _ _)
   have q15 := fun (q10 : @Eq ℝ (|1|) (-1)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 q10
   have q16 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 1))
   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q20 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q19
   have q21 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre |1| 1 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q21 rfl
   have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|1|)) q20 q22
   let q24 := Cash.Proof.pre ‖x‖ 1 Cash.Proof.eps
   have q25 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖x‖) q25
   have q27 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 (|1|) 2) q23) q26 (@Cash.Proof.aj ℝ _ _ _)
   have q28 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have q29 := @one_ne_zero _ _ _ (@NeZero.charZero_one _ _ q28)
   have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (@AddCircle.norm_le_half_period _ x q29)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q24) rfl
   have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
   have q34 := Cash.Proof.hmul _ _ _ _ _ q30 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q33
   have q35 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q34 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q24) rfl
   have q39 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q24)
   have q41 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q42 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |1| 1 Cash.Proof.eps))
   have q44 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |1| 1 Cash.Proof.eps)))
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q42 q43) q41 q44
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q51 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl) q50
   have q52 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q51 q34 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q53 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |1| 1 Cash.Proof.eps))
   have q55 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |1| 1 Cash.Proof.eps)))
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q53 q54) q41 q55
   have q59 := fun (q1 : ¬‖x‖ ≤ 1) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖x‖) q12 (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :);
     have q40 := (Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q39) :); have q46 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q35 q40 q45 :); have q48 := (fun
     (q17 : @Cash.Proof.Holds ℝ _ Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |1| 1 Cash.Proof.eps)))) =>
     have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q46 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q47 :) :); have q49 := (Or.resolve_left
     (Or.imp q9 q15 (And.right q16)) q48 :); have q57 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q52 q40 q56 :); have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q57 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q58 :)
   exact Classical.byContradiction q59)

lemma admits_trivial (χ : K →+ UnitAddCircle) : Admits (trivAV K) χ 0 := by
  intro z
  rcases eq_or_ne z 0 with rfl|h
  · simp
  simpa [trivAV,h] using circle_le_one (χ z)

lemma fourier_test : 1/8 < ‖fourier (1/3) 1‖ := by
  change 1/8 < ‖((1/3 * (1:ℂ).re : ℝ) : UnitAddCircle)‖
  rw [AddCircle.norm_eq]
  norm_num

def Market.cold (P : Market V S) : Session P ℂ where
  v := trivAV ℂ
  na := true
  k := 0
  knn := le_rfl
  kle := P.μpos.le
  nat := by
    intro _ n
    rcases eq_or_ne n 0 with rfl|h <;> simp [trivAV, *]
  arch := by simp
  test := ⟨_, admits_trivial _, fourier_test⟩


namespace Pattern

def asTensor (D : Pattern V) (K : Type) [Field K] : D.Y → K :=
  fun y => D.pat y

lemma nz (D : Pattern V) (K : Type) [Field K] : D.asTensor K ≠ 0 := by
  obtain ⟨y,h⟩ := D.hits
  exact Function.ne_iff.mpr ⟨y, by simp [asTensor,h]⟩

def place (D : Pattern V) (K : Type) [Field K] (i : V → S) : Goods S K :=
  pack (D.L.map i) (D.nz K)

end Pattern

open Modular

lemma error_dilate {d : ℕ} {x y : ℚ}
    (h : ‖res ((2^d)⁻¹ * x) - resQ y‖ ≤ err (2*d)) :
    Error d (x - 2^d * y) := by
  let z := (2^d)⁻¹ * (x:ℝ) - y
  have hz : ‖(z : UnitAddCircle)‖ ≤ err (2*d) := by
    change ‖res (_ - _)‖ ≤ _
    rw [map_sub]
    exact h
  rw [UnitAddCircle.norm_eq] at hz
  refine ⟨round z, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hz (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have q6 := fun (q3 : @LE.le ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                 (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                                               have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q8
                                               have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                               have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
                                               have q13 := fun (q7 : @LT.lt ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q7
                                               have q14 := Or.imp q6 q13 (And.left (@Cash.Rules.powFacts ℝ q4 2 d))
                                               have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (2 ^ d) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ d)) q16
                                               have q18 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (2 ^ d) 1 Cash.Proof.eps))
                                               have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q17 q18
                                               have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q24 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q23
                                               have q25 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q27 := fun (q1 : @Not (@LE.le ℝ _ 0 (2 ^ d))) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q22 := (fun
                                                 (q15 : @Cash.Proof.Holds ℝ _ Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (2 ^ d) 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q15 q20 q16) :);
                                                 have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left q14 q22) q24 q25 :); (Cash.Proof.hfalse q26 :)
                                               exact Classical.byContradiction q27) : (0:ℝ) ≤ 2^d)
  rw [err, two_mul, pow_add, mul_inv, mul_inv_cancel_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                have q6 := fun (q3 : @LT.lt ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                  (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                                                                have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q8
                                                                have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
                                                                have q13 := fun (q7 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                                                                have q14 := And.left (And.right (@Cash.Rules.powFacts ℝ q4 2 d))
                                                                let q16 : ℝ := Cash.Proof.pre (2 ^ d) 1 Cash.Proof.eps
                                                                have q17 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ d)) q17
                                                                have q19 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                                have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q18 q19
                                                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                                                                have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                                                                have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                have q28 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q27
                                                                have q29 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q31 := fun (q1 : @Not (@Ne ℝ (2 ^ d) 0)) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 (Classical.byContradiction q1) :);
                                                                  have q24 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q21 q22) q23 :); have q26 := (fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)) =>
                                                                  Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q15 q24 q17) :); have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q6 q13 q14) q26) q28 q29 :);
                                                                  (Cash.Proof.hfalse q30 :)
                                                                exact Classical.byContradiction q31))] at hh
  rw [← abs_of_pos (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q6 := fun (q3 : @LT.lt ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                        have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q8
                        have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                        have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
                        have q13 := fun (q7 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                        have q14 := And.left (And.right (@Cash.Rules.powFacts ℝ q4 2 d))
                        let q16 : ℝ := Cash.Proof.pre (2 ^ d) 1 Cash.Proof.eps
                        have q19 := fun (q17 : @LE.le ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q17
                        have q22 := fun (q20 : @LT.lt ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q20
                        have q23 := Or.imp q19 q22 (And.left (@Cash.Rules.powFacts ℝ q4 2 d))
                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q26 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q25
                        have q27 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q29 := fun (q24 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                          have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q26 q27 :); (Cash.Proof.hfalse q28 :)
                        have q30 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ d)) q30
                        have q32 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                        have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q31 q32
                        have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                        have q40 := fun (q1 : @Not (@LT.lt ℝ _ 0 (2 ^ d))) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (Cash.Proof.negLT _ _ _ q1) :); have q35 := (Cash.Proof.heq _ _
                          (Or.resolve_right q23 q29) q34 q30 :); have q38 := (fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)) => have q37 := (Cash.Proof.hadd _ _ _ _ _ q15
                          (Cash.Proof.heqMul _ _ _ q35 q36) q30 :); (Cash.Proof.hfalse q37 :) :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q6 q13 q14) q38) q26 q27 :); (Cash.Proof.hfalse q39 :)
                        exact Classical.byContradiction q40) : (0:ℝ) < 2^d), ← abs_mul] at hh

  have e : 2^d * (z - round z) = x - 2^d * (y:ℝ) - 2^d * round z := by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q3 : ℝ := 2 ^ d
                                                                        let q4 := q3 * (z - Int.cast (round z))
                                                                        let q5 := Rat.cast x - q3 * Rat.cast y - q3 * Int.cast (round z)
                                                                        let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                        let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                        have q9 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q9
                                                                        let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q10 (@Cash.Proof.azl ℝ q7 q11)
                                                                        have q14 := fun (q6 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q6
                                                                        let q16 := q3⁻¹
                                                                        have q17 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q16)
                                                                        let q18 := Cash.Proof.pre q16 1 Cash.Proof.eps
                                                                        have q19 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q18)
                                                                        have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                                        have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q17 q20
                                                                        have q22 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q3 1 q18) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q21 q22) (@Cash.Proof.aj ℝ _ _ _)
                                                                        have q25 := fun (q15 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q15
                                                                        have q26 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q3))
                                                                        have q30 := fun (q28 : @LT.lt ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3)
                                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q28
                                                                        have q32 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                        have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 2) q32
                                                                        have q34 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                        have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q33 q34
                                                                        have q37 := fun (q31 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q31
                                                                        have q38 := And.left (And.right (@Cash.Rules.powFacts ℝ q7 2 d))
                                                                        have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                        have q41 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q40
                                                                        have q42 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                        have q44 := fun (q39 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                                          have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q41 q42 :); (Cash.Proof.hfalse q43 :)
                                                                        have q45 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q47 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq q11) => have q46 := (Cash.Proof.hadd _ _ _ _ _ q27 (Or.resolve_right (Or.imp q30 q37 q38) q44) q45 :);
                                                                          (Cash.Proof.hfalse q46 :)
                                                                        have q48 := Or.resolve_left (Or.imp q14 q25 (And.right (And.right q26))) q47
                                                                        let q49 : ℝ := Cash.Proof.pre (Rat.cast x) 1 Cash.Proof.eps
                                                                        have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q49) rfl
                                                                        have q51 := Cash.Proof.preL q16 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q49)
                                                                        have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q51) (@Eq.refl Bool true)
                                                                        let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                                                        let q54 := Cash.Proof.pre q16 1 q49
                                                                        let q55 := Cash.Proof.pre q3 1 q54
                                                                        let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                                                                        have q57 := Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ q7 q53 q56)
                                                                        let q59 : ℝ := Cash.Proof.pre (Rat.cast y) 1 Cash.Proof.eps
                                                                        have q60 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q59)
                                                                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                                        have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 (Rat.cast y)) q61
                                                                        let q63 := Cash.Proof.pre q3 1 q59
                                                                        have q64 := @Cash.Proof.cLeaf ℝ q7 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Rat.cast x)) (Cash.Proof.normNeg _ _ _ q62 q64) (@Cash.Proof.aj ℝ _ q53 _)
                                                                        let q66 : ℝ := Cash.Proof.pre (Int.cast (round z)) 1 Cash.Proof.eps
                                                                        have q67 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q66)
                                                                        have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                                                        have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 (Int.cast (round z))) q68
                                                                        let q70 := Cash.Proof.pre q3 1 q66
                                                                        have q71 := @Cash.Proof.cLeaf ℝ q7 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q72 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q69 q71) (@Cash.Proof.left1 ℝ _ q53 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q53 _))
                                                                        have q73 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (Rat.cast y)) q73
                                                                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                                                        let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                                                        have q77 := @Cash.Proof.normMul ℝ _ q16 (Rat.cast x) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q53 q76 (@Cash.Proof.normAtom ℝ q7 q16) (@Cash.Proof.normAtom ℝ q7
                                                                          (Rat.cast x)) q75
                                                                        let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                                        have q79 := Cash.Proof.normSub _ _ _ _ _ q77 q74 (@Cash.Proof.aj ℝ q7 q76 q78)
                                                                        have q80 := @Cash.Proof.cLeaf ℝ q7 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast (round z))) q80
                                                                        have q82 := @Cash.Proof.aj ℝ q7 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
                                                                        have q83 := @Cash.Proof.aj ℝ q7 q76 (Cash.Proof.node q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66))
                                                                        have q84 := Cash.Proof.normSub _ _ _ _ _ q79 q81 (Cash.Proof.left1 _ _ _ _ _ q82 q83)
                                                                        have q85 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q54 q54 1 (@Cash.Proof.epsL ℝ q7 q54)
                                                                        have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
                                                                        have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 rfl
                                                                        have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 rfl
                                                                        let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
                                                                        let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
                                                                        have q91 := Cash.Proof.mulR _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ q7 q89 q90)
                                                                        let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                                                        have q93 := @Cash.Proof.ajs ℝ q7 q92 (Cash.Proof.node q89 q90)
                                                                        have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q84 (Cash.Proof.mulR _ _ _ _ _ _ q86 q91 q93)
                                                                        have q95 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q96 := @Cash.Proof.cLeaf ℝ q7 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q97 := @Cash.Proof.cLeaf ℝ q7 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q98 := @Cash.Proof.both ℝ _ q89 q90 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q97
                                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                        have q99 := Cash.Proof.both _ _ _ _ _ _ _ q98 q95 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                        have q100 := Cash.Proof.normSub _ _ _ _ _ q72 (Cash.Proof.normNeg _ _ _ q94 q99) (@Cash.Proof.right0 ℝ _ _ q56 _ q53 _ (@Cash.Proof.left1 ℝ _ q53 _ _ _ q53 q98
                                                                          (@Cash.Proof.azr ℝ _ q53)) (@Cash.Proof.aj ℝ q7 q53 q56))
                                                                        have q101 := fun (q58 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q100 q58
                                                                        have q103 := @Cash.Proof.cLeaf ℝ q7 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q104 := Cash.Proof.both _ _ _ _ _ _ _ q103 q98 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                        let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                                                                        have q106 := Cash.Proof.right1 _ _ _ _ _ q98 (@Cash.Proof.azr ℝ q7 q105)
                                                                        have q107 := Cash.Proof.left0 _ _ _ _ _ q106 (@Cash.Proof.aj ℝ q7 q105 q92)
                                                                        have q108 := Cash.Proof.normSub _ _ _ _ _ q94 (Cash.Proof.normNeg _ _ _ q72 q104) q107
                                                                        have q109 := fun (q102 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ q108 q102
                                                                        have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q49) rfl
                                                                        have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q55) (@Eq.refl Bool true)
                                                                        have q113 := @Cash.Proof.mulL ℝ _ q53 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q105 q92 (Cash.Proof.node q105 q92) q111 q112 (@Cash.Proof.aj ℝ q7 q105 q92)
                                                                        have q114 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q48 q57) q113
                                                                        have q115 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                        have q116 := Cash.Proof.both _ _ _ _ _ _ _ q103 q115 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                        have q118 := fun (q110 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q53 q56)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q110 q114 q116)
                                                                        have q121 := fun (q1 : ¬q4 = q5) => have q119 := (Or.resolve_left (Or.imp q101 q109 (Cash.Proof.neCases _ _ _ q1)) q118 :); have q120 := (Cash.Proof.hadd _ _ _ _ _
                                                                          (Cash.Proof.heqMul _ _ _ q48 q57) q119 q116 :); (Cash.Proof.hfalse q120 :)
                                                                        exact Classical.byContradiction q121)
  rw [e, abs_of_pos (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q6 := fun (q3 : @LT.lt ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                         have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q8
                         have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
                         have q13 := fun (q7 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                         have q14 := And.left (And.right (@Cash.Rules.powFacts ℝ q4 2 d))
                         let q16 : ℝ := Cash.Proof.pre (2 ^ d) 1 Cash.Proof.eps
                         have q19 := fun (q17 : @LE.le ℝ _ 0 (2 ^ d)) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q17
                         have q22 := fun (q20 : @LT.lt ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q20
                         have q23 := Or.imp q19 q22 (And.left (@Cash.Rules.powFacts ℝ q4 2 d))
                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                         have q26 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q25
                         have q27 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q29 := fun (q24 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                           have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q26 q27 :); (Cash.Proof.hfalse q28 :)
                         have q30 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ d)) q30
                         have q32 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                         have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q31 q32
                         have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                         have q40 := fun (q1 : @Not (@LT.lt ℝ _ 0 (2 ^ d))) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (Cash.Proof.negLT _ _ _ q1) :); have q35 := (Cash.Proof.heq _ _
                           (Or.resolve_right q23 q29) q34 q30 :); have q38 := (fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)) => have q37 := (Cash.Proof.hadd _ _ _ _ _ q15
                           (Cash.Proof.heqMul _ _ _ q35 q36) q30 :); (Cash.Proof.hfalse q37 :) :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Or.resolve_left (Or.imp q6 q13 q14) q38) q26 q27 :); (Cash.Proof.hfalse q39 :)
                         exact Classical.byContradiction q40) : (0:ℝ) < 2^d)] at hh
  apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact hh

namespace Market

variable [Fintype V] [Nonempty V]

lemma detect (P : Market V S) (D : Pattern V) (n : ℕ)
    (hq : P.cold.raw ((D.place ℂ P.inc)^n) + P.μ * (2*(P.c*n:ℕ)) * log 2 ≤ P.m * n) :
    Approx (P.c*n) ((3*P.c + P.C)*n) (n/P.c)
      (D.L.pow n) (D.rat n) (P.L.pow n) (P.rat n) := by
  classical
  let T := tpow (D.asTensor ℂ) n
  let M := D.L.pow n
  rw [Pattern.place, pack_pow, Session.raw_pack] at hq
  have e : (D.L.map P.inc).pow n = M.map P.inc := (Layout.map_pi ..).symm
  rw [e] at hq
  let g (a : (Fin n → D.Y) × (Fin n → D.Y)) := if a.1 = a.2 then (1:ℕ) else 0
  have hg : Box ((M.map P.inc).prod (M.map P.inc)) g :=
    box_eq (M := M.map P.inc) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)

  let d := P.c*n
  let χ := fourier ((2^d)⁻¹)
  have ht : T ≠ 0 := tpow_ne_zero (D.nz ℂ) n
  have hs := P.cold.ask ht hg (admits_trivial χ) (2*d)
  obtain ⟨f,hf,he⟩ := hs.answer (n := n) (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := Session.q (cold P) (Layout.map M P.inc) T + (cold P).k * 0
                                              let q3 := P.μ
                                              let q4 := q3 * Nat.cast (2 * d) * log 2
                                              let q5 := P.m
                                              let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q7 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
                                              have q8 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q6 q5 _ _ _ 1 q7) rfl
                                              have q9 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q8
                                              let q10 : ℝ := Nat.cast P.c
                                              let q11 := Cash.Proof.pre q10 (nat_lit 1) Cash.Proof.eps
                                              have q12 := @Cash.Proof.preR _ q6 (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q11)
                                              have q13 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                              have q14 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q10) (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q13
                                              have q15 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast n) 1 q11)
                                              have q16 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q15 (@Eq.refl Bool true)
                                              have q17 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (Eq.trans (@Cash.Rules.castNatMul ℝ q6 P.c n) q14) q16
                                              have q18 := @Cash.Proof.preL _ q6 q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q11)
                                              have q19 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preR _ q6 (Nat.cast n) _ _ _ 1 q18) (@Eq.refl Bool true)
                                              have q20 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q17 q19
                                              have q21 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                              have q22 := @Cash.Proof.preL _ q6 q3 _ _ _ 1 (@Cash.Proof.preL _ q6 q10 _ _ _ 1 q21)
                                              have q23 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL _ q6 (Nat.cast n) _ _ _ 1 q22) rfl
                                              have q24 := @Cash.Proof.normMul _ q6 _ _ _ _ _ q20 (@Cash.Proof.normAtom ℝ q6 (log 2)) q23
                                              let q25 := Session.q (cold P) (Layout.map M P.inc) (tpow (Pattern.asTensor D ℂ) n)
                                              let q26 := Cash.Proof.pre q25 (nat_lit 1) Cash.Proof.eps
                                              let q27 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q26
                                              let q28 := Cash.Proof.pre (Nat.cast n) (nat_lit 1) (Cash.Proof.pre q3 (nat_lit 1) (Cash.Proof.pre q10 (nat_lit 1) (Cash.Proof.pre (log (OfNat.ofNat (nat_lit 2))) (nat_lit 1) Cash.Proof.eps)))
                                              let q29 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q28
                                              have q30 := @Cash.Proof.normAdd _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q25) q24 (@Cash.Proof.aj ℝ q6 q27 q29)
                                              have q31 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q32 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                              let q34 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
                                              have q35 := @Cash.Proof.both ℝ q6 q27 q29 q33 q34 Cash.Proof.z Cash.Proof.z Cash.Proof.z q31 q32 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                              let q36 := Cash.Proof.pre q5 (nat_lit 1) (Cash.Proof.pre (Nat.cast n) (nat_lit 1) Cash.Proof.eps)
                                              let q37 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q36
                                              have q38 := @Cash.Proof.ajs ℝ q6 q37 (Cash.Proof.node q33 q34)
                                              have q39 := @Cash.Proof.normSub _ q6 _ _ _ _ _ q9 (@Cash.Proof.normNeg _ q6 _ _ _ q30 q35) q38
                                              have q40 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q39 hq
                                              have q41 := @Cash.Proof.mzr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (cold P).k 1 Cash.Proof.eps))
                                              have q42 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 ((cold P).k)) (@Cash.Proof.normZero ℝ q6) q41
                                              have q43 := @Cash.Proof.normAdd _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q25) q42 (@Cash.Proof.azr ℝ q6 q27)
                                              have q44 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatMul ℝ q6 P.c n) q14) q16
                                              have q45 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Eq.trans (@Cash.Rules.castNatMul ℝ q6 2 d) q44) q19
                                              have q46 := @Cash.Proof.normMul _ q6 _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q6 (log 2)) q23
                                              let q47 := Cash.Proof.node q27 q29
                                              have q48 := @Cash.Proof.normAdd ℝ q6 q2 q4 q27 q29 q47 q43 q46 (@Cash.Proof.aj ℝ q6 q27 q29)
                                              have q49 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                              have q50 := @Cash.Proof.normAdd _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) (@Cash.Proof.normOne ℝ q6) q49
                                              let q51 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
                                              have q52 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
                                              let q53 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q51
                                              have q54 := @Cash.Proof.mulR _ q6 _ _ _ _ _ _ q52 q8 (@Cash.Proof.ajs ℝ q6 q53 q37)
                                              have q55 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q50 q54
                                              have q56 := @Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q57 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              let q58 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q36
                                              let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                                              have q60 := @Cash.Proof.both ℝ q6 q37 q53 q58 q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                              have q61 := @Cash.Proof.aj ℝ q6 q47 (Cash.Proof.node q58 q59)
                                              have q62 := @Cash.Proof.normSub _ q6 _ _ _ _ _ q48 (@Cash.Proof.normNeg _ q6 _ _ _ q55 q60) q61
                                              have q64 := @Cash.Proof.normNeg _ q6 _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                              have q65 := @Cash.Proof.normSub ℝ q6 q5 0 q53 Cash.Proof.z q53 (@Cash.Proof.normAtom ℝ q6 q5) q64 (@Cash.Proof.azr ℝ q6 q53)
                                              have q66 := @Cash.Proof.certify ℝ q6 Cash.Proof.Kind.gt 0 q5 q53 q65 (@Tune.mpos V P.toTune)
                                              have q67 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q68 := @Cash.Proof.left1 ℝ q6 q58 q59 q53 Cash.Proof.z q58 q67 (@Cash.Proof.azr ℝ q6 q58)
                                              have q69 := @Cash.Proof.left1 ℝ q6 q47 (Cash.Proof.node q58 q59) q53 q58 (Cash.Proof.node q47 q58) q68 (@Cash.Proof.aj ℝ q6 q47 q58)
                                              have q70 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q71 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                              have q72 := @Cash.Proof.both ℝ q6 q33 q34 q27 q29 Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                              have q73 := @Cash.Proof.both ℝ q6 (Cash.Proof.node q33 q34) q37 q47 q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q72 q56 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                              have q75 := fun (q1 : ¬q2 + q4 < q5 * (Nat.cast n + 1)) => have q63 := (@Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q62 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                have q74 := (@Cash.Proof.hadd _ q6 _ Cash.Proof.Kind.gt _ _ _ q40 (@Cash.Proof.hadd _ q6 _ _ _ _ _ q63 q66 q69) q73 :); (@Cash.Proof.hfalse _ q6 q74 :)
                                              exact Classical.byContradiction q75))
  have hm : Small d ((2:ℚ)^d) := (Whole.two_pow d).small (by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 : ℚ := 2 ^ d
                                                              let q4 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                                              let q5 := P.c * n
                                                              let q6 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                                                              have q7 := @Cash.Proof.cLeaf ℚ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℚ q4 (|q2|)) q7
                                                              let q9 : ℚ := Cash.Proof.pre (2 ^ q5) 1 Cash.Proof.eps
                                                              let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                              let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                              have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q4 (2 ^ q5)) q8 (@Cash.Proof.ajs ℚ q4 q10 q11)
                                                              have q14 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q3
                                                              have q16 := @Cash.Proof.cLeaf ℚ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q17 := @Cash.Proof.normNeg ℚ _ (2 ^ q5) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (@Cash.Proof.normAtom ℚ q4 (2 ^ q5)) q16
                                                              have q18 := @Cash.Proof.ajs ℚ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q11
                                                              have q20 := fun (q15 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q8 q18) q15
                                                              have q21 := And.right (And.right (@Cash.Rules.abs_rule ℚ q4 q2))
                                                              have q24 := @Cash.Proof.cLeaf ℚ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q25 := Cash.Proof.both _ _ _ _ _ _ _ q24 q16 (@Cash.Proof.azl ℚ q4 Cash.Proof.z)
                                                              have q31 := fun (q29 : @LT.lt ℚ _ 0 (2 ^ q5)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℚ _ _ _ q10 _ q10 (@Cash.Proof.normAtom ℚ q4 (2 ^ q5))
                                                                (@Cash.Proof.normNeg ℚ _ _ _ _ (@Cash.Proof.normZero ℚ _) (@Cash.Proof.azl ℚ q4 Cash.Proof.z)) (@Cash.Proof.azr ℚ _ q10)) q29
                                                              have q33 := @Cash.Proof.cLeaf ℚ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                              have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℚ q4 2) q33
                                                              have q35 := @Cash.Proof.azl ℚ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                              have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℚ q4) q34 q35
                                                              have q38 := fun (q32 : @LE.le ℚ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 q32
                                                              have q39 := And.left (And.right (@Cash.Rules.powFacts ℚ q4 2 q5))
                                                              have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℚ q4 Cash.Proof.eps) rfl
                                                              have q42 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℚ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℚ q4 (⟨2, 0, 0⟩) rfl) q41
                                                              have q43 := @Cash.Proof.cLeaf ℚ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                              have q45 := fun (q40 : Cash.Proof.Holds (K := ℚ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                                have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q42 q43 :); (Cash.Proof.hfalse q44 :)
                                                              have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℚ q4 q9) (@Eq.refl Bool true)
                                                              have q47 := @Cash.Proof.hmul ℚ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) (Or.resolve_right
                                                                (Or.imp q31 q38 q39) q45) (@Cash.Proof.hpos ℚ q4 (⟨2, 0, 0⟩) rfl) q46
                                                              have q48 := @Cash.Proof.aLeaf ℚ q4 q9 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q49 := @Cash.Proof.aj ℚ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) q10
                                                              have q52 := fun (q1 : ¬|q2| ≤ q2) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℚ _ _ _ _ _ _ (@Cash.Proof.normAtom ℚ q4 (|q2|)) q17
                                                                (@Cash.Proof.aj ℚ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q27 := (fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q11 q10)) => Cash.Proof.hfalse
                                                                (Cash.Proof.hadd _ _ _ _ _ q22 q23 q25) :); have q28 := (Or.resolve_left (Or.imp q14 q20 (And.right q21)) q27 :);
                                                                have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q47 (Cash.Proof.left1 _ _ _ _ _ q48 q49) :); have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q50
                                                                (@Cash.Proof.both ℚ _ q11 _ _ q10 _ _ _ q24 (@Cash.Proof.cLeaf ℚ _ q9 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℚ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q51 :)
                                                              exact Classical.byContradiction q52))
  refine ⟨_, ((Pure.const _ hm).mix.mul hf).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := Pattern.C P.toPattern
                                                      let q3 := 2 * d + q2 * n
                                                      let q4 := d + q3
                                                      let q5 := P.c
                                                      let q6 := 3 * q5 + q2
                                                      let q7 := q6 * n
                                                      let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      let q9 : ℝ := Nat.cast q5
                                                      let q10 : ℝ := Cash.Proof.pre (Nat.cast n) (nat_lit 1) Cash.Proof.eps
                                                      have q11 := @Cash.Proof.preL _ q8 q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
                                                      have q12 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                      have q13 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) q12
                                                      let q14 := Cash.Proof.pre q9 (nat_lit 1) q10
                                                      have q15 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q14) (@Eq.refl Bool true)
                                                      have q16 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (Eq.trans (@Cash.Rules.castNatMul ℝ q8 q5 n) q13) q15
                                                      let q17 : ℝ := Nat.cast q2
                                                      have q18 := @Cash.Proof.preL _ q8 q17 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
                                                      have q19 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                      have q20 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q17) (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) q19
                                                      let q21 := Cash.Proof.pre q17 (nat_lit 1) q10
                                                      let q22 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q21
                                                      have q23 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14) q22
                                                      have q24 := @Cash.Proof.normAdd _ q8 _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q8 2 d) q16) (Eq.trans (@Cash.Rules.castNatMul ℝ q8 q2 n) q20) q23
                                                      have q25 := Eq.trans (@Cash.Rules.castNatAdd ℝ q8 (2 * d) (q2 * n)) q24
                                                      have q26 := @Cash.Proof.aLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                      let q27 := Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 0 } q14
                                                      have q28 := @Cash.Proof.right1 _ q8 _ _ _ _ _ q26 (@Cash.Proof.aj ℝ q8 q22 q27)
                                                      have q29 := @Cash.Proof.normAdd _ q8 _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q8 q5 n) q13) q25 q28
                                                      let q30 : ℝ := Nat.cast q4
                                                      let q31 := Cash.Proof.node q22 q27
                                                      have q32 := @Eq.trans ℝ q30 (Nat.cast d + Nat.cast q3) q31 (@Cash.Rules.castNatAdd ℝ q8 d q3) q29
                                                      have q33 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q9 1 Cash.Proof.eps)
                                                      have q34 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q33 rfl
                                                      have q35 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 q9) q34
                                                      let q36 := Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre q9 (nat_lit 1) Cash.Proof.eps)
                                                      let q37 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre q17 (nat_lit 1) Cash.Proof.eps)
                                                      have q38 := @Cash.Proof.normAdd _ q8 _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q8 3 q5) q35) (@Cash.Proof.normAtom ℝ q8 q17) (@Cash.Proof.ajs ℝ q8 q36 q37)
                                                      have q39 := Eq.trans (@Cash.Rules.castNatAdd ℝ q8 (3 * q5) q2) q38
                                                      have q40 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q11 rfl
                                                      have q41 := @Cash.Proof.mulL ℝ q8 q37 q36 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q22 q27 q31 q19 q40 (@Cash.Proof.aj ℝ q8 q22 q27)
                                                      have q42 := @Cash.Proof.normMul ℝ q8 (Nat.cast q6) (Nat.cast n) (Cash.Proof.node q37 q36) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q31 q39 (@Cash.Proof.normAtom ℝ q8 (Nat.cast n)) q41
                                                      let q43 : ℝ := Nat.cast q7
                                                      have q44 := @Eq.trans ℝ q43 (Nat.cast q6 * Nat.cast n) q31 (@Cash.Rules.castNatMul ℝ q8 q6 n) q42
                                                      have q45 := @Cash.Proof.ajs ℝ q8 q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                      have q46 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22) q27
                                                      have q47 := @Cash.Proof.normAdd _ q8 _ Cash.Proof.eps _ _ _ q44 (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.left0 _ q8 _ _ _ _ _ q45 q46)
                                                      have q48 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                      have q49 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q50 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q51 := @Cash.Proof.both ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ q21) Cash.Proof.z Cash.Proof.z Cash.Proof.z q49 q50 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                      have q52 := @Cash.Proof.both _ q8 _ _ _ _ _ _ _ q51 q48 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                      let q53 := Cash.Proof.node q43 Cash.Proof.eps
                                                      have q54 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                      have q55 := @Cash.Proof.both _ q8 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ q8 _ _ _ _ _ q50 q54) q48 q54
                                                      have q56 := @Cash.Proof.normSub _ q8 _ _ _ _ _ q32 (@Cash.Proof.normNeg _ q8 q53 _ _ q47 q52) q55
                                                      have q59 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q61 := fun (q1 : ¬q4 ≤ q7) => have q57 := (@Cash.Proof.sendGap ℝ q8 ℕ (Cash.embeddingNat ℝ) q7 q4 rfl (Cash.Proof.negLE _ _ _ q1) :);
                                                        have q58 := (@Cash.Proof.certify ℝ q8 Cash.Proof.Kind.ge q53 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q56 q57 :); have q60 := (@Cash.Proof.hadd _ q8 _ _ _ _ _ q58
                                                        (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl) q59 :); (@Cash.Proof.hfalse _ q8 q60 :)
                                                      exact Classical.byContradiction q61)) (by omega), fun x => ?_⟩
  rw [applyK, finsum_eq_sum_of_fintype]
  simp only [mul_assoc, ← Finset.mul_sum]
  apply error_dilate
  have hz : (T x).re = D.rat n x := by
    rw [show T x = ((↑(D.rat n x) : ℝ) : ℂ) by simp [T,Pattern.asTensor,Pattern.rat]]
    rfl
  have hresp : reply g χ T x = χ (T x) := by simp [reply,g,ite_smul]
  rw [← hz]
  specialize he x; rw [hresp] at he; exact he


set_option maxHeartbeats 4000000 in
/-- If D doesn't compare to the seed, we can set the market's clock to
get an expensive lot of D. -/
lemma separate {D Y : Pattern V}
    (h : ¬ Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ))
    {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hd : 0 < δ)
    (i : V → S) (hi : ∃ f, f ∘ i = id) :
    ∃ P : Market V S, P.toPattern = Y ∧ P.inc = i ∧ P.m = m ∧
      r*m - δ ≤ P.cold.Q (r • lot (D.place ℂ i)) := by
  unfold Comparison at h
  rw [not_forall] at h
  obtain ⟨c,h⟩ := h
  obtain ⟨hc,h⟩ := Classical.not_imp.mp h
  have hn := not_exists.mp h (3*c+Y.C)
  rw [eventually_atTop] at hn
  push Not at hn
  choose k hk bad using fun n => hn (n+1)
  have kp n : 0 < (k n : ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   let q3 : ℝ := Cash.Proof.pre (Nat.cast (k n)) 1 Cash.Proof.eps
                                   have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (k n))) q4
                                   have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                   have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q12 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ n _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 1)
                                     (@Cash.Proof.ajs ℝ _ _ _))) q11
                                   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (k n))) q12 (@Cash.Proof.ajs ℝ _ _ _)
                                   have q14 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (n + 1) (k n) (hk n)
                                   have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q13 q14) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q9
                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                   have q17 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q16 q17
                                   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (@Cash.Rules.natNonneg ℝ q2 n)
                                   have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q21 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                   have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q15 q19 (Cash.Proof.left0 _ _ _ _ _ q20 q21)
                                   have q23 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q25 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (k n)))) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                     have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q22 q23 :); (Cash.Proof.hfalse q24 :)
                                   exact Classical.byContradiction q25)
  have kt : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show n ≤ k n from (hk n).trans' (Nat.le_succ _)) tendsto_id)
  let μ := δ / (r * (2*c*log 2))
  let P : Market V S :=
    { toPattern := Y
      m := m, mpos := hm
      c := c, cpos := hc
      μ := μ, μpos := by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q4 := r * (2 * Nat.cast c * log 2)
                          have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)
                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q5) (@Eq.refl Bool true)
                          have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 (q4⁻¹)) q6
                          have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ 1 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q9 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ δ _) q7) q8
                          have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q9 (@Cash.Proof.azl ℝ _ _)
                          have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                          have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q12 q13
                          have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 hd
                          have q18 := fun (q16 : 0 < q4⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q4⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                            (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q16
                          have q20 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)
                          have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q20 rfl
                          have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 (Nat.cast c)) q21
                          have q23 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                          have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast c) _ _ _ 1 q23) rfl
                          have q25 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q2 (log 2)) q24
                          have q26 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
                          have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q26) (@Eq.refl Bool true)
                          have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q25 q27
                          have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 (Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q28 q29) (@Cash.Proof.azl ℝ _ _)
                          have q32 := fun (q19 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 q19
                          have q33 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q4))
                          have q35 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                          have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q12 q35
                          have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 hr
                          have q38 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          have q39 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q38
                          have q40 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q41 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q39 q40
                          have q42 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast c)) q41 q42
                          have q44 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 c rfl hc
                          have q45 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps))
                          have q46 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q43 q44) (Cash.Proof.right0 _ _ _ _ _ q40 q45)
                          have q47 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (log 2)) q12 (@Cash.Proof.azr ℝ _ _)) log2pos
                          have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast c) _ _ _ 1 q23) rfl
                          have q49 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q46 q47 q48
                          have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q26) rfl
                          have q51 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q37 q49 q50
                          have q52 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre r 1 (Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)))
                          have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q52 (@Eq.refl Bool true)
                          have q54 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q51 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q53
                          have q56 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))))) =>
                            have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q54 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q55 :)
                          have q57 := Or.resolve_right (Or.imp q18 q32 (And.left q33)) q56
                          have q59 := fun (q1 : ¬0 < μ) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (Cash.Proof.negLT _ _ _ q1) :); have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11
                            (Cash.Proof.hmul _ _ _ _ _ q15 q57 q6) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q58 :)
                          exact Classical.byContradiction q59)
      ultra := Ultrafilter.of atTop
      ρ := fun n => r / k n
      ρpos := fun n => by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : ℝ := Nat.cast (k n)
                           let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                           have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q4) rfl
                           have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) (@Cash.Proof.normAtom ℝ q3 (q2⁻¹)) q5
                           have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q8 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 r q2) q6) q7
                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q8 (@Cash.Proof.azl ℝ _ _)
                           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q12 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                           have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q11 q12
                           have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 hr
                           have q17 := fun (q15 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q2⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                             (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q15
                           let q19 := Cash.Proof.pre q2 1 Cash.Proof.eps
                           have q20 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q20
                           have q22 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                           have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q21 q22
                           have q25 := fun (q18 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q18
                           have q26 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q2))
                           have q28 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                           have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q11 q28
                           have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (kp n)
                           have q31 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q33 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q27 q30 q31)
                           have q34 := Or.resolve_right (Or.imp q17 q25 (And.left q26)) q33
                           have q36 := fun (q1 : ¬0 < r / q2) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10
                             (Cash.Proof.hmul _ _ _ _ _ q14 q34 q5) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q35 :)
                           exact Classical.byContradiction q36)
      ρsmall := (tendsto_const_nhds.div_atTop kt).mono_left (Ultrafilter.of_le _)
      inc := i
      split := hi }
  have er n : P.ρ n * k n = r := div_mul_cancel₀ _ (kp n).ne'
  have t : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r) := by simp [er]
  refine ⟨P,rfl,rfl,rfl,ge_of_tendsto' (P.cold.limit (.pow t _)) (fun n => ?_)⟩
  have h : m * k n < P.cold.raw ((D.place ℂ i)^(k n)) + μ * (2*(c*k n:ℕ)) * log 2 :=
    lt_of_not_ge (fun h => bad n (P.detect D (k n) h))
  have hμ : μ * (r * (2*c*log 2)) = δ := div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)
                                                                have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
                                                                have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (Nat.cast c)) q5
                                                                have q7 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                                                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast c) _ _ _ 1 q7) rfl
                                                                have q9 := Cash.Proof.normMul _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q3 (log 2)) q8
                                                                have q10 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
                                                                have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q10) (@Eq.refl Bool true)
                                                                have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q9 q11
                                                                have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r 1 (Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q12 q13) (@Cash.Proof.azl ℝ _ _)
                                                                have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                have q17 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                                have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r) q16 q17
                                                                have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 hr
                                                                have q20 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                have q21 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q3) (@Cash.Proof.normOne ℝ q3) q20
                                                                have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q23 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q21 q22
                                                                have q24 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast c)) q23 q24
                                                                have q26 := @Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) 0 c rfl hc
                                                                have q27 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps))
                                                                have q28 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q25 q26) (Cash.Proof.right0 _ _ _ _ _ q22 q27)
                                                                have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log 2)) q16 (@Cash.Proof.azr ℝ _ _)) log2pos
                                                                have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast c) _ _ _ 1 q7) rfl
                                                                have q31 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q28 q29 q30
                                                                have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q10) rfl
                                                                have q33 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q19 q31 q32
                                                                have q34 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre r 1 (Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)))
                                                                have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q34 (@Eq.refl Bool true)
                                                                have q36 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q33 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q35
                                                                have q38 := fun (q1 : ¬r * (2 * Nat.cast c * log 2) ≠ 0) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 (@Classical.byContradiction _ q1) :);
                                                                  have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q36 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q37 :)
                                                                exact Classical.byContradiction q38))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.ρ n
   let q3 := Session.raw (cold P) (Pattern.place D ℂ i ^ k n)
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 : ℝ := Nat.cast (k n)
   let q6 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q7 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 q5) q8
   have q10 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 q6) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) (Cash.Proof.normNeg _ _ _ q9 q10) (@Cash.Proof.aj ℝ _ _ _)
   have q12 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 (er n)
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q14 := Cash.Proof.pre (Nat.cast c) 1 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   let q15 := Cash.Proof.pre μ 1 q14
   have q16 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q16) (@Eq.refl Bool true)
   have q18 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   let q20 := Cash.Proof.pre r 1 q15
   let q21 := Cash.Proof.pre q5 1 q15
   let q22 := Cash.Proof.pre q2 1 q21
   have q23 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
   have q24 := Cash.Proof.heqMul _ _ _ q12 (Cash.Proof.mulL _ _ _ _ _ _ q19 q17 q23)
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q26 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q25 q26
   have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (@ρpos V S P n)
   have q29 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q5 _ _ _ 1 q29) rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast c)) (@Cash.Proof.normAtom ℝ q4 q5) q30
   have q32 := Eq.trans (@Cash.Rules.castNatMul ℝ q4 c (k n)) q31
   have q33 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q5 1 (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps))
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 (@Eq.refl Bool true)
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q32 q34
   have q36 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)
   have q37 := Cash.Proof.preR q5 _ _ _ 1 (Cash.Proof.preL μ _ _ _ 1 q36)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
   have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 μ) q35 q38
   have q40 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
   have q41 := Cash.Proof.preL μ _ _ _ 1 (Cash.Proof.preL (Nat.cast c) _ _ _ 1 q40)
   have q42 := @Cash.Proof.preL ℝ _ q5 (Cash.Proof.pre μ 1 (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)) (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) q15 1 q41
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
   have q44 := Cash.Proof.normMul _ _ _ _ _ q39 (@Cash.Proof.normAtom ℝ q4 (log 2)) q43
   let q45 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) (Cash.Proof.leaf ⟨2, 0, 0⟩ q21)
   have q47 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q44 q46
   let q48 := Cash.Proof.pre m 1 q6
   have q49 := @Cash.Proof.cLeaf ℝ q4 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q52 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 m) (@Cash.Proof.normAtom ℝ q4 q5) q51
   have q53 := Cash.Proof.normSub _ _ _ _ _ q47 (Cash.Proof.normNeg _ _ _ q52 q49) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 h
   have q55 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q21 q21 1 (@Cash.Proof.epsL ℝ q4 q21)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q55 (@Eq.refl Bool true)
   have q57 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q48)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
   let q59 := Cash.Proof.pre q2 1 q48
   let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   let q61 := Cash.Proof.leaf ⟨2, 0, 0⟩ q22
   have q62 := Cash.Proof.mulR _ _ _ _ _ _ q58 q56 (@Cash.Proof.aj ℝ q4 q60 q61)
   have q63 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q45 q45 1 (@Cash.Proof.epsL ℝ q4 q45)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   let q65 := Cash.Proof.pre q2 1 q45
   have q66 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.node q60 q61)
   have q67 := Cash.Proof.hmul _ _ _ _ _ q28 q54 (Cash.Proof.mulR _ _ _ _ _ _ q64 q62 q66)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q65) (@Eq.refl Bool true)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q59) (@Eq.refl Bool true)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q22) (@Eq.refl Bool true)
   let q71 := Cash.Proof.leaf ⟨0, 1, 1⟩ q59
   let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q73 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ q4 q71 q72)
   have q74 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q71 q72) (Cash.Proof.leaf ⟨1, 0, 1⟩ q65)
   have q75 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q67 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q73 q68 q74)
   have q76 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre m 1 Cash.Proof.eps)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q76) rfl
   have q78 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q78) rfl
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ q77 q79 (@Cash.Proof.ajs ℝ _ _ q60)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q59) rfl
   let q82 := Cash.Proof.pre r 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q82) rfl
   have q84 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q59) (Cash.Proof.leaf ⟨0, 1, 1⟩ q82)
   have q85 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q12 q80) (Cash.Proof.mulL _ _ _ _ _ _ q81 q83 q84)
   let q86 := Cash.Proof.pre δ 1 Cash.Proof.eps
   have q87 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 δ) q87
   have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ r m _ _ _ (@Cash.Proof.normAtom ℝ q4 r) (@Cash.Proof.normAtom ℝ q4 m) q77) q88 (@Cash.Proof.aj ℝ _ _ _)
   have q90 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 q3) q64
   have q92 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q82) (Cash.Proof.leaf ⟨0, 1, 0⟩ q86)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
   have q93 := Cash.Proof.normSub _ _ _ _ _ q89 (Cash.Proof.normNeg _ _ _ q91 q90) q92
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q82) rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q86) rfl
   have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ _)
   have q99 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q65) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q82) (Cash.Proof.leaf ⟨0, 1, 1⟩ q86))
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q36 rfl
   have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (Nat.cast c)) q101
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast c) _ _ _ 1 q40) rfl
   have q104 := @Cash.Proof.normMul ℝ _ (2 * Nat.cast c) (log 2) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Nat.cast c) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ q14) q102 (@Cash.Proof.normAtom ℝ q4 (log 2)) q103
   have q105 := @Cash.Proof.preL ℝ _ r Cash.Proof.eps q14 q14 1 (@Cash.Proof.epsL ℝ q4 q14)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q105 (@Eq.refl Bool true)
   have q107 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r) q104 q106
   have q108 := Cash.Proof.preL μ _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q14)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q108) rfl
   have q110 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 μ) q107 q109
   have q111 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q112 := @Cash.Proof.normNeg ℝ _ (μ * (r * (2 * Nat.cast c * log 2))) (Cash.Proof.leaf ⟨2, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 2, 0⟩ q20) q110 q111
   have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 δ) q112 (@Cash.Proof.ajs ℝ _ _ _)
   have q114 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q113 hμ
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) (@Eq.refl Bool true)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q86) rfl
   have q117 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨1, 0, 1⟩ q86)
   have q118 := Cash.Proof.heqMul _ _ _ q114 (Cash.Proof.mulL _ _ _ _ _ _ q115 q116 q117)
   have q123 := fun (q1 : ¬r * m - δ ≤ q2 * q3) => have q94 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q93 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q100 := (Cash.Proof.hmul _ _ _ _ _ q94 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q95 q98 q99) :); have q119 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q100 q118 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ q86 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q120 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q85 q119 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q121 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q75 q120
     (@Cash.Proof.both ℝ _ _ _ _ _ q72 _ _ (@Cash.Proof.left0 ℝ _ q71 q72 _ _ q72 (@Cash.Proof.cLeaf ℝ _ q59 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q72)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q65 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q72 _)) :); have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q121 (@Cash.Proof.both ℝ _ _ _ q72 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q122 :)
   exact Classical.byContradiction q123)

end Market
end OAI.NumberTheory.RankCircuits.PF
