-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Facet

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

lemma fuel (a : L.Key) :
    (L.facet a).fuel = L.l * (Nat.card B.J * L.α) := by
  change (∑ _ : Fin L.l, ∑ _ : Fin (Nat.card B.J), L.α) = _
  simp

/-- Density-volume budget per column (all X lanes). -/
def ore (B : Block G) := Nat.card B.J * dens ι B.Rx * ∏ k, B.w k

variable {L} (g : L.Good)
include g

namespace Good

/-- Multiplicity from colors cancels the microscopic volume subdivision,
leaving only trim and rate slack on assigned columns. -/
lemma total :
    (∑ᶠ a, (L.facet a).fuel) =
      ((L.H * (L.V:ℝ))^s.axes.card * L.l) *
        ((1-s.q) * L.r ^ dim ι) * ore B := by
  simp_rw [fuel]
  rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have v : (0:ℝ) < L.U := by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q2 := And.right (And.right (And.right (And.right (facts g none))))
                              have q4 := And.left (And.right (And.right (And.right (facts g none))))
                              have q12 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast L.U))) => have q3 : (L.r : ℝ) < 1 := ((And.left (And.right q2)) :); have q5 : (0 : ℝ) < B.t := (q4 :); have q6 : (0 : ℝ) < L.r := ((And.left q2) :);
                                have q7 : (s.P : ℝ) ≤ (Nat.cast L.V) := ((And.left (And.right (facts g none))) :); have q8 : (0 : ℝ) < s.P := ((And.left (facts g none)) :);
                                have q9 : (((1 + B.t) * Nat.cast L.V) : ℝ) ≤ (Nat.cast L.U) := ((And.left (And.right (And.right (facts g none)))) :); have q10 : ((Nat.cast L.U) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                (lt_irrefl _ (by linear_combination (mul_pos (add_pos (sub_pos.mpr q3) (add_pos (sub_pos.mpr q5) (sub_pos.mpr q6))) (add_pos_of_nonneg_of_pos (sub_nonneg.mpr q7)
                                                   (sub_pos.mpr q8))) + q9 + q10 : (0 : ℝ) < 0) :)
                              exact Classical.byContradiction q12)
  have vol :
      (L.U : ℝ)^s.axes.card * (∏ k, L.wx k) =
        L.r ^ dim ι * ∏ k, B.w k := by
    have U : (L.U : ℝ)^s.axes.card =
        ∏ k, if k ∈ s.axes then (L.U:ℝ) else 1 := by
      rw [← Finset.prod_filter]; simp
    rw [U,dim,← Finset.card_univ,← Finset.prod_const,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold wx
    split <;> field_simp
  rw [Key,card_square,α,ore]
  push_cast
  linear_combination
    ((L.H : ℝ) * L.V)^s.axes.card * L.l * Nat.card B.J * (1-s.q) * dens ι B.Rx * vol

lemma flood :
    (1 - 10^4*s.q) * B.claim * s.h ≤
      (1 - 1000*s.q) * ∑ᶠ a, (L.facet a).fuel := by
  have he : B.claim * s.h = Nat.card B.I * ore B := by
    rw [Block.claim,ore,Fintype.prod_option,g.block.w_none]
    ring
  rw [g.total,mul_assoc _ B.claim,he,
    ← mul_assoc _ _ (ore B), ← mul_assoc _ _ (ore B)]
  rcases (Nat.card B.J).eq_zero_or_pos with h | h
  · simp [ore,h]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (dens_pos _ g.block.Rx_pos).le)
    (Finset.prod_nonneg fun _ _ => (g.block.w_pos _).le))
  have tiny := g.spec.cashbox
  have scalar :
      1 - 10^4*s.q ≤ (1 - 1000*s.q) * ((1-200*s.q) * ((1-s.q)*(1-s.q))) := by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
                                                                               let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                               have q6 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                                                               have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q6
                                                                               let q8 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                                                                               let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                               have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q7 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                                                               have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 (And.left tiny)
                                                                               have q12 := @RankCircuits.Cash.Rules.div_rule ℝ q5 1 ((10 ^ 6 : ℝ) :)
                                                                               have q13 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 10)
                                                                               have q14 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                                                               have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q14 rfl
                                                                               have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q15
                                                                               have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q14 rfl
                                                                               have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normNat ℝ q5 10) q17
                                                                               have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q14 rfl
                                                                               have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                               have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q14 rfl
                                                                               have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.invConst _ _ _ q20 q21) q22
                                                                               have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q24
                                                                               let q26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                               have q27 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q26
                                                                               have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q12 q23) q25 q27
                                                                               have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (And.left (And.right tiny))
                                                                               have q30 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                                                               have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                               have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q8
                                                                               have q34 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q33
                                                                               have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q34
                                                                               have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q35
                                                                               have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                               have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q39 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26
                                                                               have q40 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q37 q38 q39
                                                                               have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 q14) rfl
                                                                               let q43 := RankCircuits.Cash.Proof.pre s.q 2 RankCircuits.Cash.Proof.eps
                                                                               let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                                               have q45 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q41 q42 (@RankCircuits.Cash.Proof.ajs ℝ q5 q26 q44)
                                                                               have q46 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q44
                                                                               have q47 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                               have q48 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q45 q48
                                                                               have q50 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨999999, 0, 0⟩) rfl
                                                                               have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q11 q50 q51
                                                                               have q53 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q52
                                                                                 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q33 _ q26 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q8 _ _ _ rfl) q39)
                                                                               have q54 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 q53 q49
                                                                               have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q43) rfl
                                                                               have q57 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q37 q56 q46
                                                                               let q58 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8
                                                                               have q59 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q44) q58
                                                                               have q60 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q57 q55 q59
                                                                               have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 2, 0⟩) (⟨2000000, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 q14) rfl
                                                                               have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 q14) rfl
                                                                               let q64 := RankCircuits.Cash.Proof.pre s.q 3 RankCircuits.Cash.Proof.eps
                                                                               let q65 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q64
                                                                               have q66 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q62 q63 (@RankCircuits.Cash.Proof.ajs ℝ q5 q33 q65)
                                                                               have q67 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node q65 q33) (RankCircuits.Cash.Proof.leaf ⟨2000000, 0, 0⟩ q43)
                                                                               have q68 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q66 q61 q67
                                                                               have q69 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨2000000, 0, 0⟩) (⟨2000001, 0, 0⟩) rfl
                                                                               have q70 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨2000001, 0, 0⟩ q43)
                                                                               have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 2, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000002, 0⟩) rfl
                                                                               have q72 := @RankCircuits.Cash.Proof.aj ℝ q5 q65 (RankCircuits.Cash.Proof.leaf ⟨0, 1000002, 0⟩ q8)
                                                                               have q73 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨2000001, 0, 0⟩ q43)) (RankCircuits.Cash.Proof.node q65 (RankCircuits.Cash.Proof.leaf ⟨0, 1000002, 0⟩ q8))
                                                                               have q74 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q69 q70) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q71 q72) q73
                                                                               have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q68 q74
                                                                               have q76 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q54 q75
                                                                               have q77 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨999, 0, 5998⟩) rfl
                                                                               have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999, 0, 5998⟩) (⟨999, 0, 5998⟩) q14 rfl
                                                                               have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2000001, 0, 0⟩) (⟨999, 0, 5998⟩) (⟨1998000999, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨999, 0, 5998⟩) (⟨0, 999000000, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000002, 0⟩) (⟨999, 0, 5998⟩) (⟨0, 999001998, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q84 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999, 0, 5998⟩ RankCircuits.Cash.Proof.eps)
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨1998000999, 0, 5998⟩ q43)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 999000000, 5998⟩ q64)
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨0, 999001998, 5998⟩ q8))
                                                                               have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q83 q84
                                                                               have q86 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q76 q77 q85
                                                                               have q87 := And.left (And.right (And.right (And.right tiny)))
                                                                               let q88 := RankCircuits.Cash.Proof.pre s.h 1 RankCircuits.Cash.Proof.eps
                                                                               have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q90 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.h) q89
                                                                               have q91 := @RankCircuits.Cash.Proof.ajs ℝ q5 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                                                                               have q92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q90 q91
                                                                               have q93 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q92 q87
                                                                               have q94 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                                                                               have q95 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.h) q7 q94
                                                                               have q96 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q95 (And.left (And.right (And.right tiny)))
                                                                               have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB s.h _ _ _ 1 1 q14) rfl
                                                                               have q98 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q88)
                                                                               have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                                                                               have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q99 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q101 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q93 q96 q100
                                                                               have q102 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4994001, 0, 5998⟩) rfl
                                                                               let q103 := RankCircuits.Cash.Proof.pre s.h 2 RankCircuits.Cash.Proof.eps
                                                                               have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4994001, 0, 5998⟩) (⟨0, 4994001, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q103) rfl
                                                                               let q105 := RankCircuits.Cash.Proof.pre s.q 1 q88
                                                                               have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4994001, 0, 5998⟩) (⟨4994001, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) rfl
                                                                               have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q106 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q108 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q101 q102 q107
                                                                               have q109 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q86 q108
                                                                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                               have q110 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨43991011998, 0, 5998⟩) rfl
                                                                               have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨43991011998, 0, 5998⟩) (⟨0, 43991011998, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q88) rfl
                                                                               have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43991011998, 0, 5998⟩) (⟨43991011998, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q114 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q93 q110 q113
                                                                               have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 200, 0⟩) (⟨0, 2, 0⟩) (⟨400, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 q14) rfl
                                                                               have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 200, 0⟩) (⟨1, 0, 0⟩) (⟨0, 200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 200, 0⟩) (⟨1, 0, 0⟩) (⟨0, 200, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 q14) rfl
                                                                               let q118 := RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ q8
                                                                               let q119 := RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ q64
                                                                               have q120 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q116 q117 (@RankCircuits.Cash.Proof.ajs ℝ q5 q118 q119)
                                                                               have q121 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node q119 q118) (RankCircuits.Cash.Proof.leaf ⟨400, 0, 0⟩ q43)
                                                                               have q122 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q120 q115 q121
                                                                               have q123 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨400, 0, 0⟩) (⟨401, 0, 0⟩) rfl
                                                                               let q124 := RankCircuits.Cash.Proof.leaf ⟨401, 0, 0⟩ q43
                                                                               have q125 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q124
                                                                               have q126 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q123 q125
                                                                               have q127 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 2, 0⟩) (⟨0, 200, 0⟩) (⟨0, 202, 0⟩) rfl
                                                                               let q128 := RankCircuits.Cash.Proof.leaf ⟨0, 202, 0⟩ q8
                                                                               have q129 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.aj ℝ q5 q119 q128)
                                                                               have q130 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q124)
                                                                                 (RankCircuits.Cash.Proof.node q119 q128)
                                                                               have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q126 q129 q130
                                                                               have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q122 q131
                                                                               have q133 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨999800, 0, 0⟩) rfl
                                                                               have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999800, 0, 0⟩) (⟨999800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q135 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q11 q133 q134
                                                                               have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 1000000, 0⟩) (⟨999800, 0, 0⟩) (⟨0, 200, 0⟩) rfl
                                                                               have q137 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q118
                                                                               have q138 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q136 q137
                                                                               have q139 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q135 q138
                                                                               have q140 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q139 q54 q132
                                                                               have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨401, 0, 0⟩) (⟨401, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q43) rfl
                                                                               have q142 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q37 q141 q125
                                                                               have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 200, 0⟩) (⟨0, 200, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q64) rfl
                                                                               have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 202, 0⟩) (⟨0, 202, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q145 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q143 q144 (@RankCircuits.Cash.Proof.aj ℝ q5 q119 q128)
                                                                               have q146 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q142 q145 q130
                                                                               have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨401, 0, 0⟩) (⟨0, 401000000, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 q14) rfl
                                                                               have q148 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q62 q147 (@RankCircuits.Cash.Proof.ajs ℝ _ q33 _)
                                                                               have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 200, 0⟩) (⟨200000000, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 3 q14) rfl
                                                                               have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 202, 0⟩) (⟨202000000, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 q14) rfl
                                                                               have q151 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q149 q150 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q152 := RankCircuits.Cash.Proof.pre s.q 4 RankCircuits.Cash.Proof.eps
                                                                               let q153 := RankCircuits.Cash.Proof.leaf ⟨200000000, 0, 0⟩ q152
                                                                               have q154 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 401000000, 0⟩ q64) q33)
                                                                                 (RankCircuits.Cash.Proof.node q153 (RankCircuits.Cash.Proof.leaf ⟨202000000, 0, 0⟩ q43))
                                                                               have q155 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q148 q151 q154
                                                                               have q156 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q153
                                                                               have q157 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨401, 0, 0⟩) (⟨202000000, 0, 0⟩) (⟨202000401, 0, 0⟩) rfl
                                                                               let q158 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q153
                                                                               have q159 := @RankCircuits.Cash.Proof.aj ℝ q5 q158 (RankCircuits.Cash.Proof.leaf ⟨202000401, 0, 0⟩ q43)
                                                                               have q160 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q156 q157 q159
                                                                               have q161 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨0, 200, 0⟩) (⟨0, 401000000, 0⟩) (⟨0, 401000200, 0⟩) rfl
                                                                               have q162 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 202, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000202, 0⟩) rfl
                                                                               have q163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q161 q162 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q164 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q158 (RankCircuits.Cash.Proof.leaf ⟨202000401, 0, 0⟩ q43))
                                                                                 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 401000200, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 1000202, 0⟩ q8))
                                                                               have q165 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q163 q164
                                                                               have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q155 q165
                                                                               have q167 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q140 q166
                                                                               have q168 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨5000, 0, 5998⟩) rfl
                                                                               have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨202000401, 0, 0⟩) (⟨5000, 0, 5998⟩) (⟨1010002005000, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5000, 0, 5998⟩) (⟨5000, 0, 5998⟩) q14 rfl
                                                                               have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨200000000, 0, 0⟩) (⟨5000, 0, 5998⟩) (⟨1000000000000, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
                                                                               have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q173 := RankCircuits.Cash.Proof.leaf ⟨1000000000000, 0, 5998⟩ q152
                                                                               let q174 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5000, 0, 5998⟩ RankCircuits.Cash.Proof.eps) q173
                                                                               let q175 := RankCircuits.Cash.Proof.leaf ⟨1010002005000, 0, 5998⟩ q43
                                                                               have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q169 (@RankCircuits.Cash.Proof.aj ℝ q5 q174 q175)
                                                                               have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 401000200, 0⟩) (⟨5000, 0, 5998⟩) (⟨0, 2005001000000, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000202, 0⟩) (⟨5000, 0, 5998⟩) (⟨0, 714430000, 856⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q178 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q180 := RankCircuits.Cash.Proof.leaf ⟨0, 2005001000000, 5998⟩ q64
                                                                               let q181 := RankCircuits.Cash.Proof.node q180 (RankCircuits.Cash.Proof.leaf ⟨0, 714430000, 856⟩ q8)
                                                                               have q182 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q174 q175) q181
                                                                               have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q179 q182
                                                                               have q184 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q167 q168 q183
                                                                               let q185 := RankCircuits.Cash.Proof.pre s.δ 1 RankCircuits.Cash.Proof.eps
                                                                               have q186 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q185)
                                                                               have q187 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.δ) q7 q186
                                                                               have q188 := And.right (And.right (And.right (And.right tiny)))
                                                                               have q189 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q187 (And.left q188)
                                                                               have q190 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨43991012002994001, 0, 5998⟩) rfl
                                                                               have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43991012002994001, 0, 5998⟩) (⟨43991012002994001, 0, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q185) rfl
                                                                               have q192 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q189 q190 q191
                                                                               let q193 := RankCircuits.Cash.Proof.leaf ⟨43991012002994001, 0, 5998⟩ q185
                                                                               let q194 := RankCircuits.Cash.Proof.node q173 q193
                                                                               have q195 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨5000, 0, 5998⟩ RankCircuits.Cash.Proof.eps) q194
                                                                               have q196 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q173 q193) q195
                                                                               let q197 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5000, 0, 5998⟩ RankCircuits.Cash.Proof.eps) q194
                                                                               have q198 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q196 (@RankCircuits.Cash.Proof.aj ℝ q5 q197 q175)
                                                                               have q199 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q197 q175) q181
                                                                               have q200 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q198 q199
                                                                               have q201 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q184 q192 q200
                                                                               let q202 := RankCircuits.Cash.Proof.leaf ⟨0, 43991011998, 5998⟩ q88
                                                                               let q203 := RankCircuits.Cash.Proof.node q202 q175
                                                                               have q204 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q175) (@RankCircuits.Cash.Proof.aj ℝ q5 q197 q203)
                                                                               have q205 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨43991011998, 0, 5998⟩) (⟨0, 714430000, 856⟩) (⟨38990001998, 0, 5998⟩) rfl
                                                                               have q206 := @RankCircuits.Cash.Proof.aj ℝ q5 q180 (RankCircuits.Cash.Proof.leaf ⟨38990001998, 0, 5998⟩ q8)
                                                                               have q207 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q205 q206
                                                                               have q208 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q197 q203) (RankCircuits.Cash.Proof.node q180 (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨38990001998, 0, 5998⟩ q8))
                                                                               have q209 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q204 q207 q208
                                                                               have q210 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q114 q201 q209
                                                                               have q211 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨999, 0, 5998⟩) (⟨5000, 0, 5998⟩) (⟨1, 0, 0⟩) rfl
                                                                               let q212 := RankCircuits.Cash.Proof.leaf ⟨0, 4994001, 5998⟩ q103
                                                                               let q213 := RankCircuits.Cash.Proof.node q212 q194
                                                                               have q214 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q213
                                                                               have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.aj ℝ q5 q212 q194) q214
                                                                               have q216 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨1998000999, 0, 5998⟩) (⟨1010002005000, 0, 5998⟩) (⟨1012000005999, 0, 5998⟩) rfl
                                                                               have q217 := @RankCircuits.Cash.Proof.aj ℝ q5 q202 (RankCircuits.Cash.Proof.leaf ⟨1012000005999, 0, 5998⟩ q43)
                                                                               have q218 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q216 q217
                                                                               let q219 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q213
                                                                               let q220 := RankCircuits.Cash.Proof.node q202 (RankCircuits.Cash.Proof.leaf ⟨1012000005999, 0, 5998⟩ q43)
                                                                               have q221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q215 q218 (@RankCircuits.Cash.Proof.aj ℝ q5 q219 q220)
                                                                               have q222 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 999001998, 5998⟩) (⟨38990001998, 0, 5998⟩) (⟨37991000000, 0, 5998⟩) rfl
                                                                               have q223 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨0, 999000000, 5998⟩) (⟨0, 2005001000000, 5998⟩) (⟨0, 2006000000000, 5998⟩) rfl
                                                                               let q224 := RankCircuits.Cash.Proof.leaf ⟨4994001, 0, 5998⟩ q105
                                                                               have q225 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2006000000000, 5998⟩ q64) q224
                                                                               have q226 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q223 q225
                                                                               let q227 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2006000000000, 5998⟩ q64) q224
                                                                               have q228 := @RankCircuits.Cash.Proof.aj ℝ q5 q227 (RankCircuits.Cash.Proof.leaf ⟨37991000000, 0, 5998⟩ q8)
                                                                               have q229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q222 q228
                                                                               have q230 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q219 q220) (RankCircuits.Cash.Proof.node q227 (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨37991000000, 0, 5998⟩ q8))
                                                                               have q231 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q221 q229 q230
                                                                               have q232 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q109 q210 q231
                                                                               have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q88) rfl
                                                                               have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q98 rfl
                                                                               have q235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q233 q234 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q236 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 q96 q235
                                                                               have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43991011998, 0, 5998⟩) (⟨43991011998, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q88) rfl
                                                                               have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨43991011998, 0, 5998⟩) (⟨0, 43991011998000000, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) rfl
                                                                               have q239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q240 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q236 q110 q239
                                                                               have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) q14 rfl
                                                                               have q242 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q241
                                                                               have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q244 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q242 (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q243
                                                                               have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                                                                               have q246 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 10000, 0⟩ q8)
                                                                               have q247 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q244 q245) q246
                                                                               have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q249 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000) (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q248
                                                                               have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                               let q251 := RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ q8
                                                                               have q252 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q251
                                                                               have q253 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q249 q250) q252
                                                                               have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q255 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 200) (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q254
                                                                               have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
                                                                               have q257 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q255 q256) q137
                                                                               have q258 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q257 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q26 _
                                                                                 (@RankCircuits.Cash.Proof.normOne ℝ q5) q25 q39) (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q26 _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q25 q39) q49) q132
                                                                               have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000, 0⟩) (⟨401, 0, 0⟩) (⟨0, 401000, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 q14) rfl
                                                                               have q261 := @RankCircuits.Cash.Proof.ajs ℝ q5 q251 (RankCircuits.Cash.Proof.leaf ⟨0, 401000, 0⟩ q64)
                                                                               have q262 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q259 q260 q261
                                                                               have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000, 0⟩) (⟨0, 200, 0⟩) (⟨200000, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 3 q14) rfl
                                                                               have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000, 0⟩) (⟨0, 202, 0⟩) (⟨202000, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 q14) rfl
                                                                               let q265 := RankCircuits.Cash.Proof.leaf ⟨200000, 0, 0⟩ q152
                                                                               have q266 := @RankCircuits.Cash.Proof.aj ℝ q5 q265 (RankCircuits.Cash.Proof.leaf ⟨202000, 0, 0⟩ q43)
                                                                               have q267 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q263 q264 q266
                                                                               have q268 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 401000, 0⟩ q64) q251)
                                                                                 (RankCircuits.Cash.Proof.node q265 (RankCircuits.Cash.Proof.leaf ⟨202000, 0, 0⟩ q43))
                                                                               have q269 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q262 q267 q268
                                                                               have q270 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q265
                                                                               have q271 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨401, 0, 0⟩) (⟨202000, 0, 0⟩) (⟨202401, 0, 0⟩) rfl
                                                                               have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q271 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q273 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨0, 200, 0⟩) (⟨0, 401000, 0⟩) (⟨0, 401200, 0⟩) rfl
                                                                               have q274 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 202, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 1202, 0⟩) rfl
                                                                               have q275 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 401200, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 1202, 0⟩ q8)
                                                                               have q276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q273 q274 q275
                                                                               have q277 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q265) (RankCircuits.Cash.Proof.leaf ⟨202401, 0, 0⟩ q43)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 401200, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 1202, 0⟩ q8))
                                                                               have q278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q272 q276 q277
                                                                               have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q269 q278
                                                                               have q280 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q253 q258 q279
                                                                               have q281 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨0, 401200, 0⟩) (⟨401200, 0, 0⟩) rfl
                                                                               have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1202, 0⟩) (⟨1202, 0, 0⟩) rfl
                                                                               have q283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q282 q6
                                                                               have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨200000, 0, 0⟩) (⟨0, 200000, 0⟩) rfl
                                                                               have q286 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q284 q285 q6
                                                                               have q287 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q43 (⟨202401, 0, 0⟩) (⟨0, 202401, 0⟩) rfl
                                                                               have q288 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q287 q6
                                                                               have q289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q288 q283 q6
                                                                               let q290 := RankCircuits.Cash.Proof.leaf ⟨0, 200000, 0⟩ q152
                                                                               have q291 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.azl ℝ q5 q290)
                                                                               have q292 := @RankCircuits.Cash.Proof.aj ℝ q5 q290 (RankCircuits.Cash.Proof.leaf ⟨0, 202401, 0⟩ q43)
                                                                               have q293 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q291 q292
                                                                               have q294 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 10000, 0⟩) (⟨1202, 0, 0⟩) (⟨0, 8798, 0⟩) rfl
                                                                               have q295 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨401200, 0, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 8798, 0⟩ q8)
                                                                               have q296 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q294 q295
                                                                               have q297 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q290 (RankCircuits.Cash.Proof.leaf ⟨0, 202401, 0⟩ q43)) (RankCircuits.Cash.Proof.node
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨401200, 0, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 8798, 0⟩ q8))
                                                                               have q298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q293 q296 q297
                                                                               have q299 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q247 (RankCircuits.Cash.Proof.normNeg _ _ _ q280 q289) q298
                                                                               have q301 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 199999⟩) rfl
                                                                               have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 200000, 0⟩) (⟨1, 0, 199999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
                                                                               have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 202401, 0⟩) (⟨1, 0, 199999⟩) (⟨0, 202401, 199999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q303 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨401200, 0, 0⟩) (⟨1, 0, 199999⟩) (⟨1003, 0, 499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 8798, 0⟩) (⟨1, 0, 199999⟩) (⟨0, 4399, 99999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 4399, 99999⟩ q8
                                                                               have q309 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q152) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 202401, 199999⟩ q43)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1003, 0, 499⟩ q64) q308)
                                                                               have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q307 q309
                                                                               have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q152) rfl
                                                                               have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 202401, 199999⟩) (⟨0, 202401, 199999⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q43) rfl
                                                                               have q314 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q312 q313 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1003, 0, 499⟩) (⟨1003, 0, 499⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q64) rfl
                                                                               have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4399, 99999⟩) (⟨0, 4399, 99999⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q317 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1003, 0, 499⟩ q64) q308
                                                                               have q318 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q315 q316 q317
                                                                               have q319 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q314 q318 q309
                                                                               have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 4 q14) rfl
                                                                               have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 202401, 199999⟩) (⟨1012005, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 q14) rfl
                                                                               let q322 := RankCircuits.Cash.Proof.pre s.q 5 RankCircuits.Cash.Proof.eps
                                                                               let q323 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q322
                                                                               have q324 := @RankCircuits.Cash.Proof.ajs ℝ q5 q323 (RankCircuits.Cash.Proof.leaf ⟨1012005, 0, 0⟩ q64)
                                                                               have q325 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q320 q321 q324
                                                                               have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1003, 0, 499⟩) (⟨0, 2006000, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 3 q14) rfl
                                                                               have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 4399, 99999⟩) (⟨43990, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 q14) rfl
                                                                               have q328 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2006000, 0⟩ q152) (RankCircuits.Cash.Proof.leaf ⟨43990, 0, 0⟩ q43)
                                                                               have q329 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q326 q327 q328
                                                                               have q330 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1012005, 0, 0⟩ q64) q323)
                                                                                 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2006000, 0⟩ q152) (RankCircuits.Cash.Proof.leaf ⟨43990, 0, 0⟩ q43))
                                                                               have q331 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q325 q329 q330
                                                                               have q332 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q152 (⟨0, 1, 0⟩) (⟨0, 2006000, 0⟩) (⟨0, 2006001, 0⟩) rfl
                                                                               have q333 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨0, 202401, 199999⟩) (⟨43990, 0, 0⟩) (⟨8797797599, 0, 199999⟩) rfl
                                                                               have q334 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q333 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q335 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨1003, 0, 499⟩) (⟨1012005, 0, 0⟩) (⟨506003503, 0, 499⟩) rfl
                                                                               let q336 := RankCircuits.Cash.Proof.node q323 q308
                                                                               have q337 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨506003503, 0, 499⟩ q64) q336
                                                                               have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 (@RankCircuits.Cash.Proof.ajs ℝ q5 q308 q323) q337
                                                                               have q339 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2006001, 0⟩ q152) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨8797797599, 0, 199999⟩ q43)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨506003503, 0, 499⟩ q64) q336)
                                                                               have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q334 q338 q339
                                                                               have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q319 q331 q340
                                                                               have q343 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000000000, 0, 5998⟩) rfl
                                                                               have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨506003503, 0, 499⟩) (⟨1000000000000, 0, 5998⟩) (⟨1012007006000000000, 0, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 5998⟩) (⟨1000000000000000000, 0, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q322) rfl
                                                                               have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4399, 99999⟩) (⟨1000000000000, 0, 5998⟩) (⟨0, 43990000000, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q345 q346 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q348 := RankCircuits.Cash.Proof.leaf ⟨1012007006000000000, 0, 5998⟩ q64
                                                                               let q349 := RankCircuits.Cash.Proof.leaf ⟨1000000000000000000, 0, 5998⟩ q322
                                                                               let q350 := RankCircuits.Cash.Proof.node q349 (RankCircuits.Cash.Proof.leaf ⟨0, 43990000000, 5998⟩ q8)
                                                                               have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q344 q347 (@RankCircuits.Cash.Proof.aj ℝ q5 q348 q350)
                                                                               have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2006001, 0⟩) (⟨1000000000000, 0, 5998⟩) (⟨0, 2006001000000000000, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
                                                                               have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8797797599, 0, 199999⟩) (⟨1000000000000, 0, 5998⟩) (⟨43988987995000000, 0, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q352 q353 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q355 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2006001000000000000, 5998⟩ q152)
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨43988987995000000, 0, 5998⟩ q43)) (RankCircuits.Cash.Proof.node q348 q350)
                                                                               have q356 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q351 q355
                                                                               have q359 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q152 (⟨1000000000000, 0, 5998⟩) (⟨0, 2006001000000000000, 5998⟩) (⟨0, 2006000000000000000, 5998⟩) rfl
                                                                               let q360 := RankCircuits.Cash.Proof.leaf ⟨0, 2006000000000000000, 5998⟩ q152
                                                                               have q361 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.aj ℝ q5 q360 q193)
                                                                               let q362 := RankCircuits.Cash.Proof.node q360 q193
                                                                               have q363 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q361 (@RankCircuits.Cash.Proof.aj ℝ q5 q212 q362)
                                                                               let q364 := RankCircuits.Cash.Proof.node q212 q362
                                                                               have q365 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q364
                                                                               have q366 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q363 q365
                                                                               have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q88 (⟨0, 43991011998, 5998⟩) (⟨43991011998, 0, 5998⟩) rfl
                                                                               have q368 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨1012000005999, 0, 5998⟩) (⟨43988987995000000, 0, 5998⟩) (⟨43989999995005999, 0, 5998⟩) rfl
                                                                               have q369 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                                               let q370 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q364
                                                                               let q371 := RankCircuits.Cash.Proof.leaf ⟨43989999995005999, 0, 5998⟩ q43
                                                                               have q372 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q366 q369 (@RankCircuits.Cash.Proof.aj ℝ q5 q370 q371)
                                                                               have q373 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨0, 2006000000000, 5998⟩) (⟨1012007006000000000, 0, 5998⟩) (⟨1012005000000000000, 0, 5998⟩) rfl
                                                                               have q374 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q105 (⟨4994001, 0, 5998⟩) (⟨0, 43991011998000000, 5998⟩) (⟨0, 43991011993005999, 5998⟩) rfl
                                                                               have q375 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q373 q374 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q376 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨37991000000, 0, 5998⟩) (⟨0, 43990000000, 5998⟩) (⟨0, 1000000, 0⟩) rfl
                                                                               let q377 := RankCircuits.Cash.Proof.node q349 q33
                                                                               have q378 := @RankCircuits.Cash.Proof.right1 ℝ _ q349 (RankCircuits.Cash.Proof.leaf ⟨0, 43990000000, 5998⟩ q8) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨37991000000, 0, 5998⟩ q8) q33 q377 q376 (@RankCircuits.Cash.Proof.aj ℝ q5 q349 q33)
                                                                               let q379 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1012005000000000000, 0, 5998⟩ q64) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 43991011993005999, 5998⟩ q105)
                                                                               have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q378 (@RankCircuits.Cash.Proof.aj ℝ q5 q379 q377)
                                                                               have q381 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q370 q371) (RankCircuits.Cash.Proof.node q379 q377)
                                                                               have q382 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q372 q380 q381
                                                                               have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 4 q14) rfl
                                                                               have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 202401, 199999⟩) (⟨0, 202401, 199999⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 q14) rfl
                                                                               have q386 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q384 q385 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                               have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1003, 0, 499⟩) (⟨1003, 0, 499⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 3 q14) rfl
                                                                               have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4399, 99999⟩) (⟨0, 4399, 99999⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 q14) rfl
                                                                               have q389 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q387 q388 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q390 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 202401, 199999⟩ q64) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 1, 0⟩ q322)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1003, 0, 499⟩ q152) (RankCircuits.Cash.Proof.leaf ⟨0, 4399, 99999⟩ q43))
                                                                               have q391 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q386 q389 q390
                                                                               have q393 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000000000000000, 0, 5998⟩) rfl
                                                                               have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1003, 0, 499⟩) (⟨1000000000000000000, 0, 5998⟩) (⟨2006000000000000000, 0, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
                                                                               have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4399, 99999⟩) (⟨1000000000000000000, 0, 5998⟩) (⟨0, 43990000000000000, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q396 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q394 q395 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 202401, 199999⟩) (⟨1000000000000000000, 0, 5998⟩) (⟨0, 1012005000000000000, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000000000000, 0, 5998⟩) (⟨0, 1000000000000000000, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q322) rfl
                                                                               have q399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q400 := RankCircuits.Cash.Proof.leaf ⟨2006000000000000000, 0, 5998⟩ q152
                                                                               let q401 := RankCircuits.Cash.Proof.leaf ⟨0, 1012005000000000000, 5998⟩ q64
                                                                               let q402 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000, 5998⟩ q322
                                                                               have q403 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q400 (RankCircuits.Cash.Proof.leaf ⟨0, 43990000000000000, 5998⟩ q43))
                                                                                 (RankCircuits.Cash.Proof.node q401 q402)
                                                                               have q404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q396 q399 q403
                                                                               have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q407 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.δ) q406
                                                                               have q408 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q9 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q)
                                                                                 (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.h) q99) q407 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                               have q409 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q408 (And.left (And.right q188))
                                                                               have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨43991012002994001, 0, 5998⟩) (⟨0, 43991012002994001, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q185) rfl
                                                                               have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43991012002994001, 0, 5998⟩) (⟨43991012002994001, 0, 5998⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) rfl
                                                                               have q412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q410 q411 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q413 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q409 q190 q412
                                                                               have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.h _ _ _ 1 1 q14) rfl
                                                                               have q416 := RankCircuits.Cash.Proof.preR s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q88)
                                                                               have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q416 rfl
                                                                               have q418 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q415 q417 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q98 rfl
                                                                               have q420 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q419 q42 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q44)
                                                                               have q421 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103) q44
                                                                               have q422 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q105 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                               have q423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q421 q422 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q418 q420 q423
                                                                               have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4994001, 0, 5998⟩) (⟨0, 9988002, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) rfl
                                                                               have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4994001, 0, 5998⟩) (⟨4994001, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q103) rfl
                                                                               have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4994001, 0, 5998⟩) (⟨4994001, 0, 5998⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q428 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q426 q427 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q429 := RankCircuits.Cash.Proof.leaf ⟨4994001, 0, 5998⟩ q103
                                                                               have q430 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q429 (RankCircuits.Cash.Proof.leaf ⟨4994001, 0, 5998⟩ q43))
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨0, 9988002, 5998⟩ q105)
                                                                               have q431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q428 q425 q430
                                                                               have q432 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.hsq _ _ q424) q102 q431
                                                                               have q433 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨0, 43990000000000000, 5998⟩) (⟨4994001, 0, 5998⟩) (⟨0, 43989999995005999, 5998⟩) rfl
                                                                               let q434 := RankCircuits.Cash.Proof.node q400 (RankCircuits.Cash.Proof.leaf ⟨0, 43991012002994001, 5998⟩ q185)
                                                                               let q435 := RankCircuits.Cash.Proof.node q429 q434
                                                                               let q436 := RankCircuits.Cash.Proof.leaf ⟨0, 43989999995005999, 5998⟩ q43
                                                                               have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q434 q429) q433 (@RankCircuits.Cash.Proof.aj ℝ q5 q435 q436)
                                                                               have q438 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q105 (⟨43991012002994001, 0, 5998⟩) (⟨0, 9988002, 5998⟩) (⟨43991011993005999, 0, 5998⟩) rfl
                                                                               let q439 := RankCircuits.Cash.Proof.leaf ⟨43991011993005999, 0, 5998⟩ q105
                                                                               have q440 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q438 (@RankCircuits.Cash.Proof.aj ℝ q5 q401 q439)
                                                                               let q441 := RankCircuits.Cash.Proof.node q401 q439
                                                                               have q442 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q440 (@RankCircuits.Cash.Proof.aj ℝ q5 q441 q402)
                                                                               have q443 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q435 q436) (RankCircuits.Cash.Proof.node q441 q402)
                                                                               have q444 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q437 q442 q443
                                                                               have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q103 (⟨0, 4994001, 5998⟩) (⟨4994001, 0, 5998⟩) rfl
                                                                               have q447 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨0, 2006000000000000000, 5998⟩) (⟨2006000000000000000, 0, 5998⟩) rfl
                                                                               have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q185 (⟨43991012002994001, 0, 5998⟩) (⟨0, 43991012002994001, 5998⟩) rfl
                                                                               have q449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q447 q448 q6
                                                                               have q450 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q446 q449 q6
                                                                               have q451 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                               have q452 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q364 q435 RankCircuits.Cash.Proof.z
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q450 q451
                                                                               have q453 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q43 (⟨43989999995005999, 0, 5998⟩) (⟨0, 43989999995005999, 5998⟩) rfl
                                                                               have q454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q452 q453 q451
                                                                               have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q322 (⟨1000000000000000000, 0, 5998⟩) (⟨0, 1000000000000000000, 5998⟩) rfl
                                                                               have q456 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q455 (@RankCircuits.Cash.Proof.azl ℝ q5 q33)
                                                                               have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨1012005000000000000, 0, 5998⟩) (⟨0, 1012005000000000000, 5998⟩) rfl
                                                                               have q458 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q105 (⟨0, 43991011993005999, 5998⟩) (⟨43991011993005999, 0, 5998⟩) rfl
                                                                               have q459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q457 q458 q6
                                                                               have q460 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q459 q456 (@RankCircuits.Cash.Proof.azl ℝ q5 q33)
                                                                               have q461 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q370 q371) (RankCircuits.Cash.Proof.node q379 q377)
                                                                                 (RankCircuits.Cash.Proof.node q435 q436) (RankCircuits.Cash.Proof.node q441 q402) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q33
                                                                                 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q33) q454 q460 q34
                                                                               have q464 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨199800, 0, 59990004994000⟩) rfl
                                                                               have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199800, 0, 59990004994000⟩) (⟨199800, 0, 59990004994000⟩) q14 rfl
                                                                               have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2000001, 0, 0⟩) (⟨199800, 0, 59990004994000⟩) (⟨399600199800, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q467 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q465 q466 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨199800, 0, 59990004994000⟩) (⟨0, 199800000000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000002, 0⟩) (⟨199800, 0, 59990004994000⟩) (⟨0, 199800399600, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q471 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨199800, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨399600199800, 0, 59990004994000⟩ q43)) (RankCircuits.Cash.Proof.node
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨0, 199800000000, 59990004994000⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 199800399600, 59990004994000⟩ q8))
                                                                               have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q467 q470 q471
                                                                               have q474 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                                                               have q475 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨43931021998, 0, 59990004994000⟩) rfl
                                                                               have q476 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43931021998, 0, 59990004994000⟩) (⟨43931021998, 0, 59990004994000⟩) q14 rfl
                                                                               have q477 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q474 q475 q476
                                                                               have q478 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨5999000, 0, 59990004994000⟩) rfl
                                                                               have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨202000401, 0, 0⟩) (⟨5999000, 0, 59990004994000⟩) (⟨1211800405599000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5999000, 0, 59990004994000⟩) (⟨5999000, 0, 59990004994000⟩) q14 rfl
                                                                               have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨200000000, 0, 0⟩) (⟨5999000, 0, 59990004994000⟩) (⟨1199800000000000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
                                                                               have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q480 q481 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q483 := RankCircuits.Cash.Proof.leaf ⟨1199800000000000, 0, 59990004994000⟩ q152
                                                                               let q484 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5999000, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q483
                                                                               let q485 := RankCircuits.Cash.Proof.leaf ⟨1211800405599000, 0, 59990004994000⟩ q43
                                                                               have q486 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q482 q479 (@RankCircuits.Cash.Proof.aj ℝ q5 q484 q485)
                                                                               have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 401000200, 0⟩) (⟨5999000, 0, 59990004994000⟩) (⟨0, 2405600199800000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000202, 0⟩) (⟨5999000, 0, 59990004994000⟩) (⟨0, 6000211798000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q489 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q487 q488 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q490 := RankCircuits.Cash.Proof.leaf ⟨0, 2405600199800000, 59990004994000⟩ q64
                                                                               have q491 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q484 q485) (RankCircuits.Cash.Proof.node q490 (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 6000211798000, 59990004994000⟩ q8))
                                                                               have q492 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q489 q491
                                                                               have q495 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q25 (@RankCircuits.Cash.Proof.azl ℝ q5 q26)
                                                                               have q497 := fun (q494 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q495 q494
                                                                               let q499 := RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                               have q500 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q499)
                                                                               have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q500 rfl
                                                                               have q502 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (s.q⁻¹)) q501
                                                                               let q503 := RankCircuits.Cash.Proof.pre s.q 1 q499
                                                                               have q504 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q503 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q505 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q502 q504)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q507 := fun (q498 : s.q * s.q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q505 q498
                                                                               have q508 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 s.q)
                                                                               have q509 := Or.imp q497 q507 (And.right (And.right (And.right q508)))
                                                                               have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q513 := fun (q510 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q26) =>
                                                                                 have q512 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q510 q11 q511 :); (RankCircuits.Cash.Proof.hfalse q512 :)
                                                                               have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q503) (@Eq.refl Bool true)
                                                                               have q515 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 (@RankCircuits.Cash.Proof.epsR ℝ q5 q499)
                                                                               have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q515 rfl
                                                                               let q517 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q503
                                                                               let q518 := RankCircuits.Cash.Proof.pre s.q 3 q499
                                                                               let q519 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q518
                                                                               have q520 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q514 q516 (@RankCircuits.Cash.Proof.ajs ℝ q5 q517 q519)
                                                                               have q521 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q520 (@RankCircuits.Cash.Proof.both ℝ _ _ q44 q519 q517 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q519)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ q44 q517) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                               have q522 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q499)
                                                                               have q523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q522 rfl
                                                                               let q524 := RankCircuits.Cash.Proof.pre s.q 2 q499
                                                                               let q525 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q524
                                                                               have q526 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q523 (@RankCircuits.Cash.Proof.ajs ℝ q5 q58 q525)
                                                                               have q527 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q519) (RankCircuits.Cash.Proof.node q44 q517)) (RankCircuits.Cash.Proof.node q525 q58)
                                                                               have q528 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q521 q526 q527
                                                                               have q529 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q509 q513) q528
                                                                               have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨998800200, 0, 59990004994000⟩) (⟨998800200, 0, 59990004994000⟩) q14 rfl
                                                                               have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨998800200, 0, 59990004994000⟩) (⟨0, 998800200, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q518) (@Eq.refl Bool true)
                                                                               let q532 := RankCircuits.Cash.Proof.leaf ⟨0, 998800200, 59990004994000⟩ q518
                                                                               have q533 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨998800200, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q532
                                                                               have q534 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q530 q531 q533
                                                                               have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨998800200, 0, 59990004994000⟩) (⟨998800200, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨998800200, 0, 59990004994000⟩) (⟨0, 998800200, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q503) rfl
                                                                               let q537 := RankCircuits.Cash.Proof.leaf ⟨998800200, 0, 59990004994000⟩ q43
                                                                               let q538 := RankCircuits.Cash.Proof.leaf ⟨0, 998800200, 59990004994000⟩ q503
                                                                               have q539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q535 q536 (@RankCircuits.Cash.Proof.aj ℝ q5 q537 q538)
                                                                               let q540 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨998800200, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q532
                                                                               let q541 := RankCircuits.Cash.Proof.node q537 q538
                                                                               have q542 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q534 q539 (@RankCircuits.Cash.Proof.aj ℝ q5 q540 q541)
                                                                               have q543 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨998800200, 0, 59990004994000⟩) (⟨1997600400, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q524) (@Eq.refl Bool true)
                                                                               have q544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨998800200, 0, 59990004994000⟩) (⟨0, 1997600400, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               let q545 := RankCircuits.Cash.Proof.leaf ⟨1997600400, 0, 59990004994000⟩ q524
                                                                               let q546 := RankCircuits.Cash.Proof.leaf ⟨0, 1997600400, 59990004994000⟩ q8
                                                                               have q547 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q543 q544 (@RankCircuits.Cash.Proof.aj ℝ q5 q545 q546)
                                                                               have q548 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q540 q541) (RankCircuits.Cash.Proof.node q545 q546)
                                                                               have q549 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q542 q547 q548
                                                                               have q550 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨5999000, 0, 59990004994000⟩) (⟨998800200, 0, 59990004994000⟩)
                                                                                 (⟨1004799200, 0, 59990004994000⟩) rfl
                                                                               let q551 := RankCircuits.Cash.Proof.node q483 q532
                                                                               have q552 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1004799200, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                               have q553 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q550 (@RankCircuits.Cash.Proof.aj ℝ q5 q483 q532) q552
                                                                               have q554 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨1211800405599000, 0, 59990004994000⟩) (⟨998800200, 0, 59990004994000⟩)
                                                                                 (⟨1211801404399200, 0, 59990004994000⟩) rfl
                                                                               let q555 := RankCircuits.Cash.Proof.leaf ⟨1211801404399200, 0, 59990004994000⟩ q43
                                                                               have q556 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q554 (@RankCircuits.Cash.Proof.aj ℝ q5 q555 q538)
                                                                               let q557 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1004799200, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                               let q558 := RankCircuits.Cash.Proof.node q555 q538
                                                                               have q559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 q556 (@RankCircuits.Cash.Proof.aj ℝ q5 q557 q558)
                                                                               have q560 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 6000211798000, 59990004994000⟩) (⟨0, 1997600400, 59990004994000⟩)
                                                                                 (⟨0, 6002209398400, 59990004994000⟩) rfl
                                                                               let q561 := RankCircuits.Cash.Proof.node q490 q545
                                                                               let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 6002209398400, 59990004994000⟩ q8
                                                                               have q563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q490 q545) q560 (@RankCircuits.Cash.Proof.aj ℝ q5 q561 q562)
                                                                               let q564 := RankCircuits.Cash.Proof.node q561 q562
                                                                               have q565 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q557 q558) q564
                                                                               have q566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q559 q563 q565
                                                                               have q568 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨43931021998, 0, 59990004994000⟩) (⟨1004799200, 0, 59990004994000⟩)
                                                                                 (⟨44935821198, 0, 59990004994000⟩) rfl
                                                                               have q569 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨44935821198, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                               let q570 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨44935821198, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                               have q571 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1004799200, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨43931021998, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨44935821198, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q570 q568 q569
                                                                               have q572 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q571 (@RankCircuits.Cash.Proof.aj ℝ q5 q570 q558)
                                                                               have q573 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q570 q558) q564
                                                                               have q574 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q572 q573
                                                                               have q576 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨199800, 0, 59990004994000⟩) (⟨44935821198, 0, 59990004994000⟩)
                                                                                 (⟨44936020998, 0, 59990004994000⟩) rfl
                                                                               have q577 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨44936020998, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                               let q578 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨44936020998, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                               have q579 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨44935821198, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q551
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨199800, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨44936020998, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q578 q576 q577
                                                                               have q580 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨399600199800, 0, 59990004994000⟩) (⟨1211801404399200, 0, 59990004994000⟩)
                                                                                 (⟨1212201004599000, 0, 59990004994000⟩) rfl
                                                                               let q581 := RankCircuits.Cash.Proof.leaf ⟨1212201004599000, 0, 59990004994000⟩ q43
                                                                               have q582 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q580 (@RankCircuits.Cash.Proof.aj ℝ q5 q581 q538)
                                                                               let q583 := RankCircuits.Cash.Proof.node q581 q538
                                                                               have q584 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q579 q582 (@RankCircuits.Cash.Proof.aj ℝ q5 q578 q583)
                                                                               have q585 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 199800399600, 59990004994000⟩) (⟨0, 6002209398400, 59990004994000⟩)
                                                                                 (⟨0, 6202009798000, 59990004994000⟩) rfl
                                                                               have q586 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨0, 199800000000, 59990004994000⟩) (⟨0, 2405600199800000, 59990004994000⟩)
                                                                                 (⟨0, 2405799999800000, 59990004994000⟩) rfl
                                                                               let q587 := RankCircuits.Cash.Proof.leaf ⟨0, 2405799999800000, 59990004994000⟩ q64
                                                                               have q588 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q586 (@RankCircuits.Cash.Proof.aj ℝ q5 q587 q545)
                                                                               let q589 := RankCircuits.Cash.Proof.node q587 q545
                                                                               let q590 := RankCircuits.Cash.Proof.leaf ⟨0, 6202009798000, 59990004994000⟩ q8
                                                                               have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q588 q585 (@RankCircuits.Cash.Proof.aj ℝ q5 q589 q590)
                                                                               have q592 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q578 q583) (RankCircuits.Cash.Proof.node q589 q590)
                                                                               have q593 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q584 q591 q592
                                                                               have q595 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1199800000000000, 0, 59990004994000⟩) rfl
                                                                               have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2006001, 0⟩) (⟨1199800000000000, 0, 59990004994000⟩) (⟨0, 2406799999800000000000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
                                                                               have q597 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8797797599, 0, 199999⟩) (⟨1199800000000000, 0, 59990004994000⟩) (⟨52777987796401000000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q598 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q596 q597 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨506003503, 0, 499⟩) (⟨1199800000000000, 0, 59990004994000⟩) (⟨1214206005798800000000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1199800000000000, 0, 59990004994000⟩) (⟨1199800000000000000000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q322) rfl
                                                                               have q601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4399, 99999⟩) (⟨1199800000000000, 0, 59990004994000⟩) (⟨0, 52779202000000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q602 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q600 q601 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q603 := RankCircuits.Cash.Proof.leaf ⟨1214206005798800000000, 0, 59990004994000⟩ q64
                                                                               let q604 := RankCircuits.Cash.Proof.leaf ⟨1199800000000000000000, 0, 59990004994000⟩ q322
                                                                               let q605 := RankCircuits.Cash.Proof.node q604 (RankCircuits.Cash.Proof.leaf ⟨0, 52779202000000, 59990004994000⟩ q8)
                                                                               have q606 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q599 q602 (@RankCircuits.Cash.Proof.aj ℝ q5 q603 q605)
                                                                               let q607 := RankCircuits.Cash.Proof.leaf ⟨0, 2406799999800000000000, 59990004994000⟩ q152
                                                                               let q608 := RankCircuits.Cash.Proof.leaf ⟨52777987796401000000, 0, 59990004994000⟩ q43
                                                                               let q609 := RankCircuits.Cash.Proof.node q603 q605
                                                                               have q610 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q607 q608) q609
                                                                               have q611 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q598 q606 q610
                                                                               have q613 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 49930021998, 59990004994000⟩) (⟨0, 49930021998, 59990004994000⟩) q14 rfl
                                                                               have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 49930021998, 59990004994000⟩) (⟨49930021998, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q503) rfl
                                                                               let q615 := RankCircuits.Cash.Proof.leaf ⟨49930021998, 0, 59990004994000⟩ q503
                                                                               have q616 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 49930021998, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q615
                                                                               have q617 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q613 q614 q616
                                                                               have q618 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q509 q513) q617
                                                                               have q619 := @RankCircuits.Cash.Proof.ajs ℝ q5 q607 (RankCircuits.Cash.Proof.leaf ⟨0, 49930021998, 59990004994000⟩ RankCircuits.Cash.Proof.eps)
                                                                               let q620 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 49930021998, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q607
                                                                               let q621 := RankCircuits.Cash.Proof.node q608 q615
                                                                               have q622 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q619 (@RankCircuits.Cash.Proof.aj ℝ q5 q608 q615) (@RankCircuits.Cash.Proof.aj ℝ q5 q620 q621)
                                                                               have q623 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q620 q621) q609
                                                                               have q624 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q622 q623
                                                                               have q626 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨44936020998, 0, 59990004994000⟩) (⟨0, 49930021998, 59990004994000⟩)
                                                                                 (⟨0, 4994001000, 59990004994000⟩) rfl
                                                                               have q627 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q152 (⟨1199800000000000, 0, 59990004994000⟩) (⟨0, 2406799999800000000000, 59990004994000⟩)
                                                                                 (⟨0, 2406798800000000000000, 59990004994000⟩) rfl
                                                                               let q628 := RankCircuits.Cash.Proof.leaf ⟨0, 2406798800000000000000, 59990004994000⟩ q152
                                                                               have q629 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q627 (@RankCircuits.Cash.Proof.aj ℝ q5 q628 q532)
                                                                               let q630 := RankCircuits.Cash.Proof.node q628 q532
                                                                               have q631 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4994001000, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q630
                                                                               have q632 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q629 q631
                                                                               have q633 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨1212201004599000, 0, 59990004994000⟩) (⟨52777987796401000000, 0, 59990004994000⟩)
                                                                                 (⟨52779199997405599000, 0, 59990004994000⟩) rfl
                                                                               have q634 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q503 (⟨0, 998800200, 59990004994000⟩) (⟨49930021998, 0, 59990004994000⟩) (⟨48931221798, 0, 59990004994000⟩) rfl
                                                                               let q635 := RankCircuits.Cash.Proof.leaf ⟨52779199997405599000, 0, 59990004994000⟩ q43
                                                                               let q636 := RankCircuits.Cash.Proof.leaf ⟨48931221798, 0, 59990004994000⟩ q503
                                                                               have q637 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q633 q634 (@RankCircuits.Cash.Proof.aj ℝ q5 q635 q636)
                                                                               let q638 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4994001000, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q630
                                                                               let q639 := RankCircuits.Cash.Proof.node q635 q636
                                                                               have q640 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q632 q637 (@RankCircuits.Cash.Proof.aj ℝ q5 q638 q639)
                                                                               have q641 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨0, 2405799999800000, 59990004994000⟩) (⟨1214206005798800000000, 0, 59990004994000⟩)
                                                                                 (⟨1214203599998800200000, 0, 59990004994000⟩) rfl
                                                                               let q642 := RankCircuits.Cash.Proof.leaf ⟨1214203599998800200000, 0, 59990004994000⟩ q64
                                                                               have q643 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q641 (@RankCircuits.Cash.Proof.aj ℝ q5 q642 q545)
                                                                               have q644 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 6202009798000, 59990004994000⟩) (⟨0, 52779202000000, 59990004994000⟩)
                                                                                 (⟨0, 58981211798000, 59990004994000⟩) rfl
                                                                               let q645 := RankCircuits.Cash.Proof.leaf ⟨0, 58981211798000, 59990004994000⟩ q8
                                                                               have q646 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q644 (@RankCircuits.Cash.Proof.aj ℝ q5 q604 q645)
                                                                               let q647 := RankCircuits.Cash.Proof.node q642 q545
                                                                               let q648 := RankCircuits.Cash.Proof.node q604 q645
                                                                               have q649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q643 q646 (@RankCircuits.Cash.Proof.aj ℝ q5 q647 q648)
                                                                               have q650 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q638 q639) (RankCircuits.Cash.Proof.node q647 q648)
                                                                               have q651 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q640 q649 q650
                                                                               have q653 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1199800000000000000000, 0, 59990004994000⟩) rfl
                                                                               have q654 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1003, 0, 499⟩) (⟨1199800000000000000000, 0, 59990004994000⟩) (⟨2406798800000000000000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
                                                                               have q655 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4399, 99999⟩) (⟨1199800000000000000000, 0, 59990004994000⟩) (⟨0, 52779202000000000000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q656 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q654 q655 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 202401, 199999⟩) (⟨1199800000000000000000, 0, 59990004994000⟩)
                                                                                 (⟨0, 1214203599000000000000, 59990004994000⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1199800000000000000000, 0, 59990004994000⟩) (⟨0, 1199800000000000000000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q322) rfl
                                                                               have q659 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q657 q658 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               let q660 := RankCircuits.Cash.Proof.leaf ⟨2406798800000000000000, 0, 59990004994000⟩ q152
                                                                               let q661 := RankCircuits.Cash.Proof.leaf ⟨0, 1199800000000000000000, 59990004994000⟩ q322
                                                                               have q662 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q660 (RankCircuits.Cash.Proof.leaf ⟨0, 52779202000000000000, 59990004994000⟩ q43))
                                                                                 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1214203599000000000000, 59990004994000⟩ q64) q661)
                                                                               have q663 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q656 q659 q662
                                                                               have q667 := fun (q665 : 0 < s.q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (s.q⁻¹)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q6)
                                                                                 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q665
                                                                               have q670 := fun (q668 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q495 q668
                                                                               have q673 := fun (q671 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q26) =>
                                                                                 have q672 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q671 q11 q511 :); (RankCircuits.Cash.Proof.hfalse q672 :)
                                                                               have q674 := Or.resolve_right (Or.imp q667 q670 (And.left (And.right q508))) q673
                                                                               have q675 := RankCircuits.Cash.Proof.preL s.q _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q5 q499)
                                                                               have q676 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 202401, 199999⟩) (⟨1, 0, 0⟩) (⟨0, 202401, 199999⟩) q675 rfl
                                                                               have q677 := RankCircuits.Cash.Proof.preL s.q _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q5 q499)
                                                                               have q678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q677 rfl
                                                                               let q679 := RankCircuits.Cash.Proof.pre s.q 4 q499
                                                                               let q680 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q679
                                                                               let q681 := RankCircuits.Cash.Proof.leaf ⟨0, 202401, 199999⟩ q524
                                                                               have q682 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q678 q676 (@RankCircuits.Cash.Proof.ajs ℝ q5 q680 q681)
                                                                               have q683 := RankCircuits.Cash.Proof.preL s.q _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q5 q499)
                                                                               have q684 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1003, 0, 499⟩) (⟨1, 0, 0⟩) (⟨1003, 0, 499⟩) q683 rfl
                                                                               have q685 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4399, 99999⟩) (⟨1, 0, 0⟩) (⟨0, 4399, 99999⟩) q500 rfl
                                                                               let q686 := RankCircuits.Cash.Proof.leaf ⟨1003, 0, 499⟩ q518
                                                                               let q687 := RankCircuits.Cash.Proof.leaf ⟨0, 4399, 99999⟩ q503
                                                                               have q688 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q684 q685 (@RankCircuits.Cash.Proof.aj ℝ q5 q686 q687)
                                                                               have q689 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node q681 q680) (RankCircuits.Cash.Proof.node q686 q687)
                                                                               have q690 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q682 q688 q689
                                                                               have q692 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨998800200000, 0, 59990004994000⟩) rfl
                                                                               have q693 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1003, 0, 499⟩) (⟨998800200000, 0, 59990004994000⟩) (⟨2003593201200, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q518) rfl
                                                                               have q694 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4399, 99999⟩) (⟨998800200000, 0, 59990004994000⟩) (⟨0, 43937220798, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q503) rfl
                                                                               let q695 := RankCircuits.Cash.Proof.leaf ⟨2003593201200, 0, 59990004994000⟩ q518
                                                                               let q696 := RankCircuits.Cash.Proof.leaf ⟨0, 43937220798, 59990004994000⟩ q503
                                                                               have q697 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q693 q694 (@RankCircuits.Cash.Proof.aj ℝ q5 q695 q696)
                                                                               have q698 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 202401, 199999⟩) (⟨998800200000, 0, 59990004994000⟩) (⟨0, 1010790796401, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q524) rfl
                                                                               have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨998800200000, 0, 59990004994000⟩) (⟨0, 998800200000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q679) (@Eq.refl Bool true)
                                                                               let q700 := RankCircuits.Cash.Proof.leaf ⟨0, 1010790796401, 59990004994000⟩ q524
                                                                               let q701 := RankCircuits.Cash.Proof.leaf ⟨0, 998800200000, 59990004994000⟩ q679
                                                                               have q702 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q698 q699 (@RankCircuits.Cash.Proof.aj ℝ q5 q700 q701)
                                                                               have q703 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q695 q696) (RankCircuits.Cash.Proof.node q700 q701)
                                                                               have q704 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q697 q702 q703
                                                                               have q707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
                                                                               have q708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q522 rfl
                                                                               have q709 := @RankCircuits.Cash.Proof.ajs ℝ q5 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q524)
                                                                               have q710 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q707 q708 q709
                                                                               have q711 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q509 q513) q710
                                                                               have q712 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4994001, 59990004994000⟩) (⟨4994001, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q524) rfl
                                                                               have q713 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4994001, 59990004994000⟩) (⟨0, 4994001, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               have q714 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4994001, 0, 59990004994000⟩ q524) (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨0, 4994001, 59990004994000⟩ q8)
                                                                               have q715 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q712 q713 q714
                                                                               have q716 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 3 (@RankCircuits.Cash.Proof.epsR ℝ q5 q499)
                                                                               have q717 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 200, 0⟩) (⟨200, 0, 0⟩) q716 rfl
                                                                               have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 202, 0⟩) (⟨202, 0, 0⟩) q522 rfl
                                                                               let q719 := RankCircuits.Cash.Proof.leaf ⟨200, 0, 0⟩ q679
                                                                               let q720 := RankCircuits.Cash.Proof.leaf ⟨202, 0, 0⟩ q524
                                                                               have q721 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q717 q718 (@RankCircuits.Cash.Proof.ajs ℝ q5 q719 q720)
                                                                               let q722 := RankCircuits.Cash.Proof.node q119 q720
                                                                               let q723 := RankCircuits.Cash.Proof.node q719 q128
                                                                               have q724 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q119 q720) (@RankCircuits.Cash.Proof.ajs ℝ q5 q128 q719)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ q5 q722 q723)
                                                                               have q725 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q145 q721 q724
                                                                               have q726 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨401, 0, 0⟩) (⟨0, 401, 0⟩) q515 rfl
                                                                               let q727 := RankCircuits.Cash.Proof.leaf ⟨0, 401, 0⟩ q518
                                                                               have q728 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q514 q726 (@RankCircuits.Cash.Proof.ajs ℝ q5 q517 q727)
                                                                               have q729 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q727
                                                                               let q730 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q727
                                                                               let q731 := RankCircuits.Cash.Proof.node q124 q517
                                                                               have q732 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q729 (@RankCircuits.Cash.Proof.aj ℝ q5 q124 q517) (@RankCircuits.Cash.Proof.aj ℝ q5 q730 q731)
                                                                               have q733 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q728 q732
                                                                               have q734 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q730 q731) (RankCircuits.Cash.Proof.node q722 q723)
                                                                               have q735 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q733 q725 q734
                                                                               have q736 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q509 q513) q735
                                                                               have q737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨4994001000, 0, 59990004994000⟩) q14 rfl
                                                                               have q738 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 401, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨0, 2002594401000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q518) rfl
                                                                               let q739 := RankCircuits.Cash.Proof.leaf ⟨0, 2002594401000, 59990004994000⟩ q518
                                                                               have q740 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4994001000, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q739
                                                                               have q741 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q737 q738 q740
                                                                               have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨401, 0, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨2002594401000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q43) rfl
                                                                               have q743 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨0, 4994001000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q503) rfl
                                                                               let q744 := RankCircuits.Cash.Proof.leaf ⟨2002594401000, 0, 59990004994000⟩ q43
                                                                               let q745 := RankCircuits.Cash.Proof.leaf ⟨0, 4994001000, 59990004994000⟩ q503
                                                                               have q746 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q742 q743 (@RankCircuits.Cash.Proof.aj ℝ q5 q744 q745)
                                                                               let q747 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4994001000, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q739
                                                                               let q748 := RankCircuits.Cash.Proof.node q744 q745
                                                                               have q749 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q741 q746 (@RankCircuits.Cash.Proof.aj ℝ q5 q747 q748)
                                                                               have q750 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 200, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨0, 998800200000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
                                                                               have q751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨202, 0, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨1008788202000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q524) rfl
                                                                               let q752 := RankCircuits.Cash.Proof.leaf ⟨0, 998800200000, 59990004994000⟩ q64
                                                                               let q753 := RankCircuits.Cash.Proof.leaf ⟨1008788202000, 0, 59990004994000⟩ q524
                                                                               have q754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q750 q751 (@RankCircuits.Cash.Proof.aj ℝ q5 q752 q753)
                                                                               have q755 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨998800200000, 0, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q679) rfl
                                                                               have q756 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 202, 0⟩) (⟨4994001000, 0, 59990004994000⟩) (⟨0, 1008788202000, 59990004994000⟩)
                                                                                 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                                                               let q757 := RankCircuits.Cash.Proof.leaf ⟨998800200000, 0, 59990004994000⟩ q679
                                                                               let q758 := RankCircuits.Cash.Proof.leaf ⟨0, 1008788202000, 59990004994000⟩ q8
                                                                               have q759 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q755 q756 (@RankCircuits.Cash.Proof.aj ℝ q5 q757 q758)
                                                                               let q760 := RankCircuits.Cash.Proof.node q752 q753
                                                                               let q761 := RankCircuits.Cash.Proof.node q757 q758
                                                                               have q762 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q754 q759 (@RankCircuits.Cash.Proof.aj ℝ q5 q760 q761)
                                                                               let q763 := RankCircuits.Cash.Proof.node q747 q748
                                                                               have q764 := @RankCircuits.Cash.Proof.aj ℝ q5 q763 (RankCircuits.Cash.Proof.node q760 q761)
                                                                               have q765 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q749 q762 q764
                                                                               have q766 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q524 (⟨4994001, 0, 59990004994000⟩) (⟨1008788202000, 0, 59990004994000⟩)
                                                                                 (⟨1008793196001, 0, 59990004994000⟩) rfl
                                                                               let q767 := RankCircuits.Cash.Proof.leaf ⟨1008793196001, 0, 59990004994000⟩ q524
                                                                               have q768 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q766 (@RankCircuits.Cash.Proof.aj ℝ q5 q752 q767)
                                                                               have q769 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 4994001, 59990004994000⟩) (⟨0, 1008788202000, 59990004994000⟩) (⟨0, 1008793196001, 59990004994000⟩) rfl
                                                                               let q770 := RankCircuits.Cash.Proof.leaf ⟨0, 1008793196001, 59990004994000⟩ q8
                                                                               have q771 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q769 (@RankCircuits.Cash.Proof.aj ℝ q5 q757 q770)
                                                                               let q772 := RankCircuits.Cash.Proof.node q752 q767
                                                                               let q773 := RankCircuits.Cash.Proof.node q757 q770
                                                                               have q774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q768 q771 (@RankCircuits.Cash.Proof.aj ℝ q5 q772 q773)
                                                                               have q775 := @RankCircuits.Cash.Proof.aj ℝ q5 q763 (RankCircuits.Cash.Proof.node q772 q773)
                                                                               have q776 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q774 q775
                                                                               have q777 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q711 q715) (RankCircuits.Cash.Proof.heqMul _ _ _ q736 q765) q776
                                                                               have q778 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q518 (⟨2003593201200, 0, 59990004994000⟩) (⟨0, 2002594401000, 59990004994000⟩)
                                                                                 (⟨998800200, 0, 59990004994000⟩) rfl
                                                                               let q779 := RankCircuits.Cash.Proof.leaf ⟨998800200, 0, 59990004994000⟩ q518
                                                                               have q780 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q778 (@RankCircuits.Cash.Proof.aj ℝ q5 q660 q779)
                                                                               let q781 := RankCircuits.Cash.Proof.node q660 q779
                                                                               have q782 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4994001000, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q781
                                                                               have q783 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q780 q782
                                                                               have q784 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q43 (⟨0, 52779202000000000000, 59990004994000⟩) (⟨2002594401000, 0, 59990004994000⟩)
                                                                                 (⟨0, 52779199997405599000, 59990004994000⟩) rfl
                                                                               have q785 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q503 (⟨0, 43937220798, 59990004994000⟩) (⟨0, 4994001000, 59990004994000⟩) (⟨0, 48931221798, 59990004994000⟩) rfl
                                                                               let q786 := RankCircuits.Cash.Proof.leaf ⟨0, 52779199997405599000, 59990004994000⟩ q43
                                                                               let q787 := RankCircuits.Cash.Proof.leaf ⟨0, 48931221798, 59990004994000⟩ q503
                                                                               have q788 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q784 q785 (@RankCircuits.Cash.Proof.aj ℝ q5 q786 q787)
                                                                               have q789 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨4994001000, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q781) (RankCircuits.Cash.Proof.node q786 q787)
                                                                               have q790 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q783 q788 q789
                                                                               have q791 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q64 (⟨0, 1214203599000000000000, 59990004994000⟩) (⟨0, 998800200000, 59990004994000⟩)
                                                                                 (⟨0, 1214203599998800200000, 59990004994000⟩) rfl
                                                                               have q792 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q524 (⟨0, 1010790796401, 59990004994000⟩) (⟨1008793196001, 0, 59990004994000⟩)
                                                                                 (⟨0, 1997600400, 59990004994000⟩) rfl
                                                                               let q793 := RankCircuits.Cash.Proof.leaf ⟨0, 1214203599998800200000, 59990004994000⟩ q64
                                                                               let q794 := RankCircuits.Cash.Proof.leaf ⟨0, 1997600400, 59990004994000⟩ q524
                                                                               have q795 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q791 q792 (@RankCircuits.Cash.Proof.aj ℝ q5 q793 q794)
                                                                               have q796 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q679 (⟨0, 998800200000, 59990004994000⟩) (⟨998800200000, 0, 59990004994000⟩) rfl
                                                                               have q797 := @RankCircuits.Cash.Proof.left0 ℝ _ q701 q661 q757 RankCircuits.Cash.Proof.z q661 q796 (@RankCircuits.Cash.Proof.azl ℝ q5 q661)
                                                                               have q798 := @RankCircuits.Cash.Proof.right0 ℝ _ q757 q770 (RankCircuits.Cash.Proof.node q701 q661) q661 (RankCircuits.Cash.Proof.node q661 q770) q797
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ q5 q661 q770)
                                                                               have q799 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q793 q794) (RankCircuits.Cash.Proof.node q661 q770)
                                                                               have q800 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q795 q798 q799
                                                                               have q801 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q790 q800 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q803 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 4994001000, 59990004994000⟩) (⟨4994001000, 0, 59990004994000⟩) rfl
                                                                               have q804 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨0, 2406798800000000000000, 59990004994000⟩) (⟨2406798800000000000000, 0, 59990004994000⟩) rfl
                                                                               have q805 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q518 (⟨0, 998800200, 59990004994000⟩) (⟨998800200, 0, 59990004994000⟩) rfl
                                                                               have q806 := @RankCircuits.Cash.Proof.both ℝ _ q628 q532 q660 q779 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q804 q805 q6
                                                                               have q807 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4994001000, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q630
                                                                                 (RankCircuits.Cash.Proof.leaf ⟨4994001000, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q781 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q803 q806 q6
                                                                               have q808 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q43 (⟨52779199997405599000, 0, 59990004994000⟩) (⟨0, 52779199997405599000, 59990004994000⟩) rfl
                                                                               have q809 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q503 (⟨48931221798, 0, 59990004994000⟩) (⟨0, 48931221798, 59990004994000⟩) rfl
                                                                               have q810 := @RankCircuits.Cash.Proof.both ℝ _ q635 q636 q786 q787 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q808 q809 q6
                                                                               have q811 := @RankCircuits.Cash.Proof.both ℝ _ q638 q639 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                 ⟨4994001000, 0, 59990004994000⟩ RankCircuits.Cash.Proof.eps) q781)
                                                                                 (RankCircuits.Cash.Proof.node q786 q787) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q807 q810 q6
                                                                               have q812 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨1214203599998800200000, 0, 59990004994000⟩) (⟨0, 1214203599998800200000, 59990004994000⟩) rfl
                                                                               have q813 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q524 (⟨1997600400, 0, 59990004994000⟩) (⟨0, 1997600400, 59990004994000⟩) rfl
                                                                               have q814 := @RankCircuits.Cash.Proof.both ℝ _ q642 q545 q793 q794 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q812 q813 q6
                                                                               have q815 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q322 (⟨1199800000000000000000, 0, 59990004994000⟩) (⟨0, 1199800000000000000000, 59990004994000⟩) rfl
                                                                               have q816 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨0, 58981211798000, 59990004994000⟩) (⟨0, 1008793196001, 59990004994000⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q817 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q815 q816 (@RankCircuits.Cash.Proof.azl ℝ q5 q26)
                                                                               have q818 := @RankCircuits.Cash.Proof.both ℝ _ q647 q648 (RankCircuits.Cash.Proof.node q793 q794)
                                                                                 (RankCircuits.Cash.Proof.node q661 q770) RankCircuits.Cash.Proof.z q26 q26 q814 q817 (@RankCircuits.Cash.Proof.azl ℝ q5 q26)
                                                                               have q819 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q811 q818 (@RankCircuits.Cash.Proof.azl ℝ q5 q26)
                                                                               have q822 := fun (q1 : (¬1 - 10 ^ 4 * s.q ≤ (1 - 1000 * s.q) * ((1 - 200 * s.q) * ((1 - s.q) * (1 - s.q))) :)) =>
                                                                                 have q300 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q299 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                 have q311 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q300 q301 q310 :);
                                                                                 have q342 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q311 q341 :);
                                                                                 have q357 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q342 q343 q356 :);
                                                                                 have q358 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q240 q357
                                                                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q348 q350 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q348)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ q350)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                 have q383 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q232 q358 q382 :);
                                                                                 have q392 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q311 q391 :);
                                                                                 have q405 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q392 q393 q404 :);
                                                                                 have q414 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q405 q413
                                                                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q400 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q400 _)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q401 q402 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q401 _)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ q402)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                 have q445 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q414 q432 q444 :);
                                                                                 have q462 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q383 q445 q461 :);
                                                                                 have q463 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q462 q54 q75 :);
                                                                                 have q473 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q463 q464 q472 :);
                                                                                 have q493 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ (@RankCircuits.Cash.Proof.hmul ℝ _ _ _ _ _ _ q462 q140 q166) q478 q492 :);
                                                                                 have q567 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q493 (RankCircuits.Cash.Proof.heqMul _ _ _ q529 q549) q566 :);
                                                                                 have q575 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q477 q567 q574 :);
                                                                                 have q594 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q473 q575 q593 :);
                                                                                 have q612 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ (@RankCircuits.Cash.Proof.hmul ℝ _ _ _ _ _ _ q462 q311 q341) q595 q611 :);
                                                                                 have q625 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q612 q618 q624 :);
                                                                                 have q652 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q594 q625 q651 :);
                                                                                 have q664 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q392 q653 q663 :);
                                                                                 have q691 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q311 q674 q690 :);
                                                                                 have q705 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q691 q692 q704 :);
                                                                                 have q706 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q664 q705
                                                                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q660 _ q695 q696 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q660 q695)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ q696) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ _ q661 q700 q701 _ _ _
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ q700) (@RankCircuits.Cash.Proof.ajs ℝ _ q661 q701) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                                 have q802 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q706 q777 q801 :);
                                                                                 have q820 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q652 q802 q819 :);
                                                                                 have q821 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q820 q24 :); (RankCircuits.Cash.Proof.hfalse q821 :)
                                                                               exact Classical.byContradiction q822)
  refine (mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc _ ((1-200*s.q) * _), mul_right_comm (1-200*s.q)]
  have p : 0 ≤ 1 - 1000*s.q := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                   have q8 := fun (q1 : ¬0 ≤ 1 - 1000 * s.q) => have q3 : ((1 - 1000 * s.q) : ℝ) < 0 := ((not_le.mp q1) :); have q5 : (s.q : ℝ) ≤ ((1 / 10 ^ 6 : ℝ) :) := ((And.left (And.right tiny)) :);
                                     have q6 : (0 : ℝ) < s.q := ((And.left tiny) :); (lt_irrefl _ (by linear_combination q3 + 1000000 * q5 + 999000 * q6 : (0 : ℝ) < 0) :)
                                   exact Classical.byContradiction q8)
  have q : 0 ≤ 1 - s.q := by (set_option backward.isDefEq.respectTransparency false in
                              have q4 := fun (q1 : ¬0 ≤ 1 - s.q) => have q2 : ((1 - s.q) : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination p + 1000 * q2 : (0 : ℝ) < 0) :)
                              exact Classical.byContradiction q4)
  gcongr _ * (?_ * (_ * ?_))
  · exact g.yield h
  · exact g.trim

end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
