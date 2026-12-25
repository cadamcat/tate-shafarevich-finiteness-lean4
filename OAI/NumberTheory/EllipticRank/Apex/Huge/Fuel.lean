-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Rows

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

theorem δ_pos : 0 < δ e := pow_pos e.eps_pos _

def F := e.s⁻¹ ^ 30

theorem F_pos : 0 < F e := pow_pos (inv_pos.mpr e.s_pos) _

theorem source_cone {p : Mom (I e)} :
    p ∈ (source e).cone ↔ 0 ≤ p none ∧ ∀ i, |p (some i)| ≤ p none * U e := by
  rw [Sector.cone_rect (c := 0) (w := fun _ => 2 * U e) rfl]
  simp [show p none * (2 * U e) / 2 = p none * U e by ring]

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

/-- Common multiplier sector. At vertical `δ`, centered transversely at
destination center; `F` broad compared with source, narrow compared
with displacement. -/
def fuel : Sector (I e) :=
  Sector.ofRect (fun i => T.c i / δ e) (fun _ => 2 * F e / δ e)
    (fun _ => div_pos (mul_pos zero_lt_two (F_pos e)) (δ_pos e))

theorem fuel_cone {p : Mom (I e)} :
    p ∈ T.fuel.cone ↔ 0 ≤ p none ∧ ∀ i,
      |p (some i) - p none / δ e * T.c i| ≤ p none / δ e * F e := by
  rw [fuel,Sector.cone_rect (Sector.coe_ofRect ..)]
  simp [show ∀ a x d : ℝ, a * (x/d) = a/d*x by intros; ring,
    show p none / δ e * (2 * F e) / 2 = p none / δ e * F e by ring]

private theorem share {c f q x y b : ℝ} (hc : 10*f ≤ q*c) (hf : 1 ≤ f)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : |x| ≤ f) (hy : |y-b*c| ≤ b*f)
    (hz : |x+y-c| ≤ 1) :
    1-q ≤ b ∧ b ≤ 1+q := by
  have cf : f < c := by (set_option backward.isDefEq.respectTransparency false in
                         have qq4 := fun (qq1 : ¬f < c) => have qq2 : (c : ℝ) ≤ f := ((not_lt.mp qq1) :);
                           (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (9 / 10)) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 10)) (sub_nonneg.mpr hq1)))
                                              (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr hf))) + (1 / 10) * (mul_nonneg (sub_nonneg.mpr qq2) (le_of_lt (sub_pos.mpr hq0))) + (1 / 10) * hc : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction qq4)
  rw [abs_le] at hx hy hz
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < c+f by linarith)
    linarith [mul_nonneg hq0.le (show 0 ≤ f by linarith)]
  · apply le_of_mul_le_mul_right _ (show 0 < c-f by linarith)
    linarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ f by linarith)]

set_option maxHeartbeats 4000000 in
/-- Range forced by just one far coordinate. -/
theorem range_problem :
    (problem e T.fuel Z).Range ((1-q e)*δ e) ((1+q e)*δ e) := by
  intro _ _ _ _ x hx y hy hz h
  obtain ⟨i,hi⟩ := T.far
  obtain ⟨hx0,hx⟩ := (source_cone e).mp hx
  obtain ⟨hy0,hy⟩ := T.fuel_cone.mp hy
  have g : |x (some i) + y (some i) - T.c i| ≤ T.w i / 2 := by
    simpa only [h,one_mul] using! ((Sector.cone_rect T.eq).mp hz).2 i
  have hx1 : x none ≤ 1 := h ▸ le_add_of_nonneg_right hy0
  rw [Set.mem_Icc, ← le_div_iff₀ (δ_pos e), ← div_le_iff₀ (δ_pos e)]
  refine share ?_ ?_ ?_ ?_ ?_ (hy i) (g.trans (by linarith only [(T.range i).2]))
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := e.s
     let q6 := q5⁻¹
     let q7 := RankCircuits.Cash.Proof.pre q6 30 RankCircuits.Cash.Proof.eps
     let q8 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q7
     let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
     let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     let q11 := RankCircuits.Cash.Proof.pre (T.c i) 1 RankCircuits.Cash.Proof.eps
     let q12 := RankCircuits.Cash.Proof.pre q5 20 q11
     let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     let q14 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q13) 1 RankCircuits.Cash.Proof.eps
     let q15 := RankCircuits.Cash.Proof.node q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
     have q16 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q8
     have q17 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q13
     have q19 := RankCircuits.Cash.Proof.preL q5 _ _ _ 20 (@RankCircuits.Cash.Proof.epsL ℝ q4 q11)
     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
     let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 20 RankCircuits.Cash.Proof.eps)
     have q23 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 10 10 q23) rfl
     let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 10 RankCircuits.Cash.Proof.eps)
     have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 5 5 q23) rfl
     let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5 RankCircuits.Cash.Proof.eps)
     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 1 q23) rfl
     let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q23) rfl
     let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
     have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q23) rfl
     have q37 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
     have q39 := fun (q34 : RankCircuits.Cash.L.D q35 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 1 1 _ (RankCircuits.Cash.L.packD _ _ q37) (RankCircuits.Cash.L.packD _ _ q37) q34 rfl
     have q41 := fun (q31 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q39) (RankCircuits.Cash.L.refute _ _ q39) q31 rfl
     have q43 := fun (q28 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ 1 _ (RankCircuits.Cash.L.refute _ _ q41) (RankCircuits.Cash.L.packD _ _ q37) q28 rfl
     have q45 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ (RankCircuits.Cash.L.refute _ _ q43) (RankCircuits.Cash.L.refute _ _ q43) q25 rfl
     have q47 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q45) (RankCircuits.Cash.L.refute _ _ q45) q21 rfl
     let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     have q50 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q49
     let q52 := RankCircuits.Cash.Proof.pre q6 500 RankCircuits.Cash.Proof.eps
     let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     have q54 := RankCircuits.Cash.Proof.preB q6 _ _ _ 250 250 q23
     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
     let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 250 RankCircuits.Cash.Proof.eps)
     have q58 := RankCircuits.Cash.Proof.preB q6 _ _ _ 125 125 q23
     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 125 RankCircuits.Cash.Proof.eps)
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 124 1 q23) rfl
     let q64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 124 RankCircuits.Cash.Proof.eps)
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 62 62 q23) rfl
     let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 62 RankCircuits.Cash.Proof.eps)
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 31 31 q23) rfl
     let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 31 RankCircuits.Cash.Proof.eps)
     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 30 1 q23) rfl
     let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q23) rfl
     let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 15 RankCircuits.Cash.Proof.eps)
     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q23) rfl
     let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 14 RankCircuits.Cash.Proof.eps)
     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q23) rfl
     let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 7 RankCircuits.Cash.Proof.eps)
     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q23) rfl
     let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 6 RankCircuits.Cash.Proof.eps)
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q23) rfl
     let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 3 RankCircuits.Cash.Proof.eps)
     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q23) rfl
     let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 2 RankCircuits.Cash.Proof.eps)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q23) rfl
     have q94 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q5)
     let q100 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q101
     have q103 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
     have q104 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q102 q103
     have q107 := fun (q99 : q5 ≤ 0) => have q105 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q104 q99 :); have q106 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q105)
       (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q101 (RankCircuits.Cash.L.packD _ _ q37)) :); (RankCircuits.Cash.L.botD _ q106 :)
     have q108 := fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps)) 6) => have q98 := (fun (q95 : 0 < q5⁻¹) =>
       have q96 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q5 q5 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)
       (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) q95 :); have q97 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q96) q93 :); (RankCircuits.Cash.L.botD _ q97 :) :); (Or.elim (And.left (And.right q94)) q98 q107 :)
     have q110 := fun (q90 : RankCircuits.Cash.L.D q91 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q92 _ _ _ (RankCircuits.Cash.L.refute _ _ q108) (RankCircuits.Cash.L.refute _ _ q108) q90 rfl
     have q112 := fun (q87 : RankCircuits.Cash.L.D q88 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q89 _ _ _ (RankCircuits.Cash.L.refute _ _ q110) (RankCircuits.Cash.L.refute _ _ q108) q87 rfl
     have q114 := fun (q84 : RankCircuits.Cash.L.D q85 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q86 _ _ _ (RankCircuits.Cash.L.refute _ _ q112) (RankCircuits.Cash.L.refute _ _ q112) q84 rfl
     have q116 := fun (q81 : RankCircuits.Cash.L.D q82 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q83 _ _ _ (RankCircuits.Cash.L.refute _ _ q114) (RankCircuits.Cash.L.refute _ _ q108) q81 rfl
     have q118 := fun (q78 : RankCircuits.Cash.L.D q79 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.refute _ _ q116) q78 rfl
     have q120 := fun (q75 : RankCircuits.Cash.L.D q76 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q108) q75 rfl
     have q122 := fun (q72 : RankCircuits.Cash.L.D q73 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q120) q72 rfl
     have q124 := fun (q69 : RankCircuits.Cash.L.D q70 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q108) q69 rfl
     have q126 := fun (q66 : RankCircuits.Cash.L.D q67 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q66 rfl
     have q128 := fun (q63 : RankCircuits.Cash.L.D q64 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q63 rfl
     have q130 := fun (q60 : RankCircuits.Cash.L.D q61 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q108) q60 rfl
     have q132 := fun (q56 : RankCircuits.Cash.L.D q57 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q59 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q56 rfl
     have q134 := fun (q51 : RankCircuits.Cash.L.D q53 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q132) q51 rfl
     have q135 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q6 1 _ q91 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q92)
       (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q89
     have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q86
     have q137 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q83
     have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q80
     have q139 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q138 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q77
     have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q74
     have q141 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q71
     have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q68
     have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q65
     have q144 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q143 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q62
     have q145 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q59
     have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q145 q55
     have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q148 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (T.c i)) (RankCircuits.Cash.Proof.normNeg _ _ _ q146 q147) (@RankCircuits.Cash.Proof.ajs ℝ _ q49 _)
     have q149 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q148 hi
     have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q152 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
     have q153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q151 q152
     have q154 := RankCircuits.Cash.L.negD _ _ 5 q153 (RankCircuits.Cash.L.packD _ _ q149)
     have q155 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q53
     have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q157 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.azr ℝ q4 q53)
     let q158 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
     have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q160 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q53) 1 RankCircuits.Cash.Proof.eps
     let q161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q160
     have q162 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q159 (@RankCircuits.Cash.Proof.azr ℝ q4 q161)
     let q163 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q158
     let q164 := RankCircuits.Cash.Proof.node q161 q163
     have q166 := fun (q48 : RankCircuits.Cash.L.D q49 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q155 q50 q157 q162 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q134) q48 q154 (@RankCircuits.Cash.L.topD ℝ q4 q164)
       (@Eq.refl Bool true)
     have q168 := fun (q18 : RankCircuits.Cash.L.D q13 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q47) (RankCircuits.Cash.L.refute _ _ q166) q18 rfl
     have q169 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl
     have q170 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 9⟩) rfl
     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q7) rfl
     have q172 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q140 q171
     have q173 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ q35 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)) q36) q33
     have q174 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q173 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q30
     have q175 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q174 q27
     have q176 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q175 q24
     have q177 := @RankCircuits.Cash.Proof.normMul ℝ _ (q5 ^ 20 :) (T.c i) q22 q49 q13 q176 (@RankCircuits.Cash.Proof.normAtom ℝ q4 (T.c i)) q20
     have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q179 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q e * T.c i) q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q177 q178
     have q180 := @RankCircuits.Cash.Proof.aj ℝ q4 q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
     have q181 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q172 q179 q180
     have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
     have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q12) (@Eq.refl Bool true)
     have q185 := @RankCircuits.Cash.Proof.aj ℝ q4 q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ q12)
     have q186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q184 q185
     have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
     have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q12) rfl
     have q190 := @RankCircuits.Cash.Proof.mulL ℝ _ q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ RankCircuits.Cash.Proof.eps) q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
       (RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)) q188 q189 q180
     have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q193 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q13 RankCircuits.Cash.Proof.z q8 q192 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)
     have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q196 := @RankCircuits.Cash.Proof.left1 ℝ _ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14) q195 RankCircuits.Cash.Proof.z q10 q194 (@RankCircuits.Cash.Proof.azr ℝ q4 q10)
     have q197 := RankCircuits.Cash.L.posScaleD _ _ _ _ q169 q188 (@RankCircuits.Cash.L.topD ℝ q4 q73)
     have q201 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
     have q202 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q204 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
     have q205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q203 q204
     have q206 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q202 q205)
     have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q23 rfl
     have q208 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q208 rfl
     have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q209 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q211 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q201 q210 q206
     have q212 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q211
     have q213 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨897430237490871546908127, 0, 2083324999999⟩) rfl
     have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨897430237490871546908127, 0, 2083324999999⟩) (⟨897430237490871546908127, 0, 2083324999999⟩) q23 rfl
     have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨897430237490871546908127, 0, 2083324999999⟩) (⟨0, 51788725421558532, 83332⟩) q208 rfl
     have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q217 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q212 q213 q216
     have q218 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q91
     let q219 := RankCircuits.Cash.Proof.pre (Real.log q6) 1 RankCircuits.Cash.Proof.eps
     have q220 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q219 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q221 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q6)
     have q222 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q221
     have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q219 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q224 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q91) 1 RankCircuits.Cash.Proof.eps
     let q225 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q224
     have q226 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q223 (@RankCircuits.Cash.Proof.azr ℝ q4 q225)
     have q227 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q222 q218 q92 q220 q226
     have q228 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q227)
     have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨120, 0, 0⟩) (⟨120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q224) (@Eq.refl Bool true)
     have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨120, 0, 0⟩) (⟨0, 240, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
     let q231 := RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ q224
     have q232 := @RankCircuits.Cash.Proof.aj ℝ q4 q231 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ q219)
     have q233 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q229 q230 q232
     have q234 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q61
     have q235 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q57
     let q236 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q61) 1 RankCircuits.Cash.Proof.eps
     have q237 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q236 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q236 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q239 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q57) 1 RankCircuits.Cash.Proof.eps
     let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q239
     have q241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q238 (@RankCircuits.Cash.Proof.azr ℝ q4 q240)
     have q242 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q234 q235 q59 q237 q241
     have q243 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q242)
     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q239) (@Eq.refl Bool true)
     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q236) (@Eq.refl Bool true)
     let q246 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q239
     let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q236
     have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@RankCircuits.Cash.Proof.aj ℝ q4 q246 q247)
     have q249 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q228 q233) (RankCircuits.Cash.Proof.heqMul _ _ _ q243 q248) (@RankCircuits.Cash.Proof.left0 ℝ _ q231 _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ q246 q247 q231 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q231 q246) (@RankCircuits.Cash.Proof.aj ℝ _ _ q247)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q250 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q76
     have q251 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q73
     let q252 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
     have q253 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q252 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q252 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q255 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q73) 1 RankCircuits.Cash.Proof.eps
     let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
     have q257 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q254 (@RankCircuits.Cash.Proof.azr ℝ q4 q256)
     have q258 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q250 q251 q74 q253 q257
     have q259 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q258)
     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15, 0, 0⟩) (⟨15, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q255) (@Eq.refl Bool true)
     have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨15, 0, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q252) (@Eq.refl Bool true)
     let q262 := RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ q255
     have q263 := @RankCircuits.Cash.Proof.aj ℝ q4 q262 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q252)
     have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q261 q263
     let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
     let q267 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
     let q268 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q219
     let q269 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q266 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q267)) q268
     have q270 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q79
     let q271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q267
     let q272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q219
     have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q267 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q275 := @RankCircuits.Cash.Proof.left1 ℝ _ q266 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q267) q271 RankCircuits.Cash.Proof.z q266 q274 (@RankCircuits.Cash.Proof.azr ℝ q4 q266)
     have q276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q275 q273 (@RankCircuits.Cash.Proof.azr ℝ q4 q266)
     have q277 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q270 q222 q250 q77 (@RankCircuits.Cash.Proof.aj ℝ q4 q271 q272) q276
     have q278 := @RankCircuits.Cash.L.weaken ℝ _ q76 1 3 rfl (RankCircuits.Cash.L.refute _ _ q120)
     have q280 := fun (q265 : RankCircuits.Cash.L.D q269 3) => RankCircuits.Cash.L.orClash _ _ _ _ q277 q278 q265
     have q281 := @RankCircuits.Cash.L.unpackD ℝ q4 q269 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q280)
     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
     have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q252) rfl
     have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q267) (@Eq.refl Bool true)
     let q285 := RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q252
     let q286 := RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q267
     have q287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@RankCircuits.Cash.Proof.aj ℝ q4 q285 q286)
     let q288 := RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q219
     have q289 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q285 q286) q288
     have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q287 q282 q289
     have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q252 (⟨0, 30, 0⟩) (⟨30, 0, 0⟩) rfl
     have q292 := @RankCircuits.Cash.Proof.left1 ℝ _ q262 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q252) q285 RankCircuits.Cash.Proof.z q262 q291 (@RankCircuits.Cash.Proof.azr ℝ q4 q262)
     have q293 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q292 (@RankCircuits.Cash.Proof.aj ℝ q4 q262 q286)
     have q294 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q262 q286) q288
     have q295 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q293 q294
     have q296 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q259 q264) (RankCircuits.Cash.Proof.heqMul _ _ _ q281 q290) q295
     have q297 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q219 (⟨0, 240, 0⟩) (⟨0, 30, 0⟩) (⟨0, 270, 0⟩) rfl
     let q298 := RankCircuits.Cash.Proof.node q231 q246
     let q299 := RankCircuits.Cash.Proof.node q298 q262
     let q300 := RankCircuits.Cash.Proof.node q247 q286
     have q301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q298 q262) (@RankCircuits.Cash.Proof.aj ℝ q4 q247 q286) (@RankCircuits.Cash.Proof.aj ℝ q4 q299 q300)
     have q302 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q299 q300) (RankCircuits.Cash.Proof.leaf ⟨0, 270, 0⟩ q219)
     have q303 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q301 q297 q302
     have q304 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q249 q296 q303
     have q305 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q217 q304 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q299 q300 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q299) (@RankCircuits.Cash.Proof.aj ℝ _ _ q300) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q307 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
     let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
     let q309 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
     let q310 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
     let q311 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q310
     let q312 := RankCircuits.Cash.Proof.node q308 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q309) q311)
     have q313 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q32
     have q314 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q29
     have q315 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q5)
     have q316 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q315
     let q317 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q309
     let q318 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q310
     have q319 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q309 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q321 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q319 q320 q152
     have q322 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q321 (@RankCircuits.Cash.Proof.azr ℝ q4 q308)
     have q323 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q313 q316 q314 q30 (@RankCircuits.Cash.Proof.aj ℝ q4 q317 q318) q322
     have q324 := @RankCircuits.Cash.L.weaken ℝ _ q29 1 3 rfl (RankCircuits.Cash.L.refute _ _ q43)
     have q326 := fun (q306 : RankCircuits.Cash.L.D q312 3) => RankCircuits.Cash.L.orClash _ _ _ _ q323 q324 q306
     have q327 := @RankCircuits.Cash.L.unpackD ℝ q4 q312 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q326)
     have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q307) (@Eq.refl Bool true)
     have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q309) rfl
     have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
     have q331 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q329 q330 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q332 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q307
     let q333 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q309
     let q334 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q310
     have q335 := @RankCircuits.Cash.Proof.aj ℝ q4 q332 (RankCircuits.Cash.Proof.node q333 q334)
     have q336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q331 q335
     have q337 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
     have q338 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q239 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q239 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q340 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q239
     have q341 := @RankCircuits.Cash.Proof.left0 ℝ _ q340 q161 q246 RankCircuits.Cash.Proof.z q161 q339 (@RankCircuits.Cash.Proof.azl ℝ q4 q161)
     have q342 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q235 q155 q55 q338 q341
     have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q339 q343 q152
     have q345 := RankCircuits.Cash.L.negD _ _ 4 q344 (RankCircuits.Cash.L.packD _ _ q342)
     have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q239) rfl
     have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q160) rfl
     let q348 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q160
     have q349 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q346 q347 (@RankCircuits.Cash.Proof.aj ℝ q4 q240 q348)
     have q350 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q337 q349 q345
     have q351 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q240 q348) RankCircuits.Cash.Proof.Kind.eq q350
     have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q239) rfl
     have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q160) rfl
     have q354 := @RankCircuits.Cash.Proof.mulL ℝ _ q240 q348 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q340 q161 (RankCircuits.Cash.Proof.node q340 q161) q352 q353 (@RankCircuits.Cash.Proof.aj ℝ q4 q340 q161)
     have q355 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q67
     have q356 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q64
     let q357 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
     have q358 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q357 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q357 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q360 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q64) 1 RankCircuits.Cash.Proof.eps
     let q361 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q360
     have q362 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.azr ℝ q4 q361)
     have q363 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q355 q356 q65 q358 q362
     have q364 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q363)
     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q360) (@Eq.refl Bool true)
     have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q357) (@Eq.refl Bool true)
     let q367 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q360
     let q368 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q357
     have q369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q366 (@RankCircuits.Cash.Proof.aj ℝ q4 q367 q368)
     have q370 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q351 q354) (RankCircuits.Cash.Proof.heqMul _ _ _ q364 q369) (@RankCircuits.Cash.Proof.right0 ℝ _ q367 q368 _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q340 q161 q367 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q161 q367) (@RankCircuits.Cash.Proof.aj ℝ _ q340 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q368))
     have q371 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
     have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q373 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q374 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q372 q373
     have q375 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q202 q374)
     have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q372 q376 q152
     have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q23 rfl
     have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q208 rfl
     have q380 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q378 q379 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q381 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q371 q380 (RankCircuits.Cash.L.negD _ _ 1 q377 q375)
     have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
       (⟨50000000, 0, 34657358⟩) rfl
     have q384 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q383 q152
     have q385 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q384 q381)
     have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨897430237490871546908127, 0, 2083324999999⟩) (⟨0, 897430237490871546908127, 2083324999999⟩) q23 rfl
     have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨897430237490871546908127, 0, 2083324999999⟩) (⟨51788726168711906, 0, 83332⟩) q208 rfl
     have q388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q386 q387 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q389 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q385 q213 q388
     let q391 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     let q392 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q256 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q395 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q10 q203 (@RankCircuits.Cash.Proof.azl ℝ q4 q10)
     have q396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q394 q395 (@RankCircuits.Cash.Proof.azl ℝ q4 q10)
     have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q396 q393 (@RankCircuits.Cash.Proof.azr ℝ q4 q10)
     have q398 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q399 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
     have q400 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl
     have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) q23 rfl
     have q402 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q202 q398 q399 q400 q401 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q403 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q256
     have q404 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q256 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q405 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q403 q404
     have q406 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q402 q251 q16 q171 q405 q397
     have q407 := @RankCircuits.Cash.L.weaken ℝ _ q73 1 3 rfl (RankCircuits.Cash.L.refute _ _ q122)
     have q408 := RankCircuits.Cash.L.posScaleD _ _ _ _ q169 q188 q407
     have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q412 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q376 q411 q152
     have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q410 q412 q152
     have q414 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q413 q409 q152
     have q416 := fun (q390 : RankCircuits.Cash.L.D q392 3) => RankCircuits.Cash.L.orClash _ _ _ _ q406 q408 (RankCircuits.Cash.L.negD _ _ _ q414 q390)
     have q417 := @RankCircuits.Cash.L.unpackD ℝ q4 q392 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q416)
     have q418 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 897430237490871546908127, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q256
     have q419 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨51788726168711906, 0, 83332⟩)
       (⟨1, 0, 0⟩) (⟨51788726168795239, 0, 83332⟩) rfl
     have q420 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨51788726168795239, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391
     have q421 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q419 q420
     let q422 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 897430237490871546908127, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q256
     let q423 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨51788726168795239, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391
     have q424 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q418 q421 (@RankCircuits.Cash.Proof.aj ℝ q4 q422 q423)
     have q425 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q422 q423) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q426 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q424 q425
     have q427 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q389 q417 q426
     let q428 := RankCircuits.Cash.Proof.node q340 q256
     have q429 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 897430237490871546908127, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q428
     have q430 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q340 q256) q429
     let q431 := RankCircuits.Cash.Proof.node q161 q367
     let q432 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 897430237490871546908127, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q428
     let q433 := RankCircuits.Cash.Proof.node q431 q423
     have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.aj ℝ q4 q431 q423) (@RankCircuits.Cash.Proof.aj ℝ q4 q432 q433)
     have q435 := @RankCircuits.Cash.Proof.aj ℝ q4 q368 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q436 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q432 q433) (RankCircuits.Cash.Proof.node q368 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
     have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q434 q435 q436
     have q438 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q370 q427 q437
     have q439 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q327 q336) q438 (@RankCircuits.Cash.Proof.both ℝ _ q332 _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ q432 q433 q332 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q332 q433) (@RankCircuits.Cash.Proof.aj ℝ _ q432 _)) (@RankCircuits.Cash.Proof.both ℝ _ q333 q334 q368 _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q333 q368) (@RankCircuits.Cash.Proof.ajs ℝ _ q334 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q441 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q361 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236)) q272
     have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q443 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q236
     have q444 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q442 (@RankCircuits.Cash.Proof.azl ℝ q4 q443)
     have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q444 q273 (@RankCircuits.Cash.Proof.azr ℝ q4 q443)
     have q446 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q356 q222 q234 q62 (@RankCircuits.Cash.Proof.aj ℝ q4 q361 q272) q445
     have q447 := @RankCircuits.Cash.L.weaken ℝ _ q61 1 3 rfl (RankCircuits.Cash.L.refute _ _ q130)
     have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q450 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q236 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q451 := @RankCircuits.Cash.Proof.both ℝ _ q361 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q360) q443 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q449 q450 q152
     have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q451 q448 q152
     have q454 := fun (q440 : RankCircuits.Cash.L.D q441 3) => RankCircuits.Cash.L.orClash _ _ _ _ q446 q447 (RankCircuits.Cash.L.negD _ _ _ q452 q440)
     have q455 := @RankCircuits.Cash.L.unpackD ℝ q4 q441 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q454)
     have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
     have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q360) rfl
     have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q236) rfl
     let q459 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q360
     let q460 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q236
     have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q457 q458 (@RankCircuits.Cash.Proof.aj ℝ q4 q459 q460)
     have q462 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q459 q460) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q219)
     have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q461 q456 q462
     let q465 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q88) 1 RankCircuits.Cash.Proof.eps
     let q466 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q225 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q465)) q272
     have q467 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q88
     have q468 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q469 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q465
     have q470 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q468 (@RankCircuits.Cash.Proof.azl ℝ q4 q469)
     have q471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q470 q273 (@RankCircuits.Cash.Proof.azr ℝ q4 q469)
     have q472 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q218 q222 q467 q89 (@RankCircuits.Cash.Proof.aj ℝ q4 q225 q272) q471
     have q473 := @RankCircuits.Cash.L.weaken ℝ _ q88 1 3 rfl (RankCircuits.Cash.L.refute _ _ q112)
     have q474 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q224 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q475 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q465 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q476 := @RankCircuits.Cash.Proof.both ℝ _ q225 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q465) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q224) q469 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q474 q475 q152
     have q477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q476 q448 q152
     have q479 := fun (q464 : RankCircuits.Cash.L.D q466 3) => RankCircuits.Cash.L.orClash _ _ _ _ q472 q473 (RankCircuits.Cash.L.negD _ _ _ q477 q464)
     have q480 := @RankCircuits.Cash.L.unpackD ℝ q4 q466 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q479)
     have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 120, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
     have q482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 120, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q224) rfl
     have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 120, 0⟩) (⟨120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q465) rfl
     let q484 := RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q224
     let q485 := RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ q465
     have q486 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q482 q483 (@RankCircuits.Cash.Proof.aj ℝ q4 q484 q485)
     have q487 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q484 q485) (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q219)
     have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q481 q487
     have q489 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q219 (⟨0, 4, 0⟩) (⟨0, 120, 0⟩) (⟨0, 124, 0⟩) rfl
     let q490 := RankCircuits.Cash.Proof.node q460 q485
     have q491 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q460 q485) (@RankCircuits.Cash.Proof.aj ℝ q4 q459 q490)
     let q492 := RankCircuits.Cash.Proof.node q459 q490
     have q493 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q491 (@RankCircuits.Cash.Proof.aj ℝ q4 q484 q492)
     let q494 := RankCircuits.Cash.Proof.leaf ⟨0, 124, 0⟩ q219
     have q495 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q484 q492) q494
     have q496 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q493 q489 q495
     have q497 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q455 q463) (RankCircuits.Cash.Proof.heqMul _ _ _ q480 q488) q496
     have q498 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q82
     let q499 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
     have q500 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q499 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q501 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q499 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q502 := @RankCircuits.Cash.Proof.left1 ℝ _ q271 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q499) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q499) RankCircuits.Cash.Proof.z q271 q501 (@RankCircuits.Cash.Proof.azr ℝ q4 q271)
     have q503 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q498 q270 q80 q500 q502
     have q504 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q503)
     have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q267) rfl
     have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨30, 0, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q499) (@Eq.refl Bool true)
     let q507 := RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q267
     let q508 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q499
     have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q505 q506 (@RankCircuits.Cash.Proof.aj ℝ q4 q507 q508)
     have q512 := fun (q510 : RankCircuits.Cash.L.D q164 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q155 q50 q157 q162 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q134) (@RankCircuits.Cash.L.topD ℝ q4 q49) q154 q510 rfl
     have q513 := RankCircuits.Cash.L.negD _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q161 q163 _ _ _ _ _ q343 q159 q152) (RankCircuits.Cash.L.refute _ _ q512)
     let q514 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q160
     let q515 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q158
     have q516 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q514 q515) RankCircuits.Cash.Proof.Kind.ge q513
     have q517 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q504 q509) q516 (@RankCircuits.Cash.Proof.both ℝ _ q507 q508 q514 q515 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q507 q514)
       (@RankCircuits.Cash.Proof.aj ℝ _ q508 q515) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q518 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q26
     have q519 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q22
     let q520 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
     have q521 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q520 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q522 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q520 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q523 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
     let q524 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q523
     have q525 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q522 (@RankCircuits.Cash.Proof.azr ℝ q4 q524)
     have q526 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q518 q519 q24 q521 q525
     have q527 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q526)
     have q528 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q517 q527 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q524 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q514 q507 q524 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q507 q524) (@RankCircuits.Cash.Proof.aj ℝ _ q514 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q529 := RankCircuits.Cash.Proof.node q507 q524
     let q530 := RankCircuits.Cash.Proof.node q514 q459
     let q531 := RankCircuits.Cash.Proof.node q490 q529
     have q532 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q459 q514) (@RankCircuits.Cash.Proof.aj ℝ q4 q490 q529) (@RankCircuits.Cash.Proof.aj ℝ q4 q530 q531)
     let q533 := RankCircuits.Cash.Proof.node q530 q531
     have q534 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q532 (@RankCircuits.Cash.Proof.aj ℝ q4 q484 q533)
     let q535 := RankCircuits.Cash.Proof.node q494 q515
     have q536 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q494 q515) (@RankCircuits.Cash.Proof.aj ℝ q4 q508 q535)
     let q537 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q520
     let q538 := RankCircuits.Cash.Proof.node q508 q535
     have q539 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q536 (@RankCircuits.Cash.Proof.aj ℝ q4 q537 q538)
     have q540 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q484 q533) (RankCircuits.Cash.Proof.node q537 q538)
     have q541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q534 q539 q540
     have q542 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q497 q528 q541
     have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q544 := @RankCircuits.Cash.Proof.both ℝ _ q161 q367 q514 q459 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q343 q543 q152
     have q545 := @RankCircuits.Cash.Proof.left0 ℝ _ q431 q423 q530 RankCircuits.Cash.Proof.z q423 q544 (@RankCircuits.Cash.Proof.azl ℝ q4 q423)
     let q546 := RankCircuits.Cash.Proof.node q332 q423
     have q547 := @RankCircuits.Cash.Proof.left1 ℝ _ q332 q433 q530 q423 q546 q545 (@RankCircuits.Cash.Proof.aj ℝ q4 q332 q423)
     have q548 := @RankCircuits.Cash.Proof.right0 ℝ _ q530 q531 (RankCircuits.Cash.Proof.node q332 q433) q546 (RankCircuits.Cash.Proof.node q546 q531) q547 (@RankCircuits.Cash.Proof.aj ℝ q4 q546 q531)
     let q549 := RankCircuits.Cash.Proof.node q484 q340
     have q550 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q340 q484) (@RankCircuits.Cash.Proof.aj ℝ q4 q549 q256)
     let q551 := RankCircuits.Cash.Proof.node q549 q256
     have q552 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 897430237490871546908127, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q551
     have q553 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q550 q552
     have q554 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 897430237490871546908127, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q551) (RankCircuits.Cash.Proof.node q546 q531)
     have q555 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q553 q548 q554
     let q556 := RankCircuits.Cash.Proof.node q368 q333
     have q557 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q508
     let q558 := RankCircuits.Cash.Proof.node q494 q334
     have q559 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q334 q494) (@RankCircuits.Cash.Proof.aj ℝ q4 q558 q515)
     let q560 := RankCircuits.Cash.Proof.node q508 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q561 := RankCircuits.Cash.Proof.node q558 q515
     have q562 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q557 q559 (@RankCircuits.Cash.Proof.aj ℝ q4 q560 q561)
     let q563 := RankCircuits.Cash.Proof.node q537 q556
     have q564 := @RankCircuits.Cash.Proof.aj ℝ q4 q563 (RankCircuits.Cash.Proof.node q560 q561)
     have q565 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q556 q537) q562 q564
     have q566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q555 q565 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q567 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q439 q542 q566
     have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨897430237490871546908127, 0, 2083324999999⟩) (⟨0, 897430237490871546908127, 2083324999999⟩) rfl
     have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q224 (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) rfl
     have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q239 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q571 := @RankCircuits.Cash.Proof.both ℝ _ q231 q246 q484 q340 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q569 q570 q152
     have q572 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q255 (⟨15, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) rfl
     have q573 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q255)
     have q574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q571 q572 q573
     have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q568 q574 q573
     have q576 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 51788725421558532, 83332⟩)
       (⟨51788726168795239, 0, 83332⟩) (⟨747236707, 0, 83332⟩) rfl
     have q577 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨747236707, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391
     have q578 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q576 q577
     let q579 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨747236707, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391
     have q580 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q578 (@RankCircuits.Cash.Proof.aj ℝ q4 q332 q579)
     have q581 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q236 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q582 := @RankCircuits.Cash.Proof.right0 ℝ _ q460 q485 q247 RankCircuits.Cash.Proof.z q485 q581 (@RankCircuits.Cash.Proof.azl ℝ q4 q485)
     have q583 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q267 (⟨0, 30, 0⟩) (⟨30, 0, 0⟩) rfl
     have q584 := @RankCircuits.Cash.Proof.right0 ℝ _ q507 q524 q286 RankCircuits.Cash.Proof.z q524 q583 (@RankCircuits.Cash.Proof.azl ℝ q4 q524)
     have q585 := @RankCircuits.Cash.Proof.both ℝ _ q247 q286 q490 q529 q485 q524 (RankCircuits.Cash.Proof.node q485 q524) q582 q584 (@RankCircuits.Cash.Proof.aj ℝ q4 q485 q524)
     have q586 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q332 q579) (RankCircuits.Cash.Proof.node q485 q524)
     have q587 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q580 q585 q586
     have q588 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q575 q587 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q589 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q219 (⟨0, 270, 0⟩) (⟨0, 124, 0⟩) (⟨0, 394, 0⟩) rfl
     let q590 := RankCircuits.Cash.Proof.leaf ⟨0, 394, 0⟩ q219
     have q591 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q589 (@RankCircuits.Cash.Proof.aj ℝ q4 q590 q334)
     let q592 := RankCircuits.Cash.Proof.node q590 q334
     have q593 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q591 (@RankCircuits.Cash.Proof.aj ℝ q4 q592 q515)
     let q594 := RankCircuits.Cash.Proof.node q592 q515
     have q595 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q593 (@RankCircuits.Cash.Proof.aj ℝ q4 q560 q594)
     have q596 := @RankCircuits.Cash.Proof.aj ℝ q4 q563 (RankCircuits.Cash.Proof.node q560 q594)
     have q597 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q595 q596
     have q598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q588 q597 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q599 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q305 q567 q598
     have q600 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q307 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q601 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q307 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q602 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q520)
     have q603 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q601 q602
     have q604 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q314 q518 q27 q600 q603
     have q605 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q520 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q606 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q307) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q520) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q307) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q520) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q601 q605 q152
     have q607 := RankCircuits.Cash.L.negD _ _ 4 q606 (RankCircuits.Cash.L.packD _ _ q604)
     have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q307) rfl
     have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q520) (@Eq.refl Bool true)
     let q610 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q520
     have q611 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q608 q609 (@RankCircuits.Cash.Proof.aj ℝ q4 q308 q610)
     have q612 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q337 q611 q607
     have q613 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q308 q610) RankCircuits.Cash.Proof.Kind.eq q612
     have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q307) rfl
     have q615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q520) rfl
     let q616 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q307
     let q617 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q520
     have q618 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q614 q615 (@RankCircuits.Cash.Proof.aj ℝ q4 q616 q617)
     let q620 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
     let q621 := RankCircuits.Cash.Proof.node q256 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q620) q272)
     have q622 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q70
     have q623 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q251 q222 q622 q71 (@RankCircuits.Cash.Proof.aj ℝ q4 q256 q272) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q256 q272 _ _ _ q394
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ q268 q272 _ _ q273 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     have q624 := @RankCircuits.Cash.L.weaken ℝ _ q70 1 3 rfl (RankCircuits.Cash.L.refute _ _ q124)
     have q625 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q620 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q626 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q625 q448 q152
     have q627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q410 q626 q152
     have q629 := fun (q619 : RankCircuits.Cash.L.D q621 3) => RankCircuits.Cash.L.orClash _ _ _ _ q623 q624 (RankCircuits.Cash.L.negD _ _ _ q627 q619)
     have q630 := @RankCircuits.Cash.L.unpackD ℝ q4 q621 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q629)
     have q631 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q255) rfl
     have q632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q620) rfl
     have q633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
     have q634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q632 q633 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q635 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q255
     let q636 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q219
     have q637 := @RankCircuits.Cash.Proof.aj ℝ q4 q635 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q620) q636)
     have q638 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q631 q634 q637
     have q639 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q613 q618) (RankCircuits.Cash.Proof.heqMul _ _ _ q630 q638) (@RankCircuits.Cash.Proof.both ℝ _ q616 q617 q635 _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q616 q635) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q636 q617 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q617 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q636)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q640 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q620 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q641 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q620 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q642 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q357)
     have q643 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q641 q642
     have q644 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q622 q355 q68 q640 q643
     have q645 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q357 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q646 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q620) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q357) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q620) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q357) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q641 q645 q152
     have q647 := RankCircuits.Cash.L.negD _ _ 4 q646 (RankCircuits.Cash.L.packD _ _ q644)
     have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q620) rfl
     have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q357) rfl
     let q650 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q620
     let q651 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q357
     have q652 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q648 q649 (@RankCircuits.Cash.Proof.aj ℝ q4 q650 q651)
     have q653 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q337 q652 q647
     have q654 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q650 q651) RankCircuits.Cash.Proof.Kind.eq q653
     have q655 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q620) rfl
     have q656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q357) rfl
     let q657 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q620
     let q658 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q357
     have q659 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q655 q656 (@RankCircuits.Cash.Proof.aj ℝ q4 q657 q658)
     have q660 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q35
     have q661 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q310 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q662 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q663 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q35) 1 RankCircuits.Cash.Proof.eps
     let q664 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q663
     have q665 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q662 (@RankCircuits.Cash.Proof.azr ℝ q4 q664)
     have q666 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q316 q660 q36 q661 q665
     have q667 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q666)
     have q668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q663) (@Eq.refl Bool true)
     have q669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
     let q670 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q310
     have q671 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q663) q670
     have q672 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q668 q669 q671
     have q673 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q654 q659) (RankCircuits.Cash.Proof.heqMul _ _ _ q667 q672) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q670 _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q657 q658 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q658 _) (@RankCircuits.Cash.Proof.aj ℝ _ q657 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q670))
     have q674 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q663 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q675 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q663 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q676 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q663) q317 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q663) RankCircuits.Cash.Proof.z q317 q675 (@RankCircuits.Cash.Proof.azl ℝ q4 q317)
     have q677 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q660 q313 q33 q674 q676
     have q678 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q309 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q679 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q675 q678 q152
     have q680 := RankCircuits.Cash.L.negD _ _ 4 q679 (RankCircuits.Cash.L.packD _ _ q677)
     have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q663) rfl
     have q682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q309) rfl
     let q683 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q309
     have q684 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q681 q682 (@RankCircuits.Cash.Proof.aj ℝ q4 q664 q683)
     have q685 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q337 q684 q680
     have q686 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q664 q683) RankCircuits.Cash.Proof.Kind.eq q685
     have q687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q663) rfl
     have q688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q309) rfl
     let q689 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q309
     have q690 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q663) q689
     have q691 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q687 q688 q690
     have q692 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q663 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q693 := @RankCircuits.Cash.Proof.left1 ℝ _ q658 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q663) (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q663) RankCircuits.Cash.Proof.z q658 q692 (@RankCircuits.Cash.Proof.azr ℝ q4 q658)
     have q694 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q693 (@RankCircuits.Cash.Proof.aj ℝ q4 q658 q689)
     let q695 := RankCircuits.Cash.Proof.node q658 q689
     have q696 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q694 (@RankCircuits.Cash.Proof.aj ℝ q4 q657 q695)
     have q697 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q657 q695) q670
     have q698 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q696 q697
     have q699 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q673 (RankCircuits.Cash.Proof.heqMul _ _ _ q686 q691) q698
     have q700 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q620 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
     have q701 := @RankCircuits.Cash.Proof.left1 ℝ _ q617 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q620) q657 RankCircuits.Cash.Proof.z q617 q700 (@RankCircuits.Cash.Proof.azr ℝ q4 q617)
     have q702 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q701 (@RankCircuits.Cash.Proof.aj ℝ q4 q617 q695)
     let q703 := RankCircuits.Cash.Proof.node q617 q695
     let q704 := RankCircuits.Cash.Proof.node q636 q670
     have q705 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q702 (@RankCircuits.Cash.Proof.aj ℝ q4 q636 q670) (@RankCircuits.Cash.Proof.aj ℝ q4 q703 q704)
     have q706 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q635 q616) (RankCircuits.Cash.Proof.node q703 q704)
     have q707 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q705 q706
     have q708 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q639 q699 q707
     have q709 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q85
     have q710 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q465 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q711 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q465 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q712 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q85) 1 RankCircuits.Cash.Proof.eps
     let q713 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q712
     have q714 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q711 (@RankCircuits.Cash.Proof.azl ℝ q4 q713)
     have q715 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q467 q709 q86 q710 q714
     have q716 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q712 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q717 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q711 q716 q152
     have q718 := RankCircuits.Cash.L.negD _ _ 4 q717 (RankCircuits.Cash.L.packD _ _ q715)
     have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q465) rfl
     have q720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q712) rfl
     have q721 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q719 q720 (@RankCircuits.Cash.Proof.aj ℝ _ q469 _)
     have q722 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q337 q721 q718
     have q723 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q469 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q712)) RankCircuits.Cash.Proof.Kind.eq q722
     have q724 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 120, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q465) rfl
     have q725 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 120, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q712) rfl
     have q726 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q724 q725 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q728 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q713 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q499)) q272
     have q729 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q712 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q730 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q499
     have q731 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q729 (@RankCircuits.Cash.Proof.azl ℝ q4 q730)
     have q732 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q731 q273 (@RankCircuits.Cash.Proof.azr ℝ q4 q730)
     have q733 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q709 q222 q498 q83 (@RankCircuits.Cash.Proof.aj ℝ q4 q713 q272) q732
     have q734 := @RankCircuits.Cash.L.weaken ℝ _ q82 1 3 rfl (RankCircuits.Cash.L.refute _ _ q116)
     have q735 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q499 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q736 := @RankCircuits.Cash.Proof.both ℝ _ q713 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q499) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q712) q730 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q716 q735 q152
     have q737 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q736 q448 q152
     have q739 := fun (q727 : RankCircuits.Cash.L.D q728 3) => RankCircuits.Cash.L.orClash _ _ _ _ q733 q734 (RankCircuits.Cash.L.negD _ _ _ q737 q727)
     have q740 := @RankCircuits.Cash.L.unpackD ℝ q4 q728 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q739)
     have q741 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 60, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
     have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 60, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q712) rfl
     have q743 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q499) rfl
     let q744 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q712
     let q745 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q499
     have q746 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q742 q743 (@RankCircuits.Cash.Proof.aj ℝ q4 q744 q745)
     let q747 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q219
     have q748 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q744 q745) q747
     have q749 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q746 q741 q748
     have q750 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q712 (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) rfl
     have q751 := @RankCircuits.Cash.Proof.right0 ℝ _ q744 q745 (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q712) RankCircuits.Cash.Proof.z q745 q750 (@RankCircuits.Cash.Proof.azl ℝ q4 q745)
     have q752 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q751 (@RankCircuits.Cash.Proof.aj ℝ q4 q745 q747)
     let q753 := RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q465
     have q754 := @RankCircuits.Cash.Proof.aj ℝ q4 q753 (RankCircuits.Cash.Proof.node q745 q747)
     have q755 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q752 q754
     have q756 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q723 q726) (RankCircuits.Cash.Proof.heqMul _ _ _ q740 q749) q755
     have q757 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 193492⟩) rfl
     have q758 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q759 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q758 rfl
     have q760 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q761 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q760 rfl
     have q762 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩)
       (⟨193493, 0, 0⟩) rfl
     have q763 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q764 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q762 q763
     have q765 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q202 q398 q399 q400 q759 q761 q764 (@Eq.refl Bool true)
     have q766 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨83333, 0, 0⟩)
       (⟨0, 83333, 0⟩) rfl
     have q767 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q762 q766 q152
     have q768 := RankCircuits.Cash.L.negD _ _ 1 q767 (RankCircuits.Cash.L.packD _ _ q765)
     have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q208 rfl
     have q770 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q771 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q770 rfl
     have q772 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q769 q771 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q773 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q757 q772 q768
     have q774 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 83333, 193492⟩)
       (⟨83333, 0, 193492⟩) rfl
     have q775 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q376 q774 q152
     have q776 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 193492⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q775 q773)
     have q777 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨522237607, 0, 83332⟩) rfl
     have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨522237607, 0, 83332⟩) (⟨0, 522237607, 83332⟩) q208 rfl
     have q779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨522237607, 0, 83332⟩) (⟨2699, 0, 0⟩) q770 rfl
     have q780 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q778 q779 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q781 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q776 q777 q780
     have q782 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q756 q781 (@RankCircuits.Cash.Proof.both ℝ _ q753 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q753 _)
       (@RankCircuits.Cash.Proof.left0 ℝ _ q745 q747 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q745 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q747)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q783 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q273 q320 q152
     have q784 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q5))
     have q785 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q786 := @RankCircuits.Cash.Proof.normSub ℝ _ (-Real.log q5) (Real.log q6) q311 q268 (RankCircuits.Cash.Proof.node q268 q311) (RankCircuits.Cash.Proof.normNeg _ _ _ q315 q785) (RankCircuits.Cash.Proof.normNeg _ _ _ q221 q448)
       (@RankCircuits.Cash.Proof.ajs ℝ q4 q311 q268)
     have q787 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q786 q784
     have q788 := RankCircuits.Cash.L.negD _ _ 4 q783 (RankCircuits.Cash.L.packD _ _ q787)
     have q789 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q272 q318) RankCircuits.Cash.Proof.Kind.eq q788
     have q790 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨470, 0, 0⟩) (⟨470, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q219) rfl
     have q791 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨470, 0, 0⟩) (⟨470, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
     have q792 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q790 q791 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q794 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
     have q795 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
     have q796 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q23 rfl
     have q797 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q798 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
     have q799 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q23 rfl
     have q800 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q801 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q23 rfl
     have q802 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨2, 0, 0⟩) rfl
     have q803 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q202 q202 q399 q399 q801 q802
     have q804 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q803 q202 q798 q399 q799 q800
     have q805 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q804 q804 q795 q795 q796 q797
     have q806 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
     have q807 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q23 rfl
     have q808 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q809 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl
     have q810 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q23 rfl
     have q811 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q812 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q23 rfl
     have q813 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨2, 0, 0⟩) rfl
     have q814 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q398 q398 q400 q400 q812 q813
     have q815 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q814 q398 q809 q400 q810 q811
     have q816 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q815 q815 q806 q806 q807 q808
     have q817 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
     have q818 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
     have q819 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q23 rfl
     have q820 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q805 q816 q817 q818 q819 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q821 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
     have q822 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
     have q823 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     have q824 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q825 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q826 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q824 q825 q152
     have q827 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q794 q820 q821 q822 q823 q826
     have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q23 rfl
     have q829 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q830 := RankCircuits.Cash.L.posScaleD _ _ _ _ q821 q828 q829
     have q831 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
     have q832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q23 rfl
     have q833 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q832
     have q834 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q833 q828
     have q835 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q834
     have q836 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q835 q102 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q837 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q836 (And.right (ssmall e))
     have q838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
     have q839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q823 q838 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q840 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q822 q839 (RankCircuits.Cash.L.packD _ _ q837)
     have q841 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q842 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q841 q152
     have q843 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q23 rfl
     have q844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
     have q845 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q843 q844 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q846 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q821 q845 (RankCircuits.Cash.L.negD _ _ _ q842 q840)
     have q847 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
     have q848 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q208 rfl
     have q849 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q770 rfl
     have q850 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
     have q851 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q849 q850 (@RankCircuits.Cash.Proof.aj ℝ _ _ q318)
     have q852 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q318)
     have q853 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q848 q851 q852
     have q855 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q856 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
     have q857 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q855 q856
     have q858 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q860 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q318 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q318 q859 (@RankCircuits.Cash.Proof.azl ℝ q4 q318)
     have q861 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q858 q860 (@RankCircuits.Cash.Proof.azl ℝ q4 q318)
     have q863 := fun (q793 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q310))) 1) => have q854 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q847 q853 q793 :);
       (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q316 q827 q857 q861 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q37) q830 q846 q854 (@Eq.refl Bool true) :)
     have q864 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
     have q865 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q864 q152
     have q866 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q376 q865 q152
     have q867 := RankCircuits.Cash.L.negD _ _ _ q866 (RankCircuits.Cash.L.refute _ _ q863)
     have q868 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q310))) RankCircuits.Cash.Proof.Kind.ge q867
     have q869 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2700, 0, 0⟩) rfl
     have q870 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2700, 0, 0⟩) (⟨0, 2700, 0⟩) q208 rfl
     have q871 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2700, 0, 0⟩) (⟨0, 2700, 0⟩) q770 rfl
     have q872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨2700, 0, 0⟩) (⟨0, 450, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q310) rfl
     have q873 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q871 q872 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q874 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2700, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2700, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 450, 0⟩ q310))
     have q875 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q870 q873 q874
     have q876 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q868 q869 q875
     have q877 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q310 (⟨470, 0, 0⟩) (⟨0, 450, 0⟩) (⟨20, 0, 0⟩) rfl
     let q878 := RankCircuits.Cash.Proof.leaf ⟨470, 0, 0⟩ q219
     let q879 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q310
     have q880 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q877 (@RankCircuits.Cash.Proof.aj ℝ q4 q878 q879)
     let q881 := RankCircuits.Cash.Proof.node q878 q879
     have q882 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2700, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q881
     have q883 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q880 q882
     have q884 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2700, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2700, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q881)
     have q885 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q883 q884
     have q886 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q789 q792) q876 q885
     let q888 := RankCircuits.Cash.Proof.node q195 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q523)
     let q889 := RankCircuits.Cash.Proof.node q888 q163
     have q890 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q523 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q891 := @RankCircuits.Cash.Proof.left1 ℝ _ q195 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q523) q524 RankCircuits.Cash.Proof.z q195 q890 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
     have q892 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q891 q159 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
     have q893 := @RankCircuits.Cash.L.prodLinked ℝ _ _ q22 q49 q13 q524 q515 q195 (RankCircuits.Cash.Proof.node q524 q515) q889 q519 q50 q17 q20 (@RankCircuits.Cash.Proof.aj ℝ q4 q524 q515) q892
     have q894 := @RankCircuits.Cash.L.weaken ℝ _ q13 1 3 rfl (RankCircuits.Cash.L.refute _ _ q168)
     have q896 := fun (q887 : RankCircuits.Cash.L.D q889 3) => RankCircuits.Cash.L.orClash _ _ _ _ q893 q894 q887
     have q897 := @RankCircuits.Cash.L.unpackD ℝ q4 q889 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q896)
     have q898 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q886 q897 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q888 q163 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q888)
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ q881 q163 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q881 q163) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q899 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2699, 0, 0⟩) (⟨0, 2700, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q900 := @RankCircuits.Cash.Proof.aj ℝ q4 q745 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q901 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q899 q900
     have q902 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q219 (⟨0, 60, 0⟩) (⟨470, 0, 0⟩) (⟨410, 0, 0⟩) rfl
     let q903 := RankCircuits.Cash.Proof.leaf ⟨410, 0, 0⟩ q219
     have q904 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q902 (@RankCircuits.Cash.Proof.aj ℝ q4 q903 q879)
     let q905 := RankCircuits.Cash.Proof.node q903 q879
     have q906 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q904 (@RankCircuits.Cash.Proof.aj ℝ q4 q905 q163)
     let q907 := RankCircuits.Cash.Proof.node q745 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q908 := RankCircuits.Cash.Proof.node q905 q163
     have q909 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q901 q906 (@RankCircuits.Cash.Proof.aj ℝ q4 q907 q908)
     have q910 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 522237607, 83332⟩)
       (⟨0, 2700, 0⟩) (⟨0, 747236707, 83332⟩) rfl
     let q911 := RankCircuits.Cash.Proof.node q753 q888
     have q912 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 747236707, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q911
     have q913 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q910 (@RankCircuits.Cash.Proof.aj ℝ q4 q753 q888) q912
     have q914 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 747236707, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q911) (RankCircuits.Cash.Proof.node q907 q908)
     have q915 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q913 q909 q914
     have q916 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q782 q898 q915
     have q917 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q219 (⟨0, 16, 0⟩) (⟨410, 0, 0⟩) (⟨394, 0, 0⟩) rfl
     have q918 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q310 (⟨0, 16, 0⟩) (⟨20, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q919 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q917 q918 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q920 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨394, 0, 0⟩ q219) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q310)
     have q921 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q919 (@RankCircuits.Cash.Proof.aj ℝ q4 q920 q163)
     let q922 := RankCircuits.Cash.Proof.node q920 q163
     have q923 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q921 (@RankCircuits.Cash.Proof.aj ℝ q4 q907 q922)
     let q924 := RankCircuits.Cash.Proof.node q907 q922
     have q925 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q923 (@RankCircuits.Cash.Proof.aj ℝ q4 q703 q924)
     have q926 := @RankCircuits.Cash.Proof.aj ℝ q4 q616 (RankCircuits.Cash.Proof.leaf ⟨0, 747236707, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q927 := RankCircuits.Cash.Proof.node q616 (RankCircuits.Cash.Proof.leaf ⟨0, 747236707, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q928 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q926 (@RankCircuits.Cash.Proof.aj ℝ q4 q927 q911)
     let q929 := RankCircuits.Cash.Proof.node q927 q911
     have q930 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q928 (@RankCircuits.Cash.Proof.aj ℝ q4 q635 q929)
     have q931 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q635 q929) (RankCircuits.Cash.Proof.node q703 q924)
     have q932 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q930 q925 q931
     have q933 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q708 q916 q932
     have q934 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q255 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
     have q935 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q465 (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) rfl
     have q936 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q523 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q937 := @RankCircuits.Cash.Proof.right1 ℝ _ q195 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q523) q524 RankCircuits.Cash.Proof.z q195 q936 (@RankCircuits.Cash.Proof.azr ℝ q4 q195)
     have q938 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q935 q937 (@RankCircuits.Cash.Proof.azl ℝ q4 q195)
     have q939 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q307 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q940 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨747236707, 0, 83332⟩)
       (⟨0, 747236707, 83332⟩) rfl
     have q941 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨747236707, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391 (RankCircuits.Cash.Proof.leaf ⟨0, 747236707, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q391 q940 (@RankCircuits.Cash.Proof.azl ℝ q4 q391)
     have q942 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q939 q941 (@RankCircuits.Cash.Proof.azl ℝ q4 q391)
     have q943 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q942 q938 (@RankCircuits.Cash.Proof.aj ℝ q4 q391 q195)
     have q944 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.node q391 q195)
     have q945 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q934 q943 q944
     have q946 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q357 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q947 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q309 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q948 := @RankCircuits.Cash.Proof.both ℝ _ q368 q333 q658 q689 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q946 q947 q152
     have q949 := @RankCircuits.Cash.Proof.both ℝ _ q537 q556 q617 q695 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q522 q948 q152
     have q950 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q951 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q219 (⟨0, 394, 0⟩) (⟨394, 0, 0⟩) rfl
     have q952 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q310 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q953 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q951 q952 q152
     have q954 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q953 q950 q152
     have q955 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q499 (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) rfl
     have q956 := @RankCircuits.Cash.Proof.both ℝ _ q508 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q745 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q955 q409 q152
     have q957 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q956 q954 q152
     have q958 := @RankCircuits.Cash.Proof.both ℝ _ q563 (RankCircuits.Cash.Proof.node q560 q594) q703 q924 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q949 q957 q152
     have q959 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q945 q958 (@RankCircuits.Cash.Proof.azr ℝ _ _)
     have q960 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q599 q933 q959
     have q962 := fun (q1 : ¬10 * F e ≤ q e * T.c i) => have q182 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q181 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q187 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q170 q186 (RankCircuits.Cash.L.packD _ _ q182) :); have q191 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q169 q190 q187 :); have q199 := (fun (q3 : RankCircuits.Cash.L.D q15 6) =>
       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q17 q193 q196 _ _ _ _ q197 (RankCircuits.Cash.L.refute _ _ q168) q191 q3 (@Eq.refl Bool true) :);
       have q200 := (@RankCircuits.Cash.L.unpackD ℝ q4 q15 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q199) :); have q961 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q200 q960
       (@RankCircuits.Cash.Proof.both ℝ _ q10 _ q391 q195 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) q194 q152) :); (RankCircuits.Cash.Proof.hfalse q961 :)
     exact Classical.byContradiction q962)
  · (set_option backward.isDefEq.respectTransparency false in
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q4 := e.s
     let q5 := q4⁻¹
     let q6 := RankCircuits.Cash.Proof.pre q5 30 RankCircuits.Cash.Proof.eps
     let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
     let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     have q10 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q7
     have q11 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
     have q15 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 15 15 q15) rfl
     let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 15 RankCircuits.Cash.Proof.eps)
     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 14 1 q15) rfl
     let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 14 RankCircuits.Cash.Proof.eps)
     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 7 7 q15) rfl
     let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 7 RankCircuits.Cash.Proof.eps)
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 1 q15) rfl
     let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 6 RankCircuits.Cash.Proof.eps)
     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 3 3 q15) rfl
     let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 3 RankCircuits.Cash.Proof.eps)
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q15) rfl
     let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q15) rfl
     have q36 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q4)
     let q42 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q43
     have q45 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
     have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q44 q45
     have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
     have q49 := RankCircuits.Cash.L.negD _ _ 1 q43 (RankCircuits.Cash.L.packD _ _ q48)
     have q51 := fun (q41 : q4 ≤ 0) => have q47 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q41 :); have q50 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q47) q49 :);
       (RankCircuits.Cash.L.botD _ q50 :)
     have q52 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps)) 6) => have q40 := (fun (q37 : 0 < q4⁻¹) =>
       have q38 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q4 q4 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)
       (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) q37 :); have q39 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q38) q35 :); (RankCircuits.Cash.L.botD _ q39 :) :); (Or.elim (And.left (And.right q36)) q40 q51 :)
     have q54 := fun (q32 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q52) (RankCircuits.Cash.L.refute _ _ q52) q32 rfl
     have q56 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q54) (RankCircuits.Cash.L.refute _ _ q52) q29 rfl
     have q58 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q56) (RankCircuits.Cash.L.refute _ _ q56) q26 rfl
     have q60 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q58) (RankCircuits.Cash.L.refute _ _ q52) q23 rfl
     have q62 := fun (q20 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q60) (RankCircuits.Cash.L.refute _ _ q60) q20 rfl
     have q64 := fun (q17 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q62) (RankCircuits.Cash.L.refute _ _ q52) q17 rfl
     have q66 := fun (q14 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q64) (RankCircuits.Cash.L.refute _ _ q64) q14 rfl
     have q67 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ q33 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q34)
       (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q31
     have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q28
     have q70 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q25
     have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q70 q22
     have q72 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q19
     have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q16
     have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q73 q74) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q79 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q80 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q78 q79
     have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
     have q88 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
     have q91 := RankCircuits.Cash.L.log2Upper _ _ q88 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q89 q90)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q15 rfl
     have q93 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q93 rfl
     have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q96 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q87 q95 (RankCircuits.Cash.L.packD _ _ q91)
     have q97 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q96
     have q98 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1282514084988697458117, 0, 44642499999⟩) rfl
     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨1282514084988697458117, 0, 44642499999⟩) q15 rfl
     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 740110674033720, 17856⟩) q93 rfl
     have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q100 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q102 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q97 q98 q101
     have q103 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q4))
     have q104 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q4)
     let q105 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
     have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q107 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q5)
     let q108 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
     have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105
     have q111 := @RankCircuits.Cash.Proof.ajs ℝ q3 q110 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
     have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q104 q106) (RankCircuits.Cash.Proof.normNeg _ _ _ q107 q109) q111
     have q113 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q112 q103
     have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q115 q79
     have q117 := RankCircuits.Cash.L.negD _ _ 4 q116 (RankCircuits.Cash.L.packD _ _ q113)
     let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108
     let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105
     have q120 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q118 q119) RankCircuits.Cash.Proof.Kind.eq q117
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q105) rfl
     have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q102 (RankCircuits.Cash.Proof.heqMul _ _ _ q120 q123) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q126 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
     let q127 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
     let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q127
     let q129 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126)) q128
     have q130 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q27
     have q131 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q24
     have q132 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q107
     have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126
     have q135 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azl ℝ q3 q134)
     have q136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q133 (@RankCircuits.Cash.Proof.azr ℝ q3 q134)
     have q137 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q130 q132 q131 q25 (@RankCircuits.Cash.Proof.ajs ℝ q3 q128 q118) q136
     have q138 := @RankCircuits.Cash.L.weaken ℝ _ q24 1 3 rfl (RankCircuits.Cash.L.refute _ _ q60)
     have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 q140 q79
     have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q139 q79
     have q144 := fun (q125 : RankCircuits.Cash.L.D q129 3) => RankCircuits.Cash.L.orClash _ _ _ _ q137 q138 (RankCircuits.Cash.L.negD _ _ _ q142 q125)
     have q145 := @RankCircuits.Cash.L.unpackD ℝ q3 q129 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q144)
     have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q127) rfl
     have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q126) rfl
     have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q150 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q126
     let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q127
     have q152 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q108) q150) q151
     have q153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q146 q152
     have q154 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 17856⟩) rfl
     have q155 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q156 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
     have q157 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl
     have q158 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q158 rfl
     have q160 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q160 (@Eq.refl Bool true)
     have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
       (⟨248776, 0, 0⟩) rfl
     have q163 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q164 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q162 q163
     have q165 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q88 q155 q156 q157 q159 q161 q164 (@Eq.refl Bool true)
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q93 rfl
     have q167 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q167 (@Eq.refl Bool true)
     have q169 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q166 q169
     have q171 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q154 q170 (RankCircuits.Cash.L.packD _ _ q165)
     have q172 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q171
     have q173 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨30, 0, 0⟩) rfl
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨30, 0, 0⟩) (⟨0, 7463280, 17856⟩) q93 rfl
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) q167 rfl
     have q176 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 7463280, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q174 q176
     have q178 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q172 q173 q177
     have q179 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q145 q153) q178 (@RankCircuits.Cash.Proof.both ℝ _ _ q151 _ _ _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ q150 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q150 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q151 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q181 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps
     let q182 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
     let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
     let q184 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181)) q183
     have q185 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q21
     have q186 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q18
     have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
     have q189 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azl ℝ q3 q188)
     have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q189 q187 (@RankCircuits.Cash.Proof.azr ℝ q3 q188)
     have q191 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q185 q132 q186 q19 (@RankCircuits.Cash.Proof.ajs ℝ q3 q183 q118) q190
     have q192 := @RankCircuits.Cash.L.weaken ℝ _ q18 1 3 rfl (RankCircuits.Cash.L.refute _ _ q64)
     have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 q194 q79
     have q196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q195 q193 q79
     have q198 := fun (q180 : RankCircuits.Cash.L.D q184 3) => RankCircuits.Cash.L.orClash _ _ _ _ q191 q192 (RankCircuits.Cash.L.negD _ _ _ q196 q180)
     have q199 := @RankCircuits.Cash.L.unpackD ℝ q3 q184 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q198)
     have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) rfl
     have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
     have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q181) rfl
     have q203 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q204 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q181
     let q205 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182
     have q206 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q108) q204) q205
     have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q200 q206
     have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (⟨0, 6, 0⟩) rfl
     let q209 := RankCircuits.Cash.Proof.node q150 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ q108
     let q211 := RankCircuits.Cash.Proof.node q209 q204
     have q212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q208 (@RankCircuits.Cash.Proof.aj ℝ q3 q209 q204) (@RankCircuits.Cash.Proof.aj ℝ q3 q210 q211)
     let q213 := RankCircuits.Cash.Proof.node q205 q151
     have q214 := @RankCircuits.Cash.Proof.aj ℝ q3 q213 (RankCircuits.Cash.Proof.leaf ⟨0, 7463280, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q151 q205) q214
     have q216 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q210 q211) (RankCircuits.Cash.Proof.node q213 (RankCircuits.Cash.Proof.leaf ⟨0, 7463280, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
     have q217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q212 q215 q216
     have q218 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q179 (RankCircuits.Cash.Proof.heqMul _ _ _ q199 q207) q217
     have q219 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨30, 0, 0⟩) (⟨0, 6, 0⟩) (⟨24, 0, 0⟩) rfl
     let q220 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q108
     have q221 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1282514084988697458117, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q220
     have q222 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q219 q221
     let q223 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1282514084988697458117, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q220
     have q224 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.aj ℝ q3 q223 q211)
     have q225 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 740110674033720, 17856⟩)
       (⟨0, 7463280, 17856⟩) (⟨0, 740110681497000, 17856⟩) rfl
     let q226 := RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q105
     have q227 := @RankCircuits.Cash.Proof.aj ℝ q3 q226 (RankCircuits.Cash.Proof.leaf ⟨0, 740110681497000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q228 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q225 q227
     let q229 := RankCircuits.Cash.Proof.node q226 (RankCircuits.Cash.Proof.leaf ⟨0, 740110681497000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q230 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.aj ℝ q3 q213 q229)
     have q231 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q223 q211) (RankCircuits.Cash.Proof.node q213 q229)
     have q232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q230 q231
     have q233 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 q218 q232
     have q234 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
     have q235 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q126 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q126 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q237 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q126) q183 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q126) RankCircuits.Cash.Proof.z q183 q236 (@RankCircuits.Cash.Proof.azl ℝ q3 q183)
     have q238 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q131 q185 q22 q235 q237
     have q239 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q236 q193 q79
     have q240 := RankCircuits.Cash.L.negD _ _ 4 q239 (RankCircuits.Cash.L.packD _ _ q238)
     have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q126) rfl
     have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) rfl
     have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@RankCircuits.Cash.Proof.aj ℝ _ q134 _)
     have q244 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q243 q240
     have q245 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q134 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q182)) RankCircuits.Cash.Proof.Kind.eq q244
     have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q126) rfl
     have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q182) rfl
     have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q250 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
     let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q33) 1 RankCircuits.Cash.Proof.eps
     let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
     let q253 := RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250) q252)
     have q254 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q33
     have q255 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q30
     have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250
     have q258 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azr ℝ q3 q257)
     have q259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q258 (@RankCircuits.Cash.Proof.azl ℝ q3 q257)
     have q260 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q254 q132 q255 q31 (@RankCircuits.Cash.Proof.ajs ℝ q3 q252 q118) q259
     have q261 := @RankCircuits.Cash.L.weaken ℝ _ q30 1 3 rfl (RankCircuits.Cash.L.refute _ _ q56)
     have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q263 q79
     have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 q264 q79
     have q267 := fun (q249 : RankCircuits.Cash.L.D q253 3) => RankCircuits.Cash.L.orClash _ _ _ _ q260 q261 (RankCircuits.Cash.L.negD _ _ _ q265 q249)
     have q268 := @RankCircuits.Cash.L.unpackD ℝ q3 q253 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q267)
     have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
     have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q250) rfl
     have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
     have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q108
     let q274 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q251
     have q275 := @RankCircuits.Cash.Proof.aj ℝ q3 q273 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q250) q274)
     have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q272 q275
     have q277 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q250 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q250 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q279 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q250) q128 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q250) RankCircuits.Cash.Proof.z q128 q278 (@RankCircuits.Cash.Proof.azl ℝ q3 q128)
     have q280 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q255 q130 q28 q277 q279
     have q281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q278 q139 q79
     have q282 := RankCircuits.Cash.L.negD _ _ 4 q281 (RankCircuits.Cash.L.packD _ _ q280)
     have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q250) rfl
     have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q127) rfl
     have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@RankCircuits.Cash.Proof.aj ℝ _ q257 _)
     have q286 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q285 q282
     have q287 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q127)) RankCircuits.Cash.Proof.Kind.eq q286
     have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q250) rfl
     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q127) rfl
     have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q250 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     let q292 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q127
     have q293 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q291 (@RankCircuits.Cash.Proof.azl ℝ q3 q292)
     have q294 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.aj ℝ q3 q292 q274)
     have q295 := @RankCircuits.Cash.Proof.aj ℝ q3 q273 (RankCircuits.Cash.Proof.node q292 q274)
     have q296 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q294 q295
     have q297 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q268 q276) (RankCircuits.Cash.Proof.heqMul _ _ _ q287 q290) q296
     have q298 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q245 q248) q297 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q273 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q273)
       (@RankCircuits.Cash.Proof.right0 ℝ _ q292 q274 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q292) (@RankCircuits.Cash.Proof.aj ℝ _ _ q274)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q299 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q301 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q108) q252 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q108) RankCircuits.Cash.Proof.z q252 q300 (@RankCircuits.Cash.Proof.azl ℝ q3 q252)
     have q302 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q132 q254 q34 q299 q301
     have q303 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q263 q79
     have q304 := RankCircuits.Cash.L.negD _ _ 4 q303 (RankCircuits.Cash.L.packD _ _ q302)
     have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
     have q307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@RankCircuits.Cash.Proof.aj ℝ _ q118 _)
     have q308 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q307 q304
     have q309 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q251)) RankCircuits.Cash.Proof.Kind.eq q308
     have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
     have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q251) rfl
     have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q314 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
     have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q15 rfl
     have q316 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q317 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
     have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
     have q319 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
     have q321 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨2, 0, 0⟩) rfl
     have q322 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q88 q88 q156 q156 q320 q321
     have q323 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q322 q88 q317 q156 q318 q319
     have q324 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q323 q323 q314 q314 q315 q316
     have q325 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
     have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
     have q327 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q324 q155 q325 q157 q326 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q328 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
     have q329 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
     have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
     have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q331 q79
     have q334 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q11 q327 q328 q329 q330 q333
     have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
     have q336 := RankCircuits.Cash.L.posScaleD _ _ _ _ q328 q335 q67
     have q337 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
     have q339 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000000) q338
     have q340 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q339 q335
     have q341 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 1000000) q340
     have q342 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q341 q44 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q343 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q342 (And.right (ssmall e))
     have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q42) rfl
     have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q330 q344 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q346 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q329 q345 (RankCircuits.Cash.L.packD _ _ q343)
     have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q42 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q347 q79
     have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q15 rfl
     have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q42) rfl
     have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q349 q350 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q352 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q328 q351 (RankCircuits.Cash.L.negD _ _ _ q348 q346)
     have q353 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q104
     have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q355 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
     have q356 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q354 q355
     have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q359 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q358 (@RankCircuits.Cash.Proof.azr ℝ q3 q119)
     have q360 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q359 (@RankCircuits.Cash.Proof.azl ℝ q3 q119)
     have q362 := fun (q313 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q119 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q353 q334 q356 q360 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q48) q336 q352 q313 (@Eq.refl Bool true)
     have q363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.both ℝ _ q119 _ q110 _ _ _ _ q106 q358 q79) q79
     have q364 := RankCircuits.Cash.L.negD _ _ _ q363 (RankCircuits.Cash.L.refute _ _ q362)
     have q365 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q110 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q364
     have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) q167 rfl
     have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q105) rfl
     have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨30, 0, 0⟩) (⟨0, 180, 0⟩) q93 rfl
     have q369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q370 := RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q105
     have q371 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
     have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q369 q371
     have q373 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q365 q173 q372
     have q374 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
     have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q376 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q377 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q375 q376
     have q378 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q88 q377)
     have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q379 q79
     have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q15 rfl
     have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q93 rfl
     have q383 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q381 q382 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q384 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q374 q383 (RankCircuits.Cash.L.negD _ _ 1 q380 q378)
     have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
       (⟨50000000, 0, 34657358⟩) rfl
     have q386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q385 q79
     have q387 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q386 q384)
     have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 1282514084988697458117, 44642499999⟩) q15 rfl
     have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨740110684711260, 0, 17856⟩) q93 rfl
     have q390 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q388 q389 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q391 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q387 q98 q390
     have q392 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps)
     have q393 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 180, 0⟩)
       (⟨740110684711260, 0, 17856⟩) (⟨740110681497000, 0, 17856⟩) rfl
     have q394 := @RankCircuits.Cash.Proof.aj ℝ q3 q370 (RankCircuits.Cash.Proof.leaf ⟨740110681497000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q395 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q393 q394
     let q396 := RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨740110681497000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q397 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩
       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q396
     have q398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q392 q395 q397
     have q399 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q373 q391 q398
     have q400 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q181 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q181 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q402 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q181
     have q403 := @RankCircuits.Cash.Proof.left0 ℝ _ q402 q9 q204 RankCircuits.Cash.Proof.z q9 q401 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
     have q404 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q186 q10 q16 q400 q403
     have q405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q401 q84 q79
     have q406 := RankCircuits.Cash.L.negD _ _ 4 q405 (RankCircuits.Cash.L.packD _ _ q404)
     have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q181) rfl
     have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q8) rfl
     have q409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q407 q408 (@RankCircuits.Cash.Proof.aj ℝ _ q188 _)
     have q410 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q409 q406
     have q411 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q188 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8)) RankCircuits.Cash.Proof.Kind.eq q410
     have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q181) rfl
     have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q8) rfl
     have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q412 q413 (@RankCircuits.Cash.Proof.aj ℝ q3 q402 q9)
     have q415 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q399 (RankCircuits.Cash.Proof.heqMul _ _ _ q411 q414) (@RankCircuits.Cash.Proof.both ℝ _ _ q396 q402 q9 _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q402 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q402) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q396 q9) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q416 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q309 q312) q415 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q417 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨0, 8, 0⟩) (⟨0, 16, 0⟩) (⟨0, 24, 0⟩) rfl
     let q418 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q108
     have q419 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps) q418
     have q420 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q417 q419
     let q421 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q126
     have q422 := @RankCircuits.Cash.Proof.aj ℝ q3 q421 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q423 := RankCircuits.Cash.Proof.node q421 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q424 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.aj ℝ q3 q423 q402)
     let q425 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps) q418
     let q426 := RankCircuits.Cash.Proof.node q423 q402
     have q427 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q420 q424 (@RankCircuits.Cash.Proof.aj ℝ q3 q425 q426)
     have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q251 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     let q429 := RankCircuits.Cash.Proof.node q396 q9
     have q430 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q428 (@RankCircuits.Cash.Proof.azl ℝ q3 q429)
     let q431 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) q292
     have q432 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.aj ℝ q3 q431 q429)
     have q433 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q425 q426) (RankCircuits.Cash.Proof.node q431 q429)
     have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q427 q432 q433
     have q435 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q298 q416 q434
     have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q181 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q126 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q438 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨30, 0, 0⟩)
       (⟨0, 30, 0⟩) rfl
     have q439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q437 q438 q79
     have q440 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q439 q436 q79
     have q441 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 1282514084988697458117, 44642499999⟩) rfl
     have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨24, 0, 0⟩) (⟨0, 24, 0⟩) rfl
     have q443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q441 q442 q79
     have q444 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q440 q79
     have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q105 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
     have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 740110681497000, 17856⟩)
       (⟨740110681497000, 0, 17856⟩) rfl
     have q447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q446 q79
     have q448 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q447 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
     have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q450 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q127 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q449 q450 q79
     have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q451 q448 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
     have q453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q444 q452 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
     have q454 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q233 q435 q453
     have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q457 := fun (q1 : ¬1 ≤ F e) => have q76 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q81 := (RankCircuits.Cash.L.negD _ _ 1 q80
       (RankCircuits.Cash.L.packD _ _ q76) :); have q83 := (fun (q2 : RankCircuits.Cash.L.D q9 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13 (@RankCircuits.Cash.Proof.azr ℝ q3 q9) _ _ 2 _
       (RankCircuits.Cash.L.refute _ _ q66) q67 q81 q2 rfl :); have q85 := (RankCircuits.Cash.L.negD _ _ _ q84 (RankCircuits.Cash.L.refute _ _ q83) :); have q86 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q8) RankCircuits.Cash.Proof.Kind.gt q85 :); have q456 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q86 q454 q455 :); (RankCircuits.Cash.Proof.hfalse q456 :)
     exact Classical.byContradiction q457)
  · exact pow_pos e.s_pos _
  · (set_option backward.isDefEq.respectTransparency false in
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q4 := e.s
     let q5 := RankCircuits.Cash.Proof.pre q4 20 RankCircuits.Cash.Proof.eps
     let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps
     let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     have q8 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
     have q9 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
     have q10 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q10) rfl
     have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q11
     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q10) rfl
     have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 1 q10) rfl
     have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q15
     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 5 q10) rfl
     have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 10 10 q10) rfl
     have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q21
     have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q20 q22 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q26 q27
     have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q31 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q30 q27
     have q35 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
     have q36 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q38 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
     have q39 := RankCircuits.Cash.L.log2Upper _ _ q36 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q37 q38)
     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q10 rfl
     have q41 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q41 rfl
     have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q44 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q35 q43 (RankCircuits.Cash.L.packD _ _ q39)
     have q45 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q44
     have q46 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 22321249999⟩) rfl
     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨427504694996232486039, 0, 22321249999⟩) q10 rfl
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 493407116022480, 17856⟩) q41 rfl
     have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q50 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 q46 q49
     have q51 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 17856⟩) rfl
     have q52 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q53 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
     have q54 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl
     have q55 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q55 rfl
     have q57 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q57 (@Eq.refl Bool true)
     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
       (⟨248776, 0, 0⟩) rfl
     have q60 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q61 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q36 q52 q53 q54 q56 q58 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q59 q60) (@Eq.refl Bool true)
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q41 rfl
     have q63 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
     have q65 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q62 q65
     have q67 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q51 q66 (RankCircuits.Cash.L.packD _ _ q61)
     have q68 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q67
     have q69 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20, 0, 0⟩) rfl
     have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨20, 0, 0⟩) (⟨0, 4975520, 17856⟩) q41 rfl
     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) q63 rfl
     have q72 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4975520, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q70 q72
     have q74 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q68 q69 q73
     have q75 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 493407116022480, 17856⟩)
       (⟨0, 4975520, 17856⟩) (⟨0, 493407120998000, 17856⟩) rfl
     have q76 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 22321249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q77 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 22321249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩
       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 493407120998000, 17856⟩
       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q78 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q75 q77
     have q79 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 q74 q78
     let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)
     have q81 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q80
     let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps)
     have q83 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q82
     let q84 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q80) 1 RankCircuits.Cash.Proof.eps
     have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q87 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
     let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87
     have q89 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.azr ℝ q3 q88)
     have q90 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q81 q83 q13 q85 q89
     have q91 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q90)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q87) (@Eq.refl Bool true)
     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q84) (@Eq.refl Bool true)
     let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q87
     let q95 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q84
     have q96 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@RankCircuits.Cash.Proof.aj ℝ q3 q94 q95)
     have q97 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
     have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q99 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q100 := RankCircuits.Cash.L.log2Lower _ _ q36 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q98 q99)
     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q101 q27
     have q103 := RankCircuits.Cash.L.negD _ _ 1 q102 (RankCircuits.Cash.L.packD _ _ q100)
     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q10 rfl
     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q41 rfl
     have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q97 q106 q103
     have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
       (⟨50000000, 0, 34657358⟩) rfl
     have q109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q108 q27
     have q110 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q109 q107)
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 427504694996232486039, 22321249999⟩) q10 rfl
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨493407123140840, 0, 17856⟩) q41 rfl
     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q114 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q110 q46 q113
     have q115 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q91 q96) q114 (@RankCircuits.Cash.Proof.left0 ℝ _ q94 q95 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q94 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q94 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q95))
     have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 427504694996232486039, 22321249999⟩) rfl
     have q117 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q118 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q116 q117
     have q119 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 493407120998000, 17856⟩)
       (⟨493407123140840, 0, 17856⟩) (⟨120, 0, 0⟩) rfl
     have q120 := @RankCircuits.Cash.Proof.aj ℝ q3 q94 (RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q121 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q119 q120
     let q122 := RankCircuits.Cash.Proof.node q94 (RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q123 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q122
     have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q121 q123
     have q125 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q122) q95
     have q126 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q124 q125
     have q127 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q79 q115 q126
     let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 RankCircuits.Cash.Proof.eps)
     have q129 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q128
     have q130 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 10 RankCircuits.Cash.Proof.eps))
     let q131 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q128) 1 RankCircuits.Cash.Proof.eps
     have q132 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q131 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q131 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q134 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 10 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
     let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134
     have q136 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q133 (@RankCircuits.Cash.Proof.azr ℝ q3 q135)
     have q137 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q129 q130 q17 q132 q136
     have q138 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q137)
     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q134) (@Eq.refl Bool true)
     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q131) (@Eq.refl Bool true)
     have q141 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q134) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q131)
     have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q141
     have q143 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
     have q144 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q134 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q145 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
     have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q134 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q147 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q134) q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q134) RankCircuits.Cash.Proof.z q7 q146 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
     have q148 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q130 q145 q19 q144 q147
     have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q146 q149 q27
     have q151 := RankCircuits.Cash.L.negD _ _ 4 q150 (RankCircuits.Cash.L.packD _ _ q148)
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q134) rfl
     have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
     let q154 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q6
     have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@RankCircuits.Cash.Proof.aj ℝ q3 q135 q154)
     have q156 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q143 q155 q151
     have q157 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q135 q154) RankCircuits.Cash.Proof.Kind.eq q156
     have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q134) rfl
     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
     let q160 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     have q161 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q134) q160
     have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q159 q161
     have q163 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q138 q142) (RankCircuits.Cash.Proof.heqMul _ _ _ q157 q162) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q160 _
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q160 _ _ q160 q146 (@RankCircuits.Cash.Proof.azl ℝ _ q160)) (@RankCircuits.Cash.Proof.aj ℝ _ q160 _))
     let q165 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
     let q167 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q166) 1 RankCircuits.Cash.Proof.eps
     let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
     let q169 := RankCircuits.Cash.Proof.node q88 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131) q168)
     have q170 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q166
     have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q131
     have q174 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q172 (@RankCircuits.Cash.Proof.azr ℝ q3 q173)
     have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q171 q174 (@RankCircuits.Cash.Proof.azl ℝ q3 q173)
     have q176 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q83 q170 q129 q15 (@RankCircuits.Cash.Proof.aj ℝ q3 q88 q168) q175
     have q180 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q27
     have q181 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q180 (@RankCircuits.Cash.Proof.azr ℝ q3 q166)
     have q182 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q181 (And.left (ssmall e))
     have q184 := fun (q179 : RankCircuits.Cash.L.D q80 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 1 1 _ (RankCircuits.Cash.L.packD _ _ q182) (RankCircuits.Cash.L.packD _ _ q182) q179 rfl
     have q186 := fun (q178 : RankCircuits.Cash.L.D q82 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _ (RankCircuits.Cash.L.refute _ _ q184) (RankCircuits.Cash.L.refute _ _ q184) q178 rfl
     have q188 := fun (q177 : RankCircuits.Cash.L.D q128 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ 1 _ (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.packD _ _ q182) q177 rfl
     have q189 := @RankCircuits.Cash.L.weaken ℝ _ q128 1 3 rfl (RankCircuits.Cash.L.refute _ _ q188)
     have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q193 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131) q168 q173 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q167) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q191 q192 q27
     have q194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q190 q193 q27
     have q196 := fun (q164 : RankCircuits.Cash.L.D q169 3) => RankCircuits.Cash.L.orClash _ _ _ _ q176 q189 (RankCircuits.Cash.L.negD _ _ _ q194 q164)
     have q197 := @RankCircuits.Cash.L.unpackD ℝ q3 q169 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q196)
     have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q87) rfl
     have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q131) rfl
     have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q167) rfl
     let q201 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q131
     let q202 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q167
     have q203 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q200 (@RankCircuits.Cash.Proof.aj ℝ q3 q201 q202)
     let q204 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q87
     have q205 := @RankCircuits.Cash.Proof.aj ℝ q3 q204 (RankCircuits.Cash.Proof.node q201 q202)
     have q206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q198 q203 q205
     have q208 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q10 rfl
     have q210 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q211 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
     have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q10 rfl
     have q213 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q10 rfl
     have q215 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨2, 0, 0⟩) rfl
     have q216 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q36 q36 q53 q53 q214 q215
     have q217 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q216 q36 q211 q53 q212 q213
     have q218 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q217 q217 q208 q208 q209 q210
     have q219 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
     have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q10 rfl
     have q221 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q218 q52 q219 q54 q220 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q222 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
     have q223 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
     have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q227 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q225 q27
     have q228 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q8 q221 q222 q223 q224 q227
     have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q230 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q166 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q166 q229 (@RankCircuits.Cash.Proof.azl ℝ q3 q166)
     have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q10 rfl
     have q232 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q233 := RankCircuits.Cash.L.posScaleD _ _ _ _ q222 q231 q232
     have q234 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
     have q236 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000000) q235
     have q237 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q236 q231
     have q238 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 1000000) q237
     have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q240 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q239
     have q241 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q165)
     have q242 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q238 q240 q241
     have q243 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q242 (And.right (ssmall e))
     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
     have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q244 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q246 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q223 q245 (RankCircuits.Cash.L.packD _ _ q243)
     have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q247 q27
     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q10 rfl
     have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
     have q251 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q166
     have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q250 q251
     have q253 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q222 q252 (RankCircuits.Cash.L.negD _ _ _ q248 q246)
     have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q256 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q255 q254 q27
     have q257 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azl ℝ q3 q168)
     have q259 := fun (q207 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q168) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q170 q228 q230 q257 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q182) q233 q253 q207
       (@Eq.refl Bool true)
     have q260 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q192 q27
     have q261 := RankCircuits.Cash.L.negD _ _ _ q260 (RankCircuits.Cash.L.refute _ _ q259)
     have q262 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167)) RankCircuits.Cash.Proof.Kind.ge q261
     have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q167) rfl
     have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨20, 0, 0⟩) (⟨0, 120, 0⟩) q41 rfl
     have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) q63 rfl
     have q266 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q265 q264 q266
     have q268 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q167)
     have q269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q263 q268
     have q270 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q262 q69 q269
     have q271 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q167 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q167 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q273 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84)
     have q274 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q272 q273
     have q275 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q170 q81 q11 q271 q274
     have q276 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q277 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q167) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q167) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q84) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q272 q276 q27
     have q278 := RankCircuits.Cash.L.negD _ _ 4 q277 (RankCircuits.Cash.L.packD _ _ q275)
     have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q167) rfl
     have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q84) rfl
     let q281 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q84
     have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q280 (@RankCircuits.Cash.Proof.aj ℝ q3 q168 q281)
     have q283 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q143 q282 q278
     have q284 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q168 q281) RankCircuits.Cash.Proof.Kind.eq q283
     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q167) rfl
     have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q84) rfl
     let q287 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q84
     have q288 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q167) q287
     have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q286 q288
     have q290 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q167 (⟨0, 20, 0⟩) (⟨16, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     let q291 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q167
     have q292 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q290 (@RankCircuits.Cash.Proof.aj ℝ q3 q291 q287)
     have q293 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q291 q287)
     have q294 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q292 q293
     have q295 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q270 (RankCircuits.Cash.Proof.heqMul _ _ _ q284 q289) q294
     have q296 := @RankCircuits.Cash.Proof.aj ℝ q3 q204 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q297 := RankCircuits.Cash.Proof.node q204 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q298 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q297
     have q299 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q296 q298
     have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q167 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q301 := @RankCircuits.Cash.Proof.right0 ℝ _ q291 q287 q202 RankCircuits.Cash.Proof.z q287 q300 (@RankCircuits.Cash.Proof.azl ℝ q3 q287)
     have q302 := @RankCircuits.Cash.Proof.left1 ℝ _ q201 q202 (RankCircuits.Cash.Proof.node q291 q287) q287 (RankCircuits.Cash.Proof.node q201 q287) q301 (@RankCircuits.Cash.Proof.aj ℝ q3 q201 q287)
     let q303 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q297
     have q304 := @RankCircuits.Cash.Proof.aj ℝ q3 q303 (RankCircuits.Cash.Proof.node q201 q287)
     have q305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q299 q302 q304
     have q306 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q197 q206) q295 q305
     have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q131 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q308 := @RankCircuits.Cash.Proof.right0 ℝ _ q201 q287 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q131) RankCircuits.Cash.Proof.z q287 q307 (@RankCircuits.Cash.Proof.azl ℝ q3 q287)
     have q309 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q308 (@RankCircuits.Cash.Proof.aj ℝ q3 q160 q287)
     have q310 := @RankCircuits.Cash.Proof.aj ℝ q3 q303 (RankCircuits.Cash.Proof.node q160 q287)
     have q311 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q309 q310
     have q312 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q163 q306 q311
     have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q84 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q314 := @RankCircuits.Cash.Proof.right1 ℝ _ q160 q287 q95 RankCircuits.Cash.Proof.z q160 q313 (@RankCircuits.Cash.Proof.azr ℝ q3 q160)
     have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩)
       (⟨0, 20, 0⟩) rfl
     have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q87 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) rfl
     have q318 := @RankCircuits.Cash.Proof.both ℝ _ q94 (RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q204 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q316 q317 q27
     have q319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q315 q318 q27
     have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q319 q314 (@RankCircuits.Cash.Proof.azl ℝ q3 q160)
     have q321 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q127 q312 q320
     have q323 := fun (q1 : ¬q e ≤ 1) => have q24 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q29 := (RankCircuits.Cash.L.negD _ _ 1 q28
       (RankCircuits.Cash.L.packD _ _ q24) :); have q33 := (fun (q2 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q8 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ q3 q7) _ 1 1 _ (@RankCircuits.Cash.L.topD ℝ _ _) (RankCircuits.Cash.L.packD _ _ q9)
       (RankCircuits.Cash.L.negD _ _ 2 q31 q29) q2 rfl :); have q34 := (@RankCircuits.Cash.L.unpackD ℝ q3 q7 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q33) :);
       have q322 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 q321 q149 :); (RankCircuits.Cash.Proof.hfalse q322 :)
     exact Classical.byContradiction q323)
  · exact (hx i).trans (by (set_option backward.isDefEq.respectTransparency false in
                            let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            let q4 := RankCircuits.Cash.Proof.pre (x none) 1 RankCircuits.Cash.Proof.eps
                            let q5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                            let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
                            let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                            have q8 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q5
                            have q9 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                            have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q11 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q3 q5)
                            let q14 := e.s
                            let q15 := q14⁻¹
                            let q16 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 20 RankCircuits.Cash.Proof.eps)
                            have q17 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                            have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 10 10 q17) rfl
                            let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 10 RankCircuits.Cash.Proof.eps)
                            have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 5 5 q17) rfl
                            let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 5 RankCircuits.Cash.Proof.eps)
                            have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 4 1 q17) rfl
                            let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 4 RankCircuits.Cash.Proof.eps)
                            have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 2 2 q17) rfl
                            let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 2 RankCircuits.Cash.Proof.eps)
                            have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 1 1 q17) rfl
                            have q32 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q14)
                            let q38 := RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps
                            have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q40 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q14) q39
                            have q41 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                            have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q40 q41
                            have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q14 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q14)
                              (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                            have q45 := RankCircuits.Cash.L.negD _ _ 1 q39 (RankCircuits.Cash.L.packD _ _ q44)
                            have q47 := fun (q37 : q14 ≤ 0) => have q43 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 q37 :); have q46 := (RankCircuits.Cash.L.intersect _ 5 2
                              (RankCircuits.Cash.L.packD _ _ q43) q45 :); (RankCircuits.Cash.L.botD _ q46 :)
                            have q48 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 1 RankCircuits.Cash.Proof.eps)) 6) => have q36 := (fun (q33 : 0 < q14⁻¹) =>
                              have q34 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q14 q14 _ _
                              (@RankCircuits.Cash.Proof.normAtom ℝ _ q14) (@RankCircuits.Cash.Proof.normAtom ℝ _ q14) (@RankCircuits.Cash.Proof.normAtom ℝ _ q15)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                              (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q33 :); have q35 := (RankCircuits.Cash.L.intersect _ 1 _
                              (RankCircuits.Cash.L.packD _ _ q34) q31 :); (RankCircuits.Cash.L.botD _ q35 :) :); (Or.elim (And.left (And.right q32)) q36 q47 :)
                            have q50 := fun (q28 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q48) (RankCircuits.Cash.L.refute _ _ q48) q28 rfl
                            have q52 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ (RankCircuits.Cash.L.refute _ _ q50) (RankCircuits.Cash.L.refute _ _ q50) q25 rfl
                            have q54 := fun (q22 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q52) (RankCircuits.Cash.L.refute _ _ q48) q22 rfl
                            have q56 := fun (q19 : RankCircuits.Cash.L.D q20 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q54) (RankCircuits.Cash.L.refute _ _ q54) q19 rfl
                            have q58 := fun (q13 : RankCircuits.Cash.L.D q16 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q56) (RankCircuits.Cash.L.refute _ _ q56) q13 rfl
                            let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 20 q4)
                            have q61 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q60
                            let q63 := RankCircuits.Cash.Proof.pre q15 30 RankCircuits.Cash.Proof.eps
                            let q64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                            have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 15 15 q17) rfl
                            let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 15 RankCircuits.Cash.Proof.eps)
                            have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 14 1 q17) rfl
                            let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 14 RankCircuits.Cash.Proof.eps)
                            have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 7 7 q17) rfl
                            let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 7 RankCircuits.Cash.Proof.eps)
                            have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 6 1 q17) rfl
                            let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 6 RankCircuits.Cash.Proof.eps)
                            have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 3 3 q17) rfl
                            let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q15 3 RankCircuits.Cash.Proof.eps)
                            have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 2 1 q17) rfl
                            have q82 := fun (q78 : RankCircuits.Cash.L.D q79 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q50) (RankCircuits.Cash.L.refute _ _ q48) q78 rfl
                            have q84 := fun (q75 : RankCircuits.Cash.L.D q76 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q82) (RankCircuits.Cash.L.refute _ _ q82) q75 rfl
                            have q86 := fun (q72 : RankCircuits.Cash.L.D q73 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q84) (RankCircuits.Cash.L.refute _ _ q48) q72 rfl
                            have q88 := fun (q69 : RankCircuits.Cash.L.D q70 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _ (RankCircuits.Cash.L.refute _ _ q86) (RankCircuits.Cash.L.refute _ _ q86) q69 rfl
                            have q90 := fun (q66 : RankCircuits.Cash.L.D q67 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q88) (RankCircuits.Cash.L.refute _ _ q48) q66 rfl
                            have q92 := fun (q62 : RankCircuits.Cash.L.D q64 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q90) (RankCircuits.Cash.L.refute _ _ q90) q62 rfl
                            have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q15 1 _ q29 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q15 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q15)) q30) q27
                            have q94 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q93 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q15) q24
                            have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q94 q21
                            have q96 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q95 q18
                            have q97 := RankCircuits.Cash.Proof.preR q15 _ _ _ 20 (@RankCircuits.Cash.Proof.epsR ℝ q3 q4)
                            have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                            have q99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (x none)) q96 q98
                            have q100 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q15 2 q29 _ q79 (@RankCircuits.Cash.Proof.powDouble ℝ _ q15 1 _ q29 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q15 _
                              (@RankCircuits.Cash.Proof.normAtom ℝ q3 q15)) q30) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q15) q80) q77
                            have q101 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q15) q74
                            have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q71
                            have q103 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q15) q68
                            have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q65
                            have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q99 (RankCircuits.Cash.Proof.normNeg _ _ _ q104 q105) (@RankCircuits.Cash.Proof.aj ℝ _ q60 _)
                            have q108 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q64
                            have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.azr ℝ q3 q60)
                            let q111 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q64) 1 RankCircuits.Cash.Proof.eps
                            have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q113 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q60) 1 RankCircuits.Cash.Proof.eps
                            let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113
                            have q115 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q112 (@RankCircuits.Cash.Proof.azr ℝ q3 q114)
                            let q116 := RankCircuits.Cash.Proof.node q114 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111)
                            have q121 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                            have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q124 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                            have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q122 q123 q124
                            have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q127 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (x none)) q126
                            have q128 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                            have q129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q127 q128
                            have q130 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q129 hx1
                            have q131 := RankCircuits.Cash.L.negD _ _ 5 q125 (RankCircuits.Cash.L.packD _ _ q130)
                            have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q138 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q16) 1 RankCircuits.Cash.Proof.eps
                            let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138
                            let q140 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113)) q139
                            have q141 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q16
                            have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q144 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q114 q7 RankCircuits.Cash.Proof.z q114 q143 (@RankCircuits.Cash.Proof.azl ℝ q3 q114)
                            have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q142 (@RankCircuits.Cash.Proof.azr ℝ q3 q114)
                            have q146 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q8 q141 q61 q98 (@RankCircuits.Cash.Proof.aj ℝ q3 q7 q139) q145
                            have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q134 q149 q124
                            have q151 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q148 q124
                            have q160 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q79
                            have q161 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q76
                            let q162 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
                            have q163 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q162 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q165 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
                            let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                            have q167 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.azr ℝ q3 q166)
                            have q168 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q160 q161 q77 q163 q167
                            have q169 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q168)
                            have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) (@Eq.refl Bool true)
                            have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) (@Eq.refl Bool true)
                            let q172 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q165
                            let q173 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q162
                            have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q3 q172 q173)
                            have q175 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                            have q176 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                            have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                            have q178 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q179 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q177 q178
                            have q180 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q176 q179)
                            have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q181 q124
                            have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q17 rfl
                            have q184 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q184 rfl
                            have q186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q185 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q187 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q175 q186 (RankCircuits.Cash.L.negD _ _ 1 q182 q180)
                            have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                            have q189 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q122 q188 q124
                            have q190 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                              (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                              (RankCircuits.Cash.L.negD _ _ _ q189 q187)
                            have q191 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 44642499999⟩) rfl
                            have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 427504694996232486039, 44642499999⟩) q17 rfl
                            have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨246703561570420, 0, 17856⟩) q184 rfl
                            have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q192 q193 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q195 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q190 q191 q194
                            have q196 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q169 q174) q195 (@RankCircuits.Cash.Proof.left0 ℝ _ q172 q173 _ _ _
                              (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q172 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q172 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q173))
                            have q197 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q29
                            have q198 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q26
                            let q199 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
                            have q200 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q199 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q199 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q202 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                            let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202
                            have q204 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.azr ℝ q3 q203)
                            have q205 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q197 q198 q27 q200 q204
                            have q206 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q205)
                            have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q202) (@Eq.refl Bool true)
                            have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q199) (@Eq.refl Bool true)
                            let q209 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q202
                            let q210 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q199
                            have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@RankCircuits.Cash.Proof.aj ℝ q3 q209 q210)
                            have q212 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q20
                            let q213 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q20) 1 RankCircuits.Cash.Proof.eps
                            have q214 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q213 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q213 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q216 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q213
                            let q217 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q213
                            have q218 := @RankCircuits.Cash.Proof.left1 ℝ _ q139 q216 q217 RankCircuits.Cash.Proof.z q139 q215 (@RankCircuits.Cash.Proof.azr ℝ q3 q139)
                            have q219 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q212 q141 q18 q214 q218
                            have q220 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q219)
                            have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q138) (@Eq.refl Bool true)
                            have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q213) (@Eq.refl Bool true)
                            let q223 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q138
                            have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q221 q222 (@RankCircuits.Cash.Proof.aj ℝ q3 q223 q217)
                            have q225 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q67
                            let q226 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
                            have q227 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                            have q230 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.azr ℝ q3 q229)
                            have q231 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q225 q108 q65 q227 q230
                            have q232 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q231)
                            have q233 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q220 q224) q232 (@RankCircuits.Cash.Proof.both ℝ _ q223 q217 q229 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q223 q229)
                              (@RankCircuits.Cash.Proof.aj ℝ _ q217 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q234 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q73
                            have q235 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q70
                            let q236 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q73) 1 RankCircuits.Cash.Proof.eps
                            have q237 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q236 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q239 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                            let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q239
                            have q241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q238 (@RankCircuits.Cash.Proof.azr ℝ q3 q240)
                            have q242 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q234 q235 q71 q237 q241
                            have q243 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q242)
                            have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q239) (@Eq.refl Bool true)
                            have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q236) (@Eq.refl Bool true)
                            let q246 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q239
                            let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q236
                            have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@RankCircuits.Cash.Proof.aj ℝ q3 q246 q247)
                            have q249 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q233 (RankCircuits.Cash.Proof.heqMul _ _ _ q243 q248) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q246 q247 _ _ _
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ q246) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q247) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q250 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q206 q211) q249 (@RankCircuits.Cash.Proof.both ℝ _ q209 q210 _ _ _ _ _
                              (@RankCircuits.Cash.Proof.aj ℝ _ q209 _) (@RankCircuits.Cash.Proof.right0 ℝ _ q247 _ q210 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q210 q247) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            let q251 := RankCircuits.Cash.Proof.node q172 (RankCircuits.Cash.Proof.leaf ⟨246703561570420, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            let q252 := RankCircuits.Cash.Proof.node q209 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q223 q229) q246)
                            let q253 := RankCircuits.Cash.Proof.node q251 q252
                            have q254 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499999⟩ RankCircuits.Cash.Proof.eps) q253
                            have q255 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q251 q252) q254
                            let q256 := RankCircuits.Cash.Proof.node q210 q173
                            have q257 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q173 q210) (@RankCircuits.Cash.Proof.aj ℝ q3 q247 q256)
                            let q258 := RankCircuits.Cash.Proof.node q247 q256
                            let q259 := RankCircuits.Cash.Proof.node q217 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q226)
                            have q260 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q257 (@RankCircuits.Cash.Proof.aj ℝ q3 q258 q259)
                            let q261 := RankCircuits.Cash.Proof.node q258 q259
                            have q262 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499999⟩ RankCircuits.Cash.Proof.eps) q253) q261
                            have q263 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q255 q260 q262
                            have q264 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q196 q250 q263
                            have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q148 q112 q124
                            have q266 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q265 (@RankCircuits.Cash.Proof.azl ℝ q3 q246)
                            have q267 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q266 (@RankCircuits.Cash.Proof.aj ℝ q3 q209 q246)
                            let q268 := RankCircuits.Cash.Proof.node q209 q246
                            have q269 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.aj ℝ q3 q251 q268)
                            have q270 := @RankCircuits.Cash.Proof.ajs ℝ q3 q7 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499999⟩ RankCircuits.Cash.Proof.eps)
                            let q271 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499999⟩ RankCircuits.Cash.Proof.eps) q7
                            let q272 := RankCircuits.Cash.Proof.node q251 q268
                            have q273 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q269 (@RankCircuits.Cash.Proof.aj ℝ q3 q271 q272)
                            have q274 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q271 q272) q261
                            have q275 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q273 q274
                            let q278 := RankCircuits.Cash.Proof.pre (Real.log q15) 1 RankCircuits.Cash.Proof.eps
                            let q279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q278
                            let q280 := RankCircuits.Cash.Proof.node q166 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236) q279)
                            have q281 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q15)
                            have q282 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q15) q281
                            have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q278 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q285 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q236
                            have q286 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.azr ℝ q3 q285)
                            have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q283 q286 (@RankCircuits.Cash.Proof.azl ℝ q3 q285)
                            have q288 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q161 q282 q234 q74 (@RankCircuits.Cash.Proof.aj ℝ q3 q166 q279) q287
                            have q289 := @RankCircuits.Cash.L.weaken ℝ _ q73 1 3 rfl (RankCircuits.Cash.L.refute _ _ q86)
                            have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q278 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q293 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236) q279 q285 (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q278) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q291 q292 q124
                            have q294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q293 q124
                            have q296 := fun (q277 : RankCircuits.Cash.L.D q280 3) => RankCircuits.Cash.L.orClash _ _ _ _ q288 q289 (RankCircuits.Cash.L.negD _ _ _ q294 q277)
                            have q297 := @RankCircuits.Cash.L.unpackD ℝ q3 q280 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q296)
                            have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
                            have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q236) rfl
                            have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q278) rfl
                            let q301 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q236
                            let q302 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q278
                            have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q299 q300 (@RankCircuits.Cash.Proof.aj ℝ q3 q301 q302)
                            let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q165
                            have q305 := @RankCircuits.Cash.Proof.aj ℝ q3 q304 (RankCircuits.Cash.Proof.node q301 q302)
                            have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q298 q303 q305
                            let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q199
                            let q309 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q308 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162)) q279
                            have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                            have q312 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q310 (@RankCircuits.Cash.Proof.azl ℝ q3 q311)
                            have q313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q312 q284 (@RankCircuits.Cash.Proof.azr ℝ q3 q311)
                            have q314 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q197 q282 q160 q80 (@RankCircuits.Cash.Proof.aj ℝ q3 q308 q279) q313
                            have q315 := @RankCircuits.Cash.L.weaken ℝ _ q79 1 3 rfl (RankCircuits.Cash.L.refute _ _ q82)
                            have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q318 := @RankCircuits.Cash.Proof.both ℝ _ q308 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162) (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q199) q311 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q316 q317 q124
                            have q319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q318 q292 q124
                            have q321 := fun (q307 : RankCircuits.Cash.L.D q309 3) => RankCircuits.Cash.L.orClash _ _ _ _ q314 q315 (RankCircuits.Cash.L.negD _ _ _ q319 q307)
                            have q322 := @RankCircuits.Cash.L.unpackD ℝ q3 q309 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q321)
                            have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q278) rfl
                            have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q199) rfl
                            have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) rfl
                            let q326 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q199
                            let q327 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q162
                            have q328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q325 (@RankCircuits.Cash.Proof.aj ℝ q3 q326 q327)
                            let q329 := RankCircuits.Cash.Proof.node q326 q327
                            have q330 := @RankCircuits.Cash.Proof.aj ℝ q3 q329 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q278)
                            have q331 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q323 q330
                            have q332 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q278 (⟨0, 4, 0⟩) (⟨0, 8, 0⟩) (⟨0, 12, 0⟩) rfl
                            let q333 := RankCircuits.Cash.Proof.node q301 q329
                            let q334 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q278
                            have q335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q301 q329) q332 (@RankCircuits.Cash.Proof.aj ℝ q3 q333 q334)
                            have q336 := @RankCircuits.Cash.Proof.aj ℝ q3 q304 (RankCircuits.Cash.Proof.node q333 q334)
                            have q337 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q335 q336
                            have q338 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q297 q306) (RankCircuits.Cash.Proof.heqMul _ _ _ q322 q331) q337
                            let q340 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps
                            let q341 := RankCircuits.Cash.Proof.node q203 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q340) q279)
                            have q342 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q23
                            have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q340
                            have q345 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.azr ℝ q3 q344)
                            have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q343 q345 (@RankCircuits.Cash.Proof.azl ℝ q3 q344)
                            have q347 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q198 q282 q342 q24 (@RankCircuits.Cash.Proof.aj ℝ q3 q203 q279) q346
                            have q348 := @RankCircuits.Cash.L.weaken ℝ _ q23 1 3 rfl (RankCircuits.Cash.L.refute _ _ q54)
                            have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q340 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q350 q292 q124
                            have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q349 q351 q124
                            have q354 := fun (q339 : RankCircuits.Cash.L.D q341 3) => RankCircuits.Cash.L.orClash _ _ _ _ q347 q348 (RankCircuits.Cash.L.negD _ _ _ q352 q339)
                            have q355 := @RankCircuits.Cash.L.unpackD ℝ q3 q341 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q354)
                            have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q202) rfl
                            have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q340) rfl
                            have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q278) rfl
                            have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q357 q358 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q360 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q202
                            let q361 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q278
                            have q362 := @RankCircuits.Cash.Proof.aj ℝ q3 q360 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q340) q361)
                            have q363 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q356 q359 q362
                            have q364 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                            have q365 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q340 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q340 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q367 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213)
                            have q368 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q366 q367
                            have q369 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q342 q212 q21 q365 q368
                            have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q371 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q340) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q340)
                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q213) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q366 q370 q124
                            have q372 := RankCircuits.Cash.L.negD _ _ 4 q371 (RankCircuits.Cash.L.packD _ _ q369)
                            have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q340) rfl
                            have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q213) rfl
                            let q375 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q213
                            have q376 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q373 q374 (@RankCircuits.Cash.Proof.aj ℝ q3 q344 q375)
                            have q377 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q376 q372
                            have q378 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q344 q375) RankCircuits.Cash.Proof.Kind.eq q377
                            have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q340) rfl
                            have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q213) rfl
                            have q381 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q340) q216
                            have q382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q380 q381
                            have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q340 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                            have q384 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q340) q216 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q340) RankCircuits.Cash.Proof.z q216 q383
                              (@RankCircuits.Cash.Proof.azl ℝ q3 q216)
                            have q385 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q384 (@RankCircuits.Cash.Proof.aj ℝ q3 q216 q361)
                            have q386 := @RankCircuits.Cash.Proof.aj ℝ q3 q360 (RankCircuits.Cash.Proof.node q216 q361)
                            have q387 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q385 q386
                            have q388 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q355 q363) (RankCircuits.Cash.Proof.heqMul _ _ _ q378 q382) q387
                            have q389 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 248775⟩) rfl
                            have q390 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                            have q391 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                            have q392 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl
                            have q393 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q393 rfl
                            have q395 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q395 (@Eq.refl Bool true)
                            have q397 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                            have q398 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q399 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q397 q398
                            have q400 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q176 q390 q391 q392 q394 q396 q399 (@Eq.refl Bool true)
                            have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                            have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q401 q124
                            have q403 := RankCircuits.Cash.L.negD _ _ 1 q402 (RankCircuits.Cash.L.packD _ _ q400)
                            have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q184 rfl
                            have q405 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q405 (@Eq.refl Bool true)
                            have q407 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q406 q407
                            have q409 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q389 q408 q403
                            have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                            have q411 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q410 q124
                            have q412 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q411 q409)
                            have q413 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2487760, 0, 17856⟩) rfl
                            have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2487760, 0, 17856⟩) (⟨0, 2487760, 17856⟩) q184 rfl
                            have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨2487760, 0, 17856⟩) (⟨10, 0, 0⟩) q405 rfl
                            have q416 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2487760, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q417 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q414 q415 q416
                            have q418 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q412 q413 q417
                            have q419 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q388 q418 (@RankCircuits.Cash.Proof.both ℝ _ q360 _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.ajs ℝ _ q360 _) (@RankCircuits.Cash.Proof.left0 ℝ _ q216 q361 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q216 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q361))
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q420 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                            have q421 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q422 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                            have q423 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q421 q422
                            have q424 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q176 q423)
                            have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q17 rfl
                            have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q184 rfl
                            have q427 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q425 q426 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q428 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q420 q427 q424
                            have q429 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                              (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q428
                            have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨427504694996232486039, 0, 44642499999⟩) q17 rfl
                            have q431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 44642499999⟩) (⟨0, 246703558011240, 17856⟩) q184 rfl
                            have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q430 q431 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q433 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q429 q191 q432
                            have q434 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q14))
                            have q435 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q14)
                            let q436 := RankCircuits.Cash.Proof.pre (Real.log q14) 1 RankCircuits.Cash.Proof.eps
                            have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q436 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q438 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q436) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q278)
                            have q439 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q435 q437) (RankCircuits.Cash.Proof.normNeg _ _ _ q281 q292) q438
                            have q440 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q439 q434
                            have q441 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q436 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q284 q441 q124
                            have q443 := RankCircuits.Cash.L.negD _ _ 4 q442 (RankCircuits.Cash.L.packD _ _ q440)
                            let q444 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q436
                            have q445 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q279 q444) RankCircuits.Cash.Proof.Kind.eq q443
                            have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q278) rfl
                            have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q436) rfl
                            have q448 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q446 q447 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q450 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                            have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q17 rfl
                            have q452 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                            have q453 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                            have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q17 rfl
                            have q455 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                            have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
                            have q457 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q458 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q176 q176 q391 q391 q456 q457
                            have q459 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q458 q176 q453 q391 q454 q455
                            have q460 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q459 q459 q450 q450 q451 q452
                            have q461 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
                            have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q17 rfl
                            have q463 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q460 q390 q461 q392 q462 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q464 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
                            have q465 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                            have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                            have q467 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                            have q468 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q469 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q467 q468 q124
                            have q470 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q9 q463 q464 q465 q466 q469
                            have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q17 rfl
                            have q472 := RankCircuits.Cash.L.posScaleD _ _ _ _ q464 q471 q121
                            have q473 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                            have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q17 rfl
                            have q475 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000000) q474
                            have q476 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q475 q471
                            have q477 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 1000000) q476
                            have q478 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q477 q40 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q479 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q478 (And.right (ssmall e))
                            have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q38) rfl
                            have q481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q466 q480 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q482 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q465 q481 (RankCircuits.Cash.L.packD _ _ q479)
                            have q483 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q38 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                            have q484 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q122 q483 q124
                            have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q17 rfl
                            have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q38) rfl
                            have q487 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q485 q486 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q488 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q464 q487 (RankCircuits.Cash.L.negD _ _ _ q484 q482)
                            have q489 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨6, 0, 0⟩) rfl
                            have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q184 rfl
                            have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q436) rfl
                            have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q405 rfl
                            have q493 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q444
                            have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q491 q493
                            have q495 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                              (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q444)
                            have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q490 q494 q495
                            have q498 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q14) q435
                            have q499 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                            have q500 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                            have q501 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q499 q500
                            have q502 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                            have q503 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q504 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q503 (@RankCircuits.Cash.Proof.azl ℝ q3 q444)
                            have q505 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q502 q504 (@RankCircuits.Cash.Proof.azl ℝ q3 q444)
                            have q507 := fun (q449 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                              (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q436))) 1) =>
                              have q497 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q489 q496 q449 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q498 q470 q501 q505 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q44) q472 q488 q497
                                                                                                        (@Eq.refl Bool true) :)
                            have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q436 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                            have q509 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                            have q510 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q509 q508 q124
                            have q511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q510 q124
                            have q512 := RankCircuits.Cash.L.negD _ _ _ q511 (RankCircuits.Cash.L.refute _ _ q507)
                            have q513 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                              (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q436))) RankCircuits.Cash.Proof.Kind.ge q512
                            have q514 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨60, 0, 0⟩) rfl
                            have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) q184 rfl
                            have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨60, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q436) rfl
                            have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨60, 0, 0⟩) (⟨0, 10, 0⟩) q405 rfl
                            let q518 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q436
                            have q519 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q518
                            have q520 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q517 q516 q519
                            have q521 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                              (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q518)
                            have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q515 q520 q521
                            have q523 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q513 q514 q522
                            have q524 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q436 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                            let q525 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q278
                            have q526 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q524 (@RankCircuits.Cash.Proof.azr ℝ q3 q525)
                            have q527 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q525
                            have q528 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q526 q527
                            let q529 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q525
                            have q530 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q529
                            have q531 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q528 q530
                            have q532 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q445 q448) q523 q531
                            have q533 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 246703558011240, 17856⟩) (⟨0, 60, 0⟩) (⟨0, 246703559082660, 17856⟩) rfl
                            have q534 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 246703559082660, 17856⟩
                              (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q535 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q533 q534
                            have q536 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                              ⟨0, 246703559082660, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q529
                            have q537 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q535 q536
                            have q538 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q433 q532 q537
                            let q540 := RankCircuits.Cash.Proof.node q240 (RankCircuits.Cash.Proof.node q279 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q226))
                            have q541 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q542 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q226)
                            have q543 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q284 q542
                            have q544 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q541 q543 q542
                            have q545 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q235 q282 q225 q68 (@RankCircuits.Cash.Proof.aj ℝ q3 q240 q279) q544
                            have q546 := @RankCircuits.Cash.L.weaken ℝ _ q67 1 3 rfl (RankCircuits.Cash.L.refute _ _ q90)
                            have q547 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q548 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q226 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q549 := @RankCircuits.Cash.Proof.both ℝ _ q279 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q226) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q278) (RankCircuits.Cash.Proof.leaf
                              ⟨1, 0, 0⟩ q226) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q292 q548 q124
                            have q550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q547 q549 q124
                            have q552 := fun (q539 : RankCircuits.Cash.L.D q540 3) => RankCircuits.Cash.L.orClash _ _ _ _ q545 q546 (RankCircuits.Cash.L.negD _ _ _ q550 q539)
                            have q553 := @RankCircuits.Cash.L.unpackD ℝ q3 q540 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q552)
                            have q554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q239) rfl
                            have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q278) rfl
                            have q556 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q226) (@Eq.refl Bool true)
                            let q557 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q278
                            let q558 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q226
                            have q559 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q555 q556 (@RankCircuits.Cash.Proof.aj ℝ q3 q557 q558)
                            let q560 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q239
                            have q561 := @RankCircuits.Cash.Proof.aj ℝ q3 q560 (RankCircuits.Cash.Proof.node q557 q558)
                            have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q554 q559 q561
                            have q563 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 246703559082660, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q560
                            let q564 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 246703559082660, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q560
                            have q565 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q564
                            have q566 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q563 q565
                            have q567 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q278 (⟨10, 0, 0⟩) (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) rfl
                            let q568 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q278
                            have q569 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.aj ℝ q3 q568 q558)
                            let q570 := RankCircuits.Cash.Proof.node q568 q558
                            have q571 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q570
                            have q572 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q569 q571
                            have q573 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q564) (RankCircuits.Cash.Proof.node
                              (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q570)
                            have q574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q566 q572 q573
                            have q575 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q538 (RankCircuits.Cash.Proof.heqMul _ _ _ q553 q562) q574
                            have q576 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 2487760, 17856⟩) (⟨0, 246703559082660, 17856⟩) (⟨0, 246703561570420, 17856⟩) rfl
                            let q577 := RankCircuits.Cash.Proof.node q360 q560
                            have q578 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q577
                            have q579 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.aj ℝ q3 q360 q560) q578
                            let q580 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q577
                            have q581 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q580
                            have q582 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q579 q581
                            have q583 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                            have q584 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.azr ℝ q3 q216)
                            have q585 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q278 (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) (⟨12, 0, 0⟩) rfl
                            let q586 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q278
                            have q587 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q585 (@RankCircuits.Cash.Proof.aj ℝ q3 q586 q558)
                            let q588 := RankCircuits.Cash.Proof.node q586 q558
                            have q589 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q584 q587 (@RankCircuits.Cash.Proof.aj ℝ q3 q216 q588)
                            have q590 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q580)
                              (RankCircuits.Cash.Proof.node q216 q588)
                            have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q582 q589 q590
                            have q592 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q419 q575 q591
                            have q593 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q278 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                            have q594 := @RankCircuits.Cash.Proof.right0 ℝ _ q586 q558 q334 RankCircuits.Cash.Proof.z q558 q593 (@RankCircuits.Cash.Proof.azl ℝ q3 q558)
                            let q595 := RankCircuits.Cash.Proof.node q216 q558
                            have q596 := @RankCircuits.Cash.Proof.right1 ℝ _ q216 q588 q334 q558 q595 q594 (@RankCircuits.Cash.Proof.aj ℝ q3 q216 q558)
                            have q597 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q596 (@RankCircuits.Cash.Proof.aj ℝ q3 q333 q595)
                            have q598 := @RankCircuits.Cash.Proof.aj ℝ q3 q304 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            let q599 := RankCircuits.Cash.Proof.node q304 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q600 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q598 (@RankCircuits.Cash.Proof.aj ℝ q3 q599 q577)
                            let q601 := RankCircuits.Cash.Proof.node q599 q577
                            have q602 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q601
                            have q603 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q600 q602
                            have q604 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q601)
                              (RankCircuits.Cash.Proof.node q333 q595)
                            have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q603 q597 q604
                            have q606 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q338 q592 q605
                            have q607 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q202 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                            have q608 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q239 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have q609 := @RankCircuits.Cash.Proof.both ℝ _ q209 q246 q360 q560 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q607 q608 q124
                            have q610 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                            have q611 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨246703561570420, 0, 17856⟩) (⟨0, 246703561570420, 17856⟩) rfl
                            have q612 := @RankCircuits.Cash.Proof.both ℝ _ q172 (RankCircuits.Cash.Proof.leaf ⟨246703561570420, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q304 (RankCircuits.Cash.Proof.leaf ⟨0, 246703561570420, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                              (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q610 q611 q124
                            have q613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q612 q609 q124
                            have q614 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 427504694996232486039, 44642499999⟩) (⟨427504694996232486039, 0, 44642499999⟩) rfl
                            have q615 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q614 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                            have q616 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q615 q613 (@RankCircuits.Cash.Proof.azr ℝ q3 q7)
                            have q617 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                            have q618 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q199 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                            have q619 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                            have q620 := @RankCircuits.Cash.Proof.both ℝ _ q210 q173 q326 q327 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q618 q619 q124
                            have q621 := @RankCircuits.Cash.Proof.both ℝ _ q247 q256 q301 q329 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q617 q620 q124
                            have q622 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q213 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have q623 := @RankCircuits.Cash.Proof.both ℝ _ q217 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q226) q216 q558 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q622 q228 q124
                            have q624 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q621 q623 q124
                            have q625 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q616 q624 (@RankCircuits.Cash.Proof.azr ℝ q3 q7)
                            have q628 := fun (q1 : ¬x none * U e ≤ F e) => have q107 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q106 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q118 := (fun
                              (q59 : RankCircuits.Cash.L.D q60 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q61 q108 q110 q115 _ _ 1 _ q59 (RankCircuits.Cash.L.refute _ _ q92) (RankCircuits.Cash.L.packD _ _ q107)
                              (@RankCircuits.Cash.L.topD ℝ q3 q116) (@Eq.refl Bool true) :); have q120 := (fun (q12 : RankCircuits.Cash.L.D q5 6) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ q4 _ _ _ _ _
                              (@RankCircuits.Cash.Proof.preR ℝ _ _ q4 _ q4 20 (@RankCircuits.Cash.Proof.epsR ℝ _ q4)) rfl) _ _ _ q12 (RankCircuits.Cash.L.refute _ _ q58) (RankCircuits.Cash.L.refute _ _ q118) rfl :); have q133 := (fun
                              (q2 : RankCircuits.Cash.L.D q7 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q9 q11 (@RankCircuits.Cash.Proof.azr ℝ q3 q7) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q120) q121 q131 q2 rfl :);
                              have q135 := (RankCircuits.Cash.L.negD _ _ _ q134 (RankCircuits.Cash.L.refute _ _ q133) :); have q136 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q6) RankCircuits.Cash.Proof.Kind.ge q135 :); have q147 := (@RankCircuits.Cash.L.weaken ℝ _ q60 1 3 rfl (RankCircuits.Cash.L.refute _ _ q118) :); have q153 := (fun
                              (q137 : RankCircuits.Cash.L.D q140 3) => RankCircuits.Cash.L.orClash _ _ _ _ q146 q147 (RankCircuits.Cash.L.negD _ _ _ q151 q137) :);
                              have q154 := (@RankCircuits.Cash.L.unpackD ℝ q3 q140 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q153) :); have q157 := (fun (q155 : RankCircuits.Cash.L.D q116 6) =>
                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q61 q108 q110 q115 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q3 q60) (RankCircuits.Cash.L.refute _ _ q92) (RankCircuits.Cash.L.packD _ _ q107) q155 rfl :);
                              have q158 := (@RankCircuits.Cash.L.unpackD ℝ q3 q116 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q157) :); have q159 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q154 q158
                              (@RankCircuits.Cash.Proof.both ℝ _ _ q139 q114 _ q7 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q7 _ q114 _ q7 q149 (@RankCircuits.Cash.Proof.azr ℝ q3 q7)) (@RankCircuits.Cash.Proof.aj ℝ _ q139 _)
                              (@RankCircuits.Cash.Proof.aj ℝ _ q7 _)) :); have q276 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q159 q264 q275 :);
                              have q626 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q276 q606 q625 :);
                              have q627 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q136 q626 q143 :); (RankCircuits.Cash.Proof.hfalse q627 :)
                            exact Classical.byContradiction q628))

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
