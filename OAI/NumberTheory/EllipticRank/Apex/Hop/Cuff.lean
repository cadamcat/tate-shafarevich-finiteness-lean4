-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.API
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Cuts
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Mass
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop

open MeasureTheory OAI.NumberTheory.RankCircuits.Momentum

variable {K : Sector ι} {v : Mom ι} {q c h : ℝ}

/-- Closed collar on a possibly shifted cone. Inputs will use no shift;
output shift ensures interior coverage. -/
def cuff (K : Sector ι) (v : Mom ι) (c h : ℝ) :=
  {p | p none ∈ Icc (c - c*h/2) (c + c*h/2)} ∩ {p | p-v ∈ K.cone}

lemma cuff_open :
    interior (cuff K v c h) =
      {p | p none ∈ Ioo (c - c*h/2) (c + c*h/2)} ∩ {p | p-v ∈ interior K.cone} := by
  rw [cuff,interior_inter]
  change interior ((fun p : Mom ι => p none) ⁻¹' _) ∩
      interior ((Homeomorph.subRight v) ⁻¹' K.cone) = _
  rw [← (isOpenMap_eval none).preimage_interior_eq_interior_preimage
    (continuous_apply none),interior_Icc,← Homeomorph.preimage_interior]
  rfl

lemma cuff_vert {p} (hp : p ∈ cuff K v c h) : |p none - c| ≤ c*h/2 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := p none - c
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 c) q6
   have q8 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps))
   have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (p none)) q7 q8
   have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q2|)) q10
   have q12 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps))
   have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 q11 q12
   have q15 := fun (q4 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q13 q4
   have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q20 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q17 q18 q19
   have q21 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps))
   have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q20) q11 q21
   have q24 := fun (q16 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q22 q16
   have q25 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
   have q27 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL c _ _ _ 1 q27) rfl
   have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 c) (@RankCircuits.Cash.Proof.normAtom ℝ q5 h) q28
   have q30 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q30 rfl
   have q32 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q31
   have q33 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre c 1 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps))
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q33 rfl
   have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q29 q32 q34
   have q36 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 (c * h) 2) q35
   have q37 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 c) q36 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q38 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (p none)) q18
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 q38 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q40 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 (@And.right _ _ (@And.left _ _ hp))
   have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre c 1 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q42 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre c 1
     (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)))
   have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q2|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q36 q41) q42
   have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 c) (RankCircuits.Cash.Proof.normNeg _ _ _ q36 q41) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre c 1 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q51 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q50 q6 q19
   have q52 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre c 1 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps)))
   have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (p none)) (RankCircuits.Cash.Proof.normNeg _ _ _ q49 q51) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q8 q52)
   have q54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q53 (@And.left _ _ (@And.left _ _ hp))
   have q57 := fun (q1 : ¬|q2| ≤ c * h / 2) => have q44 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q45 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q40 q44
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q47 := (fun
     (q26 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps))))) =>
     have q46 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 q45 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q20 q19) :);
     (RankCircuits.Cash.Proof.hfalse q46 :) :); have q48 := (Or.resolve_left (Or.imp q15 q24 (And.right (And.right q25))) q47 :); have q55 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q44 q54 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q56 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q55
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q19) q19) :);
     (RankCircuits.Cash.Proof.hfalse q56 :)
   exact Classical.byContradiction q57)

lemma cuff_cone (hv : v ∈ K.cone) {p} (hp : p ∈ cuff K v c h) :
    p ∈ K.cone := by simpa using Sector.add hp.2 hv

variable {γ : Type} {a : γ}

def spot (K : Sector ι) (v : Mom ι) (c h : ℝ) (a : γ) : Spot ι γ :=
  ⟨cuff K v c h, a,fun _ => 0,fun _ => 0⟩

lemma spot_good (hc : 0 < c) (hh : h ≤ 1) (hv : v ∈ K.cone) :
    (spot K v c h a).Good := by
  refine ⟨(K.cone_slice_compact (c+c*h/2)).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply _)).inter
      (K.cone_closed.preimage (continuous_id'.sub continuous_const)))
    (fun p hp => ⟨cuff_cone hv hp,hp.1.2⟩),?_,continuous_const,continuous_const⟩
  have lo : 0 < c-c*h/2 := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q5 := fun (q1 : ¬0 < c - c * h / 2) => have q3 : ((c - c * h / 2) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                 (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr hc)) (sub_nonneg.mpr hh)) + 2 * q3 + hc : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q5)
  change Cell (interior (cuff K v c h))
  rw [cuff_open]
  apply Cell.inside
  · exact (Cell.away lo).cut (coord none) (c+c*h/2)
      (fun (e : c-c*h/2 < 0) => False.elim (lo.asymm e))
  · exact fun hp => False.elim (lo.asymm hp.1)

lemma angular_interior (K : Sector ι) :
    angular ι (interior (K : Set (Slope ι))) = ENNReal.ofReal K.mass := by
  rw [Sector.mass,ofReal_measureReal (measure_ne_top _ _)]
  exact measure_interior_of_null_frontier (angular_frontier K.convex)

/-- Rate available from collar by polar integration. -/
lemma spot_offers {b : ℝ} (hc : 0 < c) (h0 : 0 < h) (hh : h ≤ q)
    (hq : q ≤ 1/10) (hb : b ≤ (1-4*q)*h/c*K.mass) :
    (spot K 0 c h a).Offers b := by
  let L := Ioo (c-c*h/2) (c+c*h/2)
  let D := interior (cuff K 0 c h)
  have mD : MeasurableSet D := isOpen_interior.measurableSet
  have pos {r} (hr : r ∈ L) : 0 < r := by (set_option backward.isDefEq.respectTransparency false in
                                           have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have qq10 := fun (qq1 : ¬0 < r) => have qq2 : (r : ℝ) ≤ 0 := ((not_lt.mp qq1) :); have qq4 : ((c - c * h / 2) : ℝ) < r := ((And.left hr) :); have qq5 : (r : ℝ) ≤ 0 := ((not_lt.mp qq1) :);
                                             have qq6 : ((c - c * h / 2) : ℝ) < r := ((And.left hr) :); have qq7 : (r : ℝ) ≤ 0 := ((not_lt.mp qq1) :); have qq8 : ((c - c * h / 2) : ℝ) < r := ((And.left hr) :);
                                             (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr hc) (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hq)) (mul_pos
                                                                (by norm_num : (0 : ℝ) < 6) (sub_pos.mpr h0))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sub_nonneg.mpr hh))) (sub_pos.mpr h0))) + 14 * qq2 + 14 * qq4 + 4 * (mul_pos
                                                                (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr qq5)) (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr qq6)))
                                                                (sub_pos.mpr h0)) + 8 * (mul_nonneg (le_of_lt (sub_pos.mpr hc)) (sub_nonneg.mpr hh)) + 4 * (mul_nonneg (le_of_lt (add_pos_of_nonneg_of_pos (mul_nonneg
                                                                (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr qq7)) (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr qq8)))) (sub_nonneg.mpr hh)) + 14 * hc : (0 : ℝ) < 0) :)
                                           exact Classical.byContradiction qq10)
  change _ < Λ (Space ι) (mom ι ⁻¹' D)
  rw [← lintegral_indicator_one (mD.preimage (mom ι).continuous.measurable)]
  change _ < ∫⁻ p, D.indicator (fun _ => 1) (mom ι p) ∂Λ (Space ι)
  rw [lambda_polar (by fun_prop) (by
    intro p hp
    exact indicator_of_notMem (fun hD => hp.not_gt
      (pos (by rw [show D = _ from cuff_open] at hD; exact hD.1))) _)]
  let i := ENNReal.ofReal (((c+c*h/2)^2)⁻¹)
  refine lt_of_lt_of_le (b := ∫⁻ _ in L, ∫⁻ _ in interior
    (K : Set (Slope ι)), i ∂angular ι) ?_ ?_
  · rw [setLIntegral_const,setLIntegral_const,angular_interior,
      Real.volume_Ioo,show c+c*h/2-(c-c*h/2) = c*h by ring]
    unfold i
    have := K.mass_pos
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    apply lt_of_le_of_lt hb
    rw [show c+c*h/2 = c * (1+h/2) by ring]
    field_simp
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq7 := fun (qq1 : (¬(1 - 4 * q) * (2 + h) ^ 2 < 2 ^ 2 :)) => have qq4 : (((2 ^ 2 : ℝ) :) : ℝ) ≤ ((1 - 4 * q) * (2 + h) ^ 2 :) := ((not_lt.mp qq1) :);
       have qq5 : (((2 ^ 2 : ℝ) :) : ℝ) ≤ ((1 - 4 * q) * (2 + h) ^ 2 :) := ((not_lt.mp qq1) :);
       (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hq)) (mul_pos (by norm_num : (0 : ℝ) < 6) (sub_pos.mpr h0))) (mul_nonneg
                          (by norm_num : (0 : ℝ) ≤ 6) (sub_nonneg.mpr hh))) (sub_pos.mpr h0)) + 4 * qq4 + 15 * h0 + 8 * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10)
                          (sub_nonneg.mpr hq)) (mul_pos (by norm_num : (0 : ℝ) < (21 / 2)) (sub_pos.mpr h0))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hh)))) (sub_nonneg.mpr hh)) + 32 * (mul_pos (add_pos_of_pos_of_nonneg
                          (sub_pos.mpr h0) (sub_nonneg.mpr hh)) (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 4)) (sub_nonneg.mpr qq5)) (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg
                          (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hq)) (mul_pos (by norm_num : (0 : ℝ) < 14) (sub_pos.mpr h0))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) (sub_nonneg.mpr hh))) (mul_pos (add_pos_of_pos_of_nonneg
                          (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hq)) (mul_pos (by norm_num : (0 : ℝ) < (21 / 2)) (sub_pos.mpr h0))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hh)))
                          (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hq)) (mul_pos (by norm_num : (0 : ℝ) < (21 / 2)) (sub_pos.mpr h0))) (mul_nonneg
                          (by norm_num : (0 : ℝ) ≤ 10) (sub_nonneg.mpr hh))))))) + 24 * hh : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq7)
  · refine le_trans ?_ (lintegral_mono_set (show L ⊆ Ioi 0 from fun _ => pos))
    refine setLIntegral_mono' measurableSet_Ioo fun r hr =>
      le_trans ?_ (setLIntegral_le_lintegral (interior (K : Set (Slope ι))) _)
    refine setLIntegral_mono' isOpen_interior.measurableSet fun x hx => ?_
    have hx' : r • dir x ∈ D := by
      unfold D
      rw [cuff_open]
      refine ⟨?_,?_⟩
      · simpa [L] using hr
      · simpa using Sector.smul_interior (pos hr) (by simpa using hx :
          dir x ∈ interior K.cone)
    rw [indicator_of_mem hx',mul_one]
    exact ENNReal.ofReal_le_ofReal (by (set_option backward.isDefEq.respectTransparency false in
                                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let qq3 := (c + c * h / 2) ^ 2
                                        let qq4 := qq3⁻¹
                                        let qq5 := r ^ 2
                                        let qq6 := qq5⁻¹
                                        let qq7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        have qq8 := @RankCircuits.Cash.Rules.div_rule ℝ qq7 (c * h) 2
                                        let qq9 := RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps
                                        have qq10 := RankCircuits.Cash.Proof.preL c _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq9)
                                        have qq11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq10 rfl
                                        have qq12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 c) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 h) qq11
                                        have qq13 := @RankCircuits.Cash.Proof.epsL ℝ qq7 RankCircuits.Cash.Proof.eps
                                        have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq13 rfl
                                        have qq15 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq7 2) qq14
                                        let qq16 := RankCircuits.Cash.Proof.pre c 1 qq9
                                        have qq17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq16) rfl
                                        have qq18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq12 qq15 qq17
                                        have qq19 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 c) (Eq.trans qq8 qq18) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        have qq20 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre r 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 r) qq20
                                        have qq22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq19 qq21 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                        have qq23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq22 (@And.right _ _ hr)
                                        have qq24 := @RankCircuits.Cash.Proof.azl ℝ qq7 RankCircuits.Cash.Proof.z
                                        have qq25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq7) qq24
                                        have qq26 := @RankCircuits.Cash.Proof.azr ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre r 1 RankCircuits.Cash.Proof.eps))
                                        have qq27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 r) qq25 qq26
                                        have qq28 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq27 (pos hr)
                                        have qq29 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq28 qq23 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ qq20 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                          (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                        have qq30 := RankCircuits.Cash.Proof.preB c _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq9)
                                        have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq30 rfl
                                        have qq32 := @RankCircuits.Cash.Proof.epsL ℝ qq7 (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps)
                                        have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL r _ _ _ 1 qq32) rfl
                                        have qq34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq31 qq33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                        have qq35 := RankCircuits.Cash.Proof.preB c _ _ _ 1 1 (RankCircuits.Cash.Proof.preB h _ _ _ 1 1 qq13)
                                        have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) qq35 rfl
                                        have qq37 := RankCircuits.Cash.Proof.preL r _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq16)
                                        have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq37 rfl
                                        have qq39 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq36 qq38 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                        have qq40 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq34 qq39 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                        have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB c _ _ _ 1 1 qq13) rfl
                                        have qq42 := RankCircuits.Cash.Proof.preB c _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq9)
                                        have qq43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq42 rfl
                                        have qq44 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq41 qq43 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        let qq45 := RankCircuits.Cash.Proof.pre c 2 RankCircuits.Cash.Proof.eps
                                        let qq46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq45
                                        let qq47 := RankCircuits.Cash.Proof.pre r 1 qq16
                                        let qq48 := RankCircuits.Cash.Proof.pre c 2 (RankCircuits.Cash.Proof.pre h 2 RankCircuits.Cash.Proof.eps)
                                        let qq49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ qq48
                                        let qq50 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq47) qq49
                                        let qq51 := RankCircuits.Cash.Proof.pre c 2 qq9
                                        have qq52 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq51 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                        let qq53 := RankCircuits.Cash.Proof.pre r 1 (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps)
                                        let qq54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq51
                                        have qq55 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) qq54
                                        have qq56 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq52 qq55
                                        have qq57 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq46 qq50) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) qq54)
                                        have qq58 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq46 qq50) qq56 qq57
                                        have qq59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq44 qq40 qq58
                                        have qq60 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq23 qq29 qq59
                                        have qq61 := @RankCircuits.Cash.Proof.epsR ℝ qq7 (RankCircuits.Cash.Proof.pre c 1 RankCircuits.Cash.Proof.eps)
                                        have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR r _ _ _ 1 qq61) rfl
                                        have qq63 := RankCircuits.Cash.Proof.preR r _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq16)
                                        have qq64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq63 rfl
                                        have qq65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB r _ _ _ 1 1 qq13) rfl
                                        have qq66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq64 qq65 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        let qq67 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre r 2 RankCircuits.Cash.Proof.eps)
                                        have qq68 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq53) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq47) qq67)
                                        have qq69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq62 qq66 qq68
                                        have qq70 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq23 qq28 qq69
                                        have qq71 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq47 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                        let qq72 := RankCircuits.Cash.Proof.node qq49 qq67
                                        have qq73 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq71 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq49 qq67) (@RankCircuits.Cash.Proof.azl ℝ qq7 qq72)
                                        have qq74 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq73 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq46 qq72)
                                        have qq75 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq76 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) qq54 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq53) RankCircuits.Cash.Proof.z qq54 qq75
                                          (@RankCircuits.Cash.Proof.azl ℝ qq7 qq54)
                                        have qq77 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq46 qq72) qq54
                                        have qq78 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq74 qq76 qq77
                                        have qq79 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq60 qq70 qq78
                                        have qq81 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq7) qq24
                                        have qq82 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 r)
                                        have qq83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB r _ _ _ 1 1 qq13) rfl
                                        have qq84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq82 qq83
                                        have qq85 := RankCircuits.Cash.Proof.invOther _ _ _ _ qq84 qq84 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq6)
                                        let qq86 := RankCircuits.Cash.Proof.pre qq6 1 RankCircuits.Cash.Proof.eps
                                        have qq87 := @RankCircuits.Cash.Proof.azr ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq86)
                                        have qq88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq85 qq81 qq87
                                        have qq90 := fun (qq80 : 0 < qq5⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq88 qq80
                                        have qq92 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre r 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq93 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq7) (RankCircuits.Cash.Proof.normNeg _ _ _ qq84 qq92) (@RankCircuits.Cash.Proof.azl ℝ qq7 qq67)
                                        have qq95 := fun (qq91 : qq5 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq93 qq91
                                        have qq96 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq7 qq5)
                                        have qq98 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq28 qq28 qq83
                                        have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 (RankCircuits.Cash.Proof.pre r 2 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq101 := fun (qq97 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq67) => have qq100 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq97 qq98 qq99 :);
                                          (RankCircuits.Cash.Proof.hfalse qq100 :)
                                        have qq102 := Or.resolve_right (Or.imp qq90 qq95 (And.left (And.right qq96))) qq101
                                        have qq103 := RankCircuits.Cash.Proof.preR qq6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq48)
                                        have qq104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) qq103 rfl
                                        have qq105 := RankCircuits.Cash.Proof.preL r _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq86)
                                        have qq106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq105 rfl
                                        let qq107 := RankCircuits.Cash.Proof.pre qq6 1 qq48
                                        let qq108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ qq107
                                        let qq109 := RankCircuits.Cash.Proof.pre r 2 qq86
                                        let qq110 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq109
                                        have qq111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq104 qq106 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq108 qq110)
                                        have qq112 := RankCircuits.Cash.Proof.preR qq6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq45)
                                        have qq113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq112 rfl
                                        let qq114 := RankCircuits.Cash.Proof.pre qq6 1 qq45
                                        let qq115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq114
                                        let qq116 := RankCircuits.Cash.Proof.node qq110 qq108
                                        have qq117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq113 qq111 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq115 qq116)
                                        have qq118 := RankCircuits.Cash.Proof.preR qq6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq51)
                                        have qq119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq118 rfl
                                        let qq120 := RankCircuits.Cash.Proof.pre qq6 1 qq51
                                        have qq121 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq116 qq115) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq120)
                                        have qq122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq117 qq119 qq121
                                        have qq123 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq79 qq102 qq122
                                        have qq126 := fun (qq124 : qq5 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq93 qq124
                                        have qq128 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq110
                                        have qq129 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq105 rfl
                                        let qq131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq109
                                        have qq132 := @RankCircuits.Cash.Proof.normMul ℝ _ qq5 (qq5⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre r 2 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                          ⟨1, 0, 0⟩ qq86) qq131 qq84 qq85 qq130
                                        have qq133 := RankCircuits.Cash.Proof.normNeg _ _ _ qq132 qq129
                                        have qq134 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq7) qq133 qq128
                                        have qq136 := fun (qq127 : qq5 * qq5⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq134 qq127
                                        have qq137 := Or.imp qq126 qq136 (And.right (And.right (And.right qq96)))
                                        have qq140 := fun (qq138 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq67) =>
                                          have qq139 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq138 qq98 qq99 :); (RankCircuits.Cash.Proof.hfalse qq139 :)
                                        have qq141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq13 rfl
                                        have qq142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq109) (@Eq.refl Bool true)
                                        have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq131
                                        have qq144 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq110 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                          (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq131 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq131) qq141 qq142 qq143
                                        have qq145 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq137 qq140) qq144
                                        have qq146 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq147 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq6) qq146
                                        let qq148 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
                                        have qq149 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq148) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq86)
                                        have qq150 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) qq147 qq149
                                        have qq152 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq29 qq29 (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ _ _ qq44
                                          (@RankCircuits.Cash.Proof.mulR ℝ _ _ _ _ _ qq49 _ qq31 qq36 (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq49)) (@RankCircuits.Cash.Proof.both ℝ _ qq46 _ qq49 _ _ qq54 _
                                          (@RankCircuits.Cash.Proof.aj ℝ _ qq46 qq49) qq52 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq54)))
                                        have qq153 := RankCircuits.Cash.Proof.preL qq6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq45)
                                        have qq154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq153 rfl
                                        have qq155 := RankCircuits.Cash.Proof.preL qq6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq48)
                                        have qq156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) qq155 rfl
                                        let qq157 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq114
                                        let qq158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ qq107
                                        have qq159 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq154 qq156 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq157 qq158)
                                        have qq160 := RankCircuits.Cash.Proof.preL qq6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq51)
                                        have qq161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq160 rfl
                                        let qq162 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq120
                                        have qq163 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq158 qq157) qq162
                                        have qq164 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq159 qq161 qq163
                                        have qq165 := @RankCircuits.Cash.Proof.preR ℝ _ h qq148 RankCircuits.Cash.Proof.eps qq148 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq148)
                                        have qq166 := @RankCircuits.Cash.Proof.preR ℝ _ c qq148 (RankCircuits.Cash.Proof.pre h 2 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre h 2 qq148) 2 qq165
                                        have qq167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) qq166 (@Eq.refl Bool true)
                                        have qq168 := RankCircuits.Cash.Proof.preR c _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq148)
                                        have qq169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq168 rfl
                                        let qq170 := RankCircuits.Cash.Proof.pre c 2 qq148
                                        let qq171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq170
                                        let qq172 := RankCircuits.Cash.Proof.pre c 2 (RankCircuits.Cash.Proof.pre h 2 qq148)
                                        let qq173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ qq172
                                        have qq174 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq169 qq167 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq171 qq173)
                                        have qq175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ c qq148 qq9 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ h qq148 _ qq148 1
                                          (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq148))) rfl
                                        let qq176 := RankCircuits.Cash.Proof.pre c 2 (RankCircuits.Cash.Proof.pre h 1 qq148)
                                        let qq177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq176
                                        have qq178 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.node qq173 qq171) qq177
                                        have qq179 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq174 qq175 qq178
                                        have qq180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq164 qq179 (@RankCircuits.Cash.Proof.both ℝ _ _ qq162 qq177 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ qq158 qq157 qq177 _ _
                                          (@RankCircuits.Cash.Proof.ajs ℝ _ qq157 qq177) (@RankCircuits.Cash.Proof.aj ℝ _ qq158 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ qq173 qq171 qq162 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq162 qq173)
                                          (@RankCircuits.Cash.Proof.aj ℝ _ _ qq171)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                        let qq182 := RankCircuits.Cash.Proof.node qq131 qq158
                                        have qq183 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq182
                                        have qq184 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq131 qq158) qq183
                                        let qq185 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq182
                                        let qq186 := RankCircuits.Cash.Proof.node qq177 qq157
                                        have qq187 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq184 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq185 qq186)
                                        have qq188 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq185 qq186) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq162 qq173) qq171)
                                        have qq189 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq187 qq188
                                        have qq192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ qq19) (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ _ _ qq44
                                          (@RankCircuits.Cash.Proof.mulR ℝ _ _ _ _ _ qq49 _ qq31 qq36 (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq49)) (@RankCircuits.Cash.Proof.both ℝ _ qq46 _ qq49 _ _ qq54 _
                                          (@RankCircuits.Cash.Proof.aj ℝ _ qq46 qq49) qq52 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq54)))
                                        have qq193 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq194 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq195 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq48 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                        have qq196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq194 qq195 qq24
                                        have qq197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq196 qq193 qq24
                                        have qq198 := RankCircuits.Cash.Proof.normNeg _ _ _ qq192 qq197
                                        have qq199 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq7) qq198 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                        have qq201 := fun (qq191 : qq3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq199 qq191
                                        have qq203 := RankCircuits.Cash.Proof.preL c _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq148)
                                        have qq204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq203 rfl
                                        have qq205 := @RankCircuits.Cash.Proof.preL ℝ _ h RankCircuits.Cash.Proof.eps qq148 qq148 2 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq148)
                                        have qq206 := @RankCircuits.Cash.Proof.preL ℝ _ c (RankCircuits.Cash.Proof.pre h 2 RankCircuits.Cash.Proof.eps) qq148 (RankCircuits.Cash.Proof.pre h 2 qq148) 2 qq205
                                        have qq207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) qq206 (@Eq.refl Bool true)
                                        have qq208 := @RankCircuits.Cash.Proof.mulL ℝ _ qq46 qq49 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq148) qq171 qq173 (RankCircuits.Cash.Proof.node qq173 qq171) qq204 qq207
                                          (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq171 qq173)
                                        have qq209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ c qq9 qq148 _ 2 (@RankCircuits.Cash.Proof.preL ℝ _ h _ qq148 qq148 1
                                          (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq148))) rfl
                                        have qq210 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.node qq46 qq49) qq54 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq148) (RankCircuits.Cash.Proof.node qq173 qq171) qq177
                                          (RankCircuits.Cash.Proof.node qq177 (RankCircuits.Cash.Proof.node qq173 qq171)) qq208 qq209 qq178
                                        have qq211 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq192 (@RankCircuits.Cash.Proof.invOther ℝ _ qq3 qq3 _ _ qq192 qq192 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4)) qq210
                                        have qq212 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq213 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq172 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                        have qq214 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq170 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq215 := @RankCircuits.Cash.Proof.both ℝ _ qq173 qq171 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ qq172) (RankCircuits.Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq170) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq213 qq214 qq24
                                        have qq216 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq212 qq215 qq24
                                        have qq217 := RankCircuits.Cash.Proof.normNeg _ _ _ qq211 qq216
                                        have qq218 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq7) qq217 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                        have qq220 := fun (qq202 : qq3 * qq3⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq218 qq202
                                        have qq221 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq7 qq3)
                                        have qq222 := Or.imp qq201 qq220 (And.right (And.right (And.right qq221)))
                                        have qq225 := fun (qq223 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq45)
                                          (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ qq48)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq51))) => have qq224 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq223 qq152
                                          (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq54 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq46 qq49 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq45 _ _ (@Eq.refl Bool true))
                                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq48 _ _ (@Eq.refl Bool true)) qq24) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq51 _ _ (@Eq.refl Bool true)) qq24) :); (RankCircuits.Cash.Proof.hfalse qq224 :)
                                        have qq226 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq227 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq182 (RankCircuits.Cash.Proof.leaf
                                          ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq182 qq226 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq182)
                                        have qq228 := @RankCircuits.Cash.Proof.left0 ℝ _ qq177 qq157 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq176) RankCircuits.Cash.Proof.z qq157 qq212 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq157)
                                        have qq229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq227 qq228 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq182 qq157)
                                        have qq230 := @RankCircuits.Cash.Proof.left1 ℝ _ qq162 qq173 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ qq172) RankCircuits.Cash.Proof.z qq162 qq213 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq162)
                                        have qq231 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq230 qq214 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq162)
                                        have qq232 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq182 qq157) qq162
                                        have qq233 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq229 qq231 qq232
                                        have qq235 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq236 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq107 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                        have qq237 := @RankCircuits.Cash.Proof.both ℝ _ qq110 qq108 qq131 qq158 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq235 qq236 qq24
                                        have qq238 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq239 := @RankCircuits.Cash.Proof.both ℝ _ qq116 qq115 qq182 qq157 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq237 qq238 qq24
                                        have qq240 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq241 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq116 qq115) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq120)
                                          (RankCircuits.Cash.Proof.node qq182 qq157) qq162 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq239 qq240 qq24
                                        have qq243 := fun (qq1 : ¬qq4 ≤ qq6) => have qq151 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq150 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                                          have qq181 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq151 qq152 qq180 :);
                                          have qq190 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq145 qq181 qq189 :); have qq234 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq190
                                          (Or.resolve_left qq222 qq225) qq233 :); have qq242 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq123 qq234 qq241 :);
                                          (RankCircuits.Cash.Proof.hfalse qq242 :)
                                        exact Classical.byContradiction qq243))

end Hop
end OAI.NumberTheory.EllipticRank.Apex
