-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth


open Param Gauge.Ramp
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace Budget

lemma core_actSlot (q : ℚ) : CoreStamp (actSlot q) :=
  ⟨rfl, by rw [actSlot_ell]; norm_num⟩

lemma mark_diff_bound (u : Param) (N : ℕ) {x y : ℝ} (h : x ≤ y) :
    ((mark u N y).val : ℝ) - (mark u N x).val ≤ N * u.L * (y - x) + 1 := by
  have hL := u.L_pos
  set d := (N : ℝ) * u.L * (y - x)
  have hd : 0 ≤ d := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hh : (mark u N y).val ≤ (mark u N x).val + ⌈d⌉₊ := by
    unfold mark
    dsimp only
    rw [← min_add_add_right]
    refine min_le_min (by omega) ?_
    exact Nat.ceil_le.mpr (by
      push_cast
      linarith [Nat.le_ceil (N * u.L * x), Nat.le_ceil d])
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hh'
  linarith [Nat.ceil_lt_add_one hd]

section column

variable (u : Param) (q : ℚ) (N : ℕ) [NeZero N] (x : ℝ) (J n : ℕ)

def col (j : Fin J) : ℕ :=
  ⌈n * scale q * ((request u N x (bucketStd N J j)).val / (N : ℝ))⌉₊

lemma elim_thinner (i : Fin (N+1)) :
    (thinner q N i).elim 0 (fun s ↦ s.m n) =
      ⌈n * scale q * (i.val / (N : ℝ))⌉₊ := by
  unfold thinner
  split
  · simp [Stamp.m, thinSlot, mul_assoc]
  · rename_i h
    simp [show i.val = 0 by omega]

lemma col_mono : Monotone (col u q N x J n) := by
  intro i j hij
  unfold col
  apply Nat.ceil_mono
  have hr : request u N x (bucketStd N J i) ≤ request u N x (bucketStd N J j) :=
    monotone_mark _ _ (sub_le_sub_left
      (tilt_strictAnti.antitone (bucketStd_mono hij)) _)
  have := scale_pos q
  gcongr
  exact hr

lemma col_edge (hN : 4 ≤ N) (hx : -(4*C0) < x)
    (j : Fin J) (hj : J ≤ 2 * j.val) : col u q N x J n j = (actSlot q).m n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hJ : (0 : ℝ) < J := by exact_mod_cast Fin.pos j
  have hr : -(r0 * j.val / (J : ℝ)) ≤ -(r0/2) := by
    have hj' : (J : ℝ) ≤ 2 * j.val := by exact_mod_cast hj
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hJ]
    unfold r0 C0
    linarith
  have hN'' : r0 / (N : ℝ) ≤ r0/4 :=
    div_le_div_of_nonneg_left (by unfold r0 C0; norm_num) (by norm_num) (by exact_mod_cast hN)
  have ht : 1 ≤ x - tilt N (bucketStd N J j) := by
    linarith [(bucketStd_tilt_bounds N j).2, show 4*C0 + 1 ≤ r0/4 by (set_option backward.isDefEq.respectTransparency false in
                                                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                      have qq3 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1
                                                                        (HeckeWeil.Money.NormLemma.qp 400000000000000000000 0) + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 1599999999999999999999 0)))
                                                                        (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 400000000000000000000 0) + HeckeWeil.Money.scale 2
                                                                        (HeckeWeil.Money.NormLemma.qp 1599999999999999999999 0))) (HeckeWeil.Money.NormLemma.qp 1599999999999999999999 0) (@HeckeWeil.Money.payRight 1 _ _ _ _
                                                                        (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                                      have qq4 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.qVal 1599999999999999999999 0)
                                                                      have qq5 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 1600000000000000000000 _ _ _ (@HeckeWeil.Money.payLeft 1600000000000000000000 _ _ _ _
                                                                        (@HeckeWeil.Money.payLeaf 0 1600000000000000000000 _))) qq3 qq4
                                                                      have qq6 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 0
                                                                        (HeckeWeil.Money.NormLemma.qp 400000000000000000000 0) + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 1599999999999999999999 0)))
                                                                        (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 400000000000000000000 0) + HeckeWeil.Money.scale 2
                                                                        (HeckeWeil.Money.NormLemma.qp 1599999999999999999999 0))) (HeckeWeil.Money.NormLemma.qp 400000000000000000000 0) (@HeckeWeil.Money.payRight 1 _ _ _ _
                                                                        (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                                      have qq7 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.qVal 400000000000000000000 0)
                                                                      have qq8 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq6 (@HeckeWeil.Money.payScale 1 400000000000000000001 _ _ _ (@HeckeWeil.Money.payLeft 400000000000000000001 _ _ _ _
                                                                        (@HeckeWeil.Money.payLeaf 0 400000000000000000001 _))) qq7
                                                                      have qq9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                      have qq10 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                                      have qq11 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                                      have qq12 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                                      have qq13 := HeckeWeil.Money.NormLemma.tr _ _ _ qq10 (HeckeWeil.Money.NormLemma.tr _ _ _ qq11 qq12)
                                                                      have qq14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq13
                                                                      have qq15 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq14
                                                                      have qq16 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                      have qq17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq15 qq16)
                                                                      have qq18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) qq17
                                                                      have qq19 := HeckeWeil.Money.NormLemma.qp_mul 3 0 99999999999999999999 0 399999999999999999999 0 rfl
                                                                      have qq20 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq18 qq19) (HeckeWeil.Money.NormLemma.rr 1)
                                                                      have qq21 := HeckeWeil.Money.NormLemma.qp_add 399999999999999999999 0 0 0 400000000000000000000 0 rfl
                                                                      have qq22 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                                      have qq23 := HeckeWeil.Money.NormLemma.tr _ _ _ qq22 (HeckeWeil.Money.NormLemma.qp_inv 3 0)
                                                                      have qq24 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                        (@HeckeWeil.Money.NormLemma.qp_nat 63) qq17) (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl)) qq23
                                                                      have qq25 := HeckeWeil.Money.NormLemma.qp_mul 6399999999999999999999 0 0 3 1599999999999999999999 0 rfl
                                                                      have qq26 := HeckeWeil.Money.NormLemma.tr _ (64 * OfScientific.ofScientific 1 false 20 * 4⁻¹) _ (HeckeWeil.Money.Translate.rdiv r0 4)
                                                                        (HeckeWeil.Money.NormLemma.tr _ _ _ qq24 qq25)
                                                                      have qq27 := HeckeWeil.Money.Translate.r_le (4 * C0 + 1) _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq20 qq21) qq26
                                                                      have qq29 := HeckeWeil.Money.payLeaf 1 1 (HeckeWeil.Money.NormLemma.qp 1599999999999999999999 0)
                                                                      have qq30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 400000000000000000000 0)) _ qq29
                                                                      have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1600000000000000000000 1) _ qq30
                                                                      have qq32 := HeckeWeil.Money.payLeaf 0 1 (HeckeWeil.Money.NormLemma.qp 400000000000000000000 0)
                                                                      have qq33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 1599999999999999999999 0)) _ qq32
                                                                      have qq34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1600000000000000000000 1) _ qq33
                                                                      have qq37 := fun (qq1 : ¬4 * C0 + 1 ≤ r0 / 4) => have qq28 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq27 qq1) :);
                                                                        have qq35 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 1199999999999999999998 _ _ _ _ _ (@HeckeWeil.Money.payZero 1199999999999999999999 _)
                                                                        (@HeckeWeil.Money.payLeft 1199999999999999999999 _ _ _ _ (@HeckeWeil.Money.payLeaf 400000000000000000001 1199999999999999999999 _)) HeckeWeil.Money.DB.onePos)
                                                                        (HeckeWeil.Money.payLt _ _ _ _ _ _ qq31 qq34 qq28) :); have qq36 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq5 qq8) qq35 :);
                                                                        (HeckeWeil.Money.crash _ qq36 :)
                                                                      exact Classical.byContradiction qq37)]
  have hc : (request u N x (bucketStd N J j)).val = N := by
    unfold request mark
    refine min_eq_left ?_
    rw [← Nat.cast_le (α := ℝ)]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [mul_assoc]
    exact le_mul_of_one_le_right hN'.le (one_le_mul_of_one_le_of_one_le (by (set_option backward.isDefEq.respectTransparency false in
                                                                             let qq2 : ℝ := Nat.cast u.t
                                                                             let qq3 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq2
                                                                             let qq4 := Real.log (Nat.cast (r u))
                                                                             have qq5 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have qq11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                               (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                             have qq15 := fun (qq6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                               (qq7 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                               have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                                               (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                                               (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq6 :); have qq10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                                               (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                                               (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq7 :); have qq14 := (fun (qq8 : HeckeWeil.Money.scale 4 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                                                               (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq11 qq8 :); have qq13 := (HeckeWeil.Money.stepTT _ _ _ qq9
                                                                               (HeckeWeil.Money.stepTT _ _ _ qq10 qq12) :); (HeckeWeil.Money.crash _ qq13 :) :); (HeckeWeil.Money.refuteLt _ _ qq14 :)
                                                                             have qq16 := HeckeWeil.Money.protectCut _ qq15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                             have qq17 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                               (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16
                                                                             have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                             have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                               (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                             have qq20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq19
                                                                             have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ qq20 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                             have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq21
                                                                             have qq23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq22) (HeckeWeil.Money.NormLemma.rr qq2)
                                                                             have qq24 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ qq23 (t_big u))
                                                                             let qq26 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq2)
                                                                             have qq29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq26) _ (HeckeWeil.Money.payLeaf 0 1 qq3)
                                                                             have qq30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq29
                                                                             have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq3) _ (HeckeWeil.Money.payLeaf 1 1 qq26)
                                                                             have qq32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq31
                                                                             have qq37 := fun (qq25 : qq26 = qq3) (qq27 : qq26 ≤ qq4) => have qq33 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq30 qq32 (HeckeWeil.Money.flipEq _ _ qq25) :);
                                                                               have qq36 := (fun (qq28 : qq4 < qq3) => have qq34 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq26 qq4 qq32
                                                                               (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq27) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq3 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                                               (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq30 qq28) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq33 qq34) :) :); (HeckeWeil.Money.refuteLt _ _ qq36 :)
                                                                             have qq38 := HeckeWeil.Money.NormLemma.ticomm qq2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have qq39 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                             have qq40 := HeckeWeil.Money.DB.rpPos _ qq2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                             have qq41 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq2)
                                                                             have qq42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq41
                                                                             have qq43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq42
                                                                             have qq44 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq43
                                                                             have qq45 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq44 (r_eq u))
                                                                             have qq46 := HeckeWeil.Money.protectCut _ qq37 (HeckeWeil.Money.DB.rpLog _ _ _ qq38 qq39) (HeckeWeil.Money.DB.logPosLe _ _ qq40 qq45)
                                                                             have qq47 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq3) _ _ _ (HeckeWeil.Money.Bridge.right qq4)
                                                                               (HeckeWeil.Money.DB.mulPP _ _ qq17 qq24) qq46
                                                                             let qq49 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                                                             have qq53 := fun (qq48 : qq49 ≤ 0) => have qq52 := (fun (qq50 : 0 < qq4) => have qq51 := (HeckeWeil.Money.DB.Same.pos
                                                                               (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq50 :); (HeckeWeil.Money.absurdLt _ _ qq51 qq48 :) :); (HeckeWeil.Money.refuteLt _ _ qq52 :)
                                                                             let qq55 := HeckeWeil.Money.scale 1 qq49
                                                                             let qq56 := HeckeWeil.Money.scale 100 qq4
                                                                             let qq62 := Real.log qq2
                                                                             have qq74 := HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                             have qq75 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq74
                                                                             let qq76 := Real.log qq4
                                                                             let qq77 := Real.log qq49
                                                                             let qq78 := HeckeWeil.Money.scale 40960000 qq77
                                                                             let qq79 := HeckeWeil.Money.scale 40960000 qq76 + qq78
                                                                             let qq80 := HeckeWeil.Money.scale 81920000 (Real.log 1) + qq79
                                                                             let qq81 := Real.log qq3
                                                                             let qq82 := HeckeWeil.Money.scale 40960000 qq81
                                                                             let qq83 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq82
                                                                             let qq84 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq83
                                                                             let qq85 := HeckeWeil.Money.scale 40960000 qq62
                                                                             let qq86 := qq85 + HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                             let qq87 := qq84 + qq86
                                                                             have qq88 := HeckeWeil.Money.payLeft _ _ _ qq87 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq75)
                                                                             let qq89 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq80
                                                                             let qq90 := qq89 + qq87
                                                                             let qq91 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq80
                                                                             have qq92 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq90
                                                                               (qq91 + qq87) 1 qq88
                                                                             have qq93 := HeckeWeil.Money.payLeaf 40960000 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                             have qq94 := HeckeWeil.Money.payLeft _ _ _
                                                                               (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq93
                                                                             have qq95 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ qq94
                                                                             have qq96 := HeckeWeil.Money.payLeft _ _ _ qq87 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq95)
                                                                             have qq97 := HeckeWeil.Money.payScale 40960000 1 qq90
                                                                               (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 81920000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq80 + qq87)
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq96
                                                                             have qq99 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                             have qq100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ qq85 _ qq99)
                                                                             have qq101 := HeckeWeil.Money.payRight _ _ _ qq89 _ (HeckeWeil.Money.payRight _ _ _ qq84 _ qq100)
                                                                             have qq103 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
                                                                             have qq104 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq79 _ qq103)
                                                                             let qq105 := qq85 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                             have qq106 := HeckeWeil.Money.payLeft _ _ _ (qq84 + (qq105 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq104
                                                                             have qq109 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                             have qq110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq109
                                                                             have qq111 := HeckeWeil.Money.payRight _ _ _ qq84 _ (HeckeWeil.Money.payRight _ _ _ qq105 _ qq110)
                                                                             let qq112 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + qq79)
                                                                             let qq113 := qq105 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                             have qq114 := HeckeWeil.Money.payScale 40960000 1 (qq112 + (qq84 + qq113)) (qq112 + (qq84 + (qq105 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                               (HeckeWeil.Money.payRight _ _ _ qq112 _ qq111)
                                                                             have qq115 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                             have qq116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq115
                                                                             have qq117 := HeckeWeil.Money.payRight _ _ _ qq84 _ (HeckeWeil.Money.payRight _ _ _ qq105 _ qq116)
                                                                             have qq118 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq114 (HeckeWeil.Money.payRight _ _ _ qq112 _ qq117)
                                                                             have qq119 := HeckeWeil.Money.payRight _ _ _ qq112 _ (@HeckeWeil.Money.payLeft 40960000 qq84 _ qq113 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq83 _
                                                                               (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                                             have qq121 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 81920000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have qq122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq121
                                                                             have qq123 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ qq122
                                                                             let qq124 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq83
                                                                             let qq125 := qq124 + qq113
                                                                             have qq126 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq123)
                                                                             let qq127 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq80
                                                                             have qq128 := HeckeWeil.Money.payScale 40960000 2 (qq127 + qq125) (qq89 + qq125) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq126
                                                                             have qq129 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq128 (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq104)
                                                                             have qq130 := HeckeWeil.Money.payRight _ _ _ qq127 _ (@HeckeWeil.Money.payRight 40960000 qq113 _ qq124 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq105 _
                                                                               (@HeckeWeil.Money.payRight 40960000 _ _ _ _ qq115)))
                                                                             have qq132 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                             let qq133 := qq105 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                             have qq134 := HeckeWeil.Money.payLeft _ _ _ qq133 _ (HeckeWeil.Money.payLeft _ _ _ qq83 _ qq132)
                                                                             let qq135 := HeckeWeil.Money.scale 0 qq76
                                                                             let qq136 := qq135 + qq78
                                                                             have qq137 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 (Real.log 1) + qq136)) _ qq134
                                                                             have qq138 := HeckeWeil.Money.payLeft _ _ _ qq78 _ (HeckeWeil.Money.payLeaf 0 40960000 qq76)
                                                                             have qq139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ qq138
                                                                             have qq140 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq139
                                                                             have qq141 := HeckeWeil.Money.payLeft _ _ _ (qq124 + qq133) _ qq140
                                                                             let qq142 := HeckeWeil.Money.scale 81920000 qq77
                                                                             have qq143 := HeckeWeil.Money.payRight 40960000 qq78 qq142 qq135 qq77 (HeckeWeil.Money.payLeaf 40960000 40960000 qq77)
                                                                             have qq144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ qq143
                                                                             have qq145 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq144
                                                                             have qq146 := HeckeWeil.Money.payLeft _ _ _ (qq84 + qq133) _ qq145
                                                                             have qq148 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                             have qq149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                               (HeckeWeil.Money.payLeft _ _ _ qq82 _ qq148)
                                                                             let qq150 := HeckeWeil.Money.scale 0 qq62 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                             let qq151 := qq150 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                             let qq152 := HeckeWeil.Money.scale 81920000 (Real.log 1) + (qq135 + qq142)
                                                                             let qq153 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq152
                                                                             have qq154 := HeckeWeil.Money.payRight _ _ _ qq153 _ (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq149)
                                                                             have qq155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                                               (HeckeWeil.Money.payLeaf 0 40960000 qq62)
                                                                             have qq156 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq155
                                                                             have qq157 := HeckeWeil.Money.payRight _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq84 _ qq156)
                                                                             let qq158 := HeckeWeil.Money.scale 81920000 qq81
                                                                             have qq159 := HeckeWeil.Money.payRight 40960000 qq82 qq158 (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq81
                                                                               (HeckeWeil.Money.payLeaf 40960000 40960000 qq81)
                                                                             have qq160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq159
                                                                             have qq161 := HeckeWeil.Money.payRight _ _ _ qq153 _ (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq160)
                                                                             have qq165 := HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                                                                             have qq166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq165
                                                                             let qq167 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) + qq158)
                                                                             let qq168 := qq167 + qq151
                                                                             have qq169 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payLeft _ _ _ qq152 _ qq166)
                                                                             let qq170 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq152 + qq168
                                                                             have qq171 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 6931 qq170
                                                                               (qq153 + qq168) 1 qq169
                                                                             have qq172 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have qq173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq172
                                                                             have qq174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq173
                                                                             have qq175 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payLeft _ _ _ qq152 _ qq174)
                                                                             let qq176 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637071440000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq152 + qq168
                                                                             have qq177 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 10000 qq170 qq176
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq175
                                                                             have qq179 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318345510000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have qq180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq179
                                                                             have qq181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq180
                                                                             have qq182 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payLeft _ _ _ qq152 _ qq181)
                                                                             let qq183 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq152 + qq168
                                                                             have qq184 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 10000 qq183 qq176
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq182
                                                                             have qq185 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                                                                             have qq186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq185
                                                                             have qq187 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payLeft _ _ _ qq152 _ qq186)
                                                                             let qq188 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq152 + qq168
                                                                             have qq189 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 6932 qq183 qq188 1 qq187
                                                                             have qq191 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 190210000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have qq192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq191
                                                                             have qq193 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ qq192
                                                                             have qq194 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payLeft _ _ _ qq152 _ qq193)
                                                                             let qq195 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq152
                                                                             let qq196 := qq195 + qq168
                                                                             have qq197 := HeckeWeil.Money.payScale 10000 19021 qq196 qq188 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq194
                                                                             have qq198 := HeckeWeil.Money.payRight _ _ _ qq195 _ (@HeckeWeil.Money.payRight 40960000 qq151 _ qq167 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq150 _
                                                                               (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ qq109)))
                                                                             have qq199 := HeckeWeil.Money.payScale 10000 4096 qq196 (qq195 + (qq167 + (qq150 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) qq198
                                                                             have qq202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq62) _ qq99
                                                                             have qq203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq202
                                                                             have qq204 := HeckeWeil.Money.payRight _ _ _ qq195 _ (HeckeWeil.Money.payRight _ _ _ qq167 _ qq203)
                                                                             have qq205 := HeckeWeil.Money.payRight _ _ _ qq195 _ (@HeckeWeil.Money.payRight 40960000 _ qq86 qq167 qq62 (@HeckeWeil.Money.payLeft 40960000 _ _ _ qq62
                                                                               (@HeckeWeil.Money.payLeft 40960000 _ qq85 _ qq62 (HeckeWeil.Money.payLeaf 0 40960000 qq62))))
                                                                             have qq207 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq144
                                                                             let qq208 := qq167 + qq86
                                                                             have qq209 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq136 _ qq103)
                                                                             have qq211 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + qq136)) _
                                                                               (@HeckeWeil.Money.payLeft 40960000 _ qq167 qq86 qq81 qq160)
                                                                             have qq212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ qq138
                                                                             have qq213 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq212
                                                                             let qq214 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) + qq82) + qq86
                                                                             have qq217 := HeckeWeil.Money.payScale 40960000 2
                                                                               (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 40960000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq80 + qq214) (qq91 + qq214) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                               (@HeckeWeil.Money.payLeft 81920000 _ qq91 qq214 _ (@HeckeWeil.Money.payLeft 81920000 _ _ qq80 _ (@HeckeWeil.Money.payRight 81920000 _ _ _ _ qq122)))
                                                                             have qq218 := HeckeWeil.Money.payRight _ _ _ qq91 _ (@HeckeWeil.Money.payLeft 40960000 _ qq84 qq86 _ qq149)
                                                                             have qq223 := fun (qq54 : qq55 = qq56 → qq26 = qq3 → qq4 ≤ qq26 → 0 < qq49 → 0 < qq3) (qq57 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq58 : qq3 ≤ qq4) (qq59 : qq4 ≤ qq26) (qq60 : qq26 = qq3)
                                                                               (qq61 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq62)
                                                                               (qq63 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                                               (qq64 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq65 : Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                               (qq66 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                                               (qq67 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq68 : Real.log 1 = 0) (qq69 : qq49 < 1)
                                                                               (qq70 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                               (qq71 : HeckeWeil.Money.scale 1
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                               (qq72 : qq55 = qq56) => have qq98 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq92 qq97 (@HeckeWeil.Money.flipEq _ _ qq71) :);
                                                                               have qq102 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq96 qq101 (@HeckeWeil.Money.flipEq _ _ qq70) :); have qq107 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                               (@HeckeWeil.Money.payZero 40960000 _) qq106 (HeckeWeil.Money.flipEq _ _ qq68) :); have qq108 := (HeckeWeil.Money.stepLL _ _ _ qq98
                                                                               (HeckeWeil.Money.stepLL _ _ _ qq102 qq107) :); have qq120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq118 qq119 (@HeckeWeil.Money.flipEq _ _ qq65) :);
                                                                               have qq131 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq129 qq130 (@HeckeWeil.Money.flipEq _ _ qq64) :);
                                                                               have qq178 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq171 qq177 qq67 :); have qq190 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq184 qq189 qq66 :);
                                                                               have qq200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq197 qq199 qq63 :); have qq201 := (HeckeWeil.Money.stepTT _ _ _ qq178
                                                                               (HeckeWeil.Money.stepTL _ _ _ qq190 qq200) :); have qq206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq204 qq205 qq61 :);
                                                                               have qq219 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq214 _ (@HeckeWeil.Money.payRight 40960000 qq80 _ _ _
                                                                               (HeckeWeil.Money.payLeft _ _ _ qq79 _ qq103))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq217 qq218) qq57 :); have qq222 := (fun (qq73 : 0 < qq49) =>
                                                                               have qq147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq137 qq141) qq146 (@HeckeWeil.Money.flipEq qq77 _
                                                                               (@HeckeWeil.Money.DB.mulLogP _ qq4 qq73)) :); have qq162 := (HeckeWeil.Money.DB.mulLogP _ _ (qq54 qq72 qq60 qq59 qq73) :);
                                                                               have qq163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq154 qq157) qq161 (HeckeWeil.Money.flipEq _ _ qq162) :);
                                                                               have qq164 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq120 qq131) (HeckeWeil.Money.stepLL _ _ _ qq147 qq163) :);
                                                                               have qq210 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq208 _ qq207) (HeckeWeil.Money.payLeft _ _ _ qq208 _ qq209)
                                                                               (HeckeWeil.Money.DB.logPosLt _ _ qq73 qq69) :); have qq215 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq3) _ _ _
                                                                               (HeckeWeil.Money.Bridge.right qq4) (qq54 qq72 qq60 qq59 qq73) qq58 :); have qq216 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq211
                                                                               (HeckeWeil.Money.payLeft _ _ _ qq214 _ qq213) qq215 :); have qq220 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq206 qq210)
                                                                               (HeckeWeil.Money.stepLL _ _ _ qq216 qq219) :); have qq221 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq108 qq164)
                                                                               (HeckeWeil.Money.stepTT _ _ _ qq201 qq220) :); (HeckeWeil.Money.crash _ qq221 :) :); (HeckeWeil.Money.refuteLt _ _ qq222 :)
                                                                             let qq229 := HeckeWeil.Money.scale 0 qq49
                                                                             let qq230 := qq56 + qq229
                                                                             let qq231 := HeckeWeil.Money.scale 100 qq3
                                                                             let qq232 := qq231 + HeckeWeil.Money.scale 100 qq26
                                                                             let qq233 := qq230 + qq232
                                                                             have qq234 := HeckeWeil.Money.payScale 1 1 qq233 (qq56 + qq55 + qq232) qq49 (@HeckeWeil.Money.payLeft 1 _ _ _ qq49 (@HeckeWeil.Money.payRight 1 _ qq55 qq56 qq49
                                                                               (@HeckeWeil.Money.payLeaf 0 1 qq49)))
                                                                             let qq235 := HeckeWeil.Money.scale 200 qq4 + qq229
                                                                             have qq236 := HeckeWeil.Money.payScale 1 100 qq233 (qq235 + qq232) qq4 (@HeckeWeil.Money.payLeft 100 qq230 _ qq232 qq4
                                                                               (@HeckeWeil.Money.payLeft 100 qq56 _ qq229 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4)))
                                                                             have qq238 := HeckeWeil.Money.payRight _ _ _ qq231 _ (HeckeWeil.Money.payLeaf 0 100 qq26)
                                                                             let qq239 := HeckeWeil.Money.scale 0 qq26
                                                                             have qq240 := HeckeWeil.Money.payLeft _ _ _ qq239 _ (HeckeWeil.Money.payLeaf 100 100 qq3)
                                                                             have qq242 := HeckeWeil.Money.payLeft _ _ _ qq229 _ (HeckeWeil.Money.payLeaf 100 100 qq4)
                                                                             let qq243 := HeckeWeil.Money.scale 200 qq3
                                                                             have qq244 := HeckeWeil.Money.payLeft _ _ _ (qq243 + qq239) _ qq242
                                                                             have qq245 := HeckeWeil.Money.payRight _ _ _ qq243 _ (HeckeWeil.Money.payLeaf 0 100 qq26)
                                                                             have qq251 := fun (qq224 : qq55 = qq56) (qq225 : qq26 = qq3) (qq226 : qq4 ≤ qq26) (qq227 : 0 < qq49) =>
                                                                               have qq237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq234 qq236 (HeckeWeil.Money.weakenEq _ _ qq224) :); have qq241 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                               (HeckeWeil.Money.payRight _ _ _ qq235 _ qq238) (HeckeWeil.Money.payRight _ _ _ qq235 _ qq240) (HeckeWeil.Money.weakenEq _ _ qq225) :);
                                                                               have qq246 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq244 (HeckeWeil.Money.payRight _ _ _ qq230 _ qq245) qq226 :); have qq247 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                               (HeckeWeil.Money.payZero 1 qq233) (@HeckeWeil.Money.payLeft 1 qq230 _ qq232 qq49 (@HeckeWeil.Money.payRight 1 qq229 qq55 qq56 qq49
                                                                               (@HeckeWeil.Money.payLeaf 0 1 qq49))) qq227 :); have qq250 := (fun (qq228 : qq3 ≤ 0) => have qq248 := (HeckeWeil.Money.stepLT _ _ _
                                                                               (@HeckeWeil.Money.payLe 100 _ qq233 qq233 qq3 _ (@HeckeWeil.Money.payRight 100 qq232 _ qq230 qq3 (@HeckeWeil.Money.payLeft 100 qq231 qq243 _ qq3
                                                                               (HeckeWeil.Money.payLeaf 100 100 qq3))) (@HeckeWeil.Money.payZero 100 qq233) qq228) qq247 :); have qq249 := (HeckeWeil.Money.stepLT _ _ _
                                                                               (HeckeWeil.Money.stepLL _ _ _ qq237 qq241) (HeckeWeil.Money.stepLT _ _ _ qq246 qq248) :); (HeckeWeil.Money.crash _ qq249 :) :);
                                                                               (HeckeWeil.Money.refuteLe _ _ qq250 :)
                                                                             have qq252 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq44 (r_eq u))
                                                                             have qq253 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ qq40 qq45) qq252
                                                                             have qq254 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                                             have qq255 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                             have qq256 := HeckeWeil.Money.NormLemma.ticomm qq4 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                                             have qq257 := HeckeWeil.Money.Translate.r_le _ (L u) _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq255 qq256)
                                                                             have qq259 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                             have qq262 := fun (qq1 : ¬1 ≤ L u) => have qq258 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq257 qq1) :);
                                                                               have qq260 := (HeckeWeil.Money.protectCut _ qq223 (HeckeWeil.Money.protectCut _ qq251) (@HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                                               (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16) qq46 qq253
                                                                               (HeckeWeil.Money.DB.rpLog _ _ _ qq38 qq39) (@HeckeWeil.Money.DB.logPosLe _ qq2 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ qq23 (t_big u))) qq254
                                                                               (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                                               (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq258 (@Real.log_exp _) qq259
                                                                               (HeckeWeil.Money.DB.mulScale 99 0 qq4) :); (HeckeWeil.Money.badPair _ _ qq47 (HeckeWeil.Money.protectCut _ qq53 qq260) :)
                                                                             exact Classical.byContradiction qq262)) ht)
  rw [col, hc, div_self hN'.ne', mul_one]
  rfl
lemma mark_diff_div (i j : Fin J) (h : i ≤ j) :
    (request u N x (bucketStd N J j)).val / (N : ℝ) -
      (request u N x (bucketStd N J i)).val / (N : ℝ) ≤
    u.L * r0 * (j.val - (i.val : ℝ)) / J + (u.L * r0 + 1) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL := u.L_pos
  rw [← sub_div]
  unfold request
  calc
    _ ≤ (N * u.L *
        ((x - tilt N (bucketStd N J j)) - (x - tilt N (bucketStd N J i))) + 1) / N :=
      div_le_div_of_nonneg_right (mark_diff_bound _ _
        (sub_le_sub_left (tilt_strictAnti.antitone (bucketStd_mono h)) _)) hN.le
    _ ≤ (N * u.L * (r0 * (j.val - (i.val : ℝ)) / J + r0/N) + 1) / N := by
      refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_
        (by positivity)) le_rfl) hN.le
      rw [mul_sub, sub_div]
      linarith [(bucketStd_tilt_bounds N i).2, (bucketStd_tilt_bounds N j).1]
    _ = _ := by field_simp; ring

set_option maxHeartbeats 4000000 in
lemma col_ramp {α : ℝ} (hα : 0 < α) (hN : u.P ^ (100 * A) ≤ (N : ℝ) * α)
    (hJ : n * (scale q * u.L ^ 2) ≤ (J : ℝ)) (hn : 2 ≤ n * scale q * α)
    (i j : Fin J) (h : i ≤ j) :
    (col u q N x J n j : ℝ) - col u q N x J n i ≤
      (j.val - (i.val : ℝ)) + α * (actSlot q).m n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hJ' : (0 : ℝ) < J := by exact_mod_cast Fin.pos i
  have hs := scale_pos q
  have hji : 0 ≤ j.val - (i.val : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr h)
  have ha : n * scale q * (u.L * r0) / J ≤ 1 := by
    rw [div_le_one hJ']
    refine le_trans ?_ hJ
    rw [← mul_assoc (n : ℝ) _ (_ ^ 2)]
    exact mul_le_mul_of_nonneg_left (by (set_option backward.isDefEq.respectTransparency false in
                                         let qq2 := Real.log (Nat.cast (r u))
                                         let qq3 := HeckeWeil.Money.NormLemma.qp 99 0 * qq2
                                         let qq4 := Real.log qq3
                                         have qq5 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq4)
                                         let qq6 := qq3 ^ 2
                                         let qq7 := Real.log qq6
                                         let qq8 := HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0 * qq2
                                         let qq9 := Real.log qq8
                                         let qq10 := HeckeWeil.Money.scale 20480000 qq9
                                         let qq11 := qq10 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0))
                                         let qq12 := HeckeWeil.Money.scale 20480000 qq7 + qq11
                                         let qq13 := Real.log qq2
                                         let qq14 := HeckeWeil.Money.scale 40960000 qq13
                                         let qq15 := HeckeWeil.Money.scale 61440000 (Real.log 1) + qq14
                                         let qq16 := HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990376596350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq15
                                         let qq17 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq16
                                         have qq18 := HeckeWeil.Money.payRight _ _ _ qq17 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq5)
                                         let qq19 : ℝ := Nat.cast u.t
                                         let qq20 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq19
                                         let qq21 := Real.log qq20
                                         let qq22 := HeckeWeil.Money.scale 20480000 qq21
                                         let qq23 := HeckeWeil.Money.scale 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq22
                                         let qq24 := Real.log qq19
                                         let qq25 := HeckeWeil.Money.scale 20480000 qq24
                                         let qq26 := qq25 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)))
                                         let qq27 := qq23 + qq26
                                         let qq28 := qq27 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         let qq29 := HeckeWeil.Money.scale 0 qq4
                                         let qq30 := qq29 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                         let qq31 := HeckeWeil.Money.scale 40960000 qq4 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                         let qq32 := qq31 + qq12
                                         let qq33 := qq17 + qq32 + qq28
                                         have qq34 := HeckeWeil.Money.payScale 20480000 2 (qq17 + (qq30 + qq12) + qq28) qq33 qq4 (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq18)
                                         have qq35 := HeckeWeil.Money.payRight _ _ _ qq17 _ (@HeckeWeil.Money.payRight 20480000 qq12 _ qq30 qq7 (@HeckeWeil.Money.payLeft 20480000 _ _ qq11 qq7
                                           (@HeckeWeil.Money.payLeaf 20480000 20480000 qq7)))
                                         have qq36 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq34 (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq35) (@HeckeWeil.Money.flipEq qq7 _ (@HeckeWeil.Money.DB.powLog qq3 2))
                                         have qq37 := HeckeWeil.Money.payLeaf 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                         have qq38 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq37
                                         let qq39 := HeckeWeil.Money.scale 40960000 qq7
                                         let qq40 := qq30 + (qq39 + qq11)
                                         have qq41 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq16 _ qq38)
                                         let qq42 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq16
                                         let qq43 := qq42 + qq40
                                         let qq44 := qq43 + qq28
                                         have qq45 := HeckeWeil.Money.payScale 20480000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq44 (qq17 + qq40 + qq28) 1
                                           (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq41)
                                         have qq46 := HeckeWeil.Money.payLeaf 20480000 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                         have qq47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1) _ qq46
                                         have qq48 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq16 _ qq47)
                                         have qq49 := HeckeWeil.Money.payScale 20480000 1 qq44
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 40960000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq16 + qq40 + qq28)
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq48)
                                         have qq50 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq45 qq49 (@HeckeWeil.Money.flipEq _ _
                                           (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                         have qq51 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (Real.exp
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                         have qq52 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))) _ qq51
                                         have qq53 := HeckeWeil.Money.payRight _ _ _ qq23 _ (HeckeWeil.Money.payRight _ _ _ qq25 _ qq52)
                                         have qq54 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq53
                                         have qq55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq48) (HeckeWeil.Money.payRight _ _ _ qq43 _ qq54) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                         have qq56 := HeckeWeil.Money.payRight _ _ _ qq30 _ (@HeckeWeil.Money.payRight 20480000 _ qq11 qq39 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq10 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                                         let qq57 := qq23 + (qq25 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))))
                                         let qq58 := qq57 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         have qq59 := HeckeWeil.Money.payLeft _ _ _ qq58 _ (HeckeWeil.Money.payRight _ _ _ qq42 _ qq56)
                                         have qq60 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))
                                         have qq61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq60
                                         have qq62 := HeckeWeil.Money.payRight _ _ _ qq23 _ (HeckeWeil.Money.payRight _ _ _ qq25 _ qq61)
                                         have qq63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq62
                                         let qq64 := qq39 + (qq10 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0)))
                                         let qq65 := qq30 + qq64
                                         let qq66 := qq42 + qq65
                                         let qq67 := qq23 + (qq25 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))))
                                         let qq68 := qq67 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         let qq69 := qq66 + qq68
                                         have qq70 := HeckeWeil.Money.payScale 20480000 1 (qq66 + qq58) qq69 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) (HeckeWeil.Money.payRight _ _ _ qq66 _ qq63)
                                         have qq71 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))
                                         have qq72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0))) _ qq71
                                         have qq73 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq72
                                         have qq74 := HeckeWeil.Money.payRight _ _ _ qq66 _ (HeckeWeil.Money.payRight _ _ _ qq67 _ qq73)
                                         have qq75 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq59 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq70 qq74) (@HeckeWeil.Money.weakenEq _ _
                                           (@HeckeWeil.Money.LogConst.splitLog 639999999999999999999999 2384185791015624 1 268435455 rfl))
                                         have qq76 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990376596350000 573440000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq77 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq15 _ qq76)
                                         have qq78 := HeckeWeil.Money.payLeft _ _ _ qq68 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq77)
                                         have qq79 := HeckeWeil.Money.payScale 20480000 28 qq69
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377169790000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq15) + qq65 + qq68) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq78
                                         have qq80 := HeckeWeil.Money.payLeaf 61440000 20480000 (Real.log 1)
                                         have qq81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377169790000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq14 _ qq80)
                                         have qq82 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq81
                                         have qq83 := HeckeWeil.Money.payLeft _ _ _ qq68 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq82)
                                         have qq84 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq74 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq79 qq83) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 268435455 1 28 0 rfl))
                                         have qq85 := HeckeWeil.Money.stepLL _ _ _ qq55 (HeckeWeil.Money.stepLL _ _ _ qq75 qq84)
                                         have qq86 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq36 qq50) qq85
                                         have qq87 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0))
                                         have qq88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq87
                                         have qq89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq88
                                         let qq90 := HeckeWeil.Money.scale 81920000 (Real.log 1) + qq14
                                         let qq91 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377169790000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq90)
                                         let qq92 := qq91 + qq65
                                         have qq93 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq89)
                                         have qq94 := HeckeWeil.Money.payScale 20480000 1 (qq92 + qq58) (qq92 + (qq57 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) qq93
                                         have qq95 := HeckeWeil.Money.payLeaf 40960000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
                                         have qq96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 225280000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq95
                                         have qq97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq96
                                         have qq98 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq97)
                                         have qq99 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 qq58 qq68 _ _ qq63) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq94 qq98) (@HeckeWeil.Money.weakenEq _ _
                                           (@HeckeWeil.Money.LogConst.splitLog 2384185791015624 244140624 1 9765624 rfl))
                                         have qq100 := HeckeWeil.Money.payLeaf 61440000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
                                         have qq101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 225280000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq100
                                         have qq102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq101
                                         have qq103 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq102)
                                         have qq104 := HeckeWeil.Money.payScale 20480000 1 (qq92 + (qq57 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq92 + (qq57 + (HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 81920000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 225280000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) qq103
                                         have qq105 := HeckeWeil.Money.payLeaf 225280000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         have qq106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq105
                                         have qq107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq106
                                         have qq108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq107
                                         have qq109 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq108)
                                         have qq110 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ qq92 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq57 _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ qq88)))
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq104 qq109) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 244140624 9765624 1 24 rfl))
                                         have qq111 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
                                         have qq112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq111
                                         have qq113 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq112
                                         have qq114 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq113)
                                         have qq115 := HeckeWeil.Money.payLeaf 245760000 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         have qq116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq115
                                         have qq117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq116
                                         have qq118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq117
                                         have qq119 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq118)
                                         let qq120 := qq57 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         have qq121 := HeckeWeil.Money.payScale 40960000 5 (qq92 + (qq57 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq92 + qq120) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq119
                                         have qq122 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
                                         have qq123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377169790000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq14 _ qq122)
                                         have qq124 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq123
                                         have qq125 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq124)
                                         have qq126 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq114 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq121 qq125) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9765624 24 5 0 rfl))
                                         have qq127 := HeckeWeil.Money.payLeaf 409600000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         have qq128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq127
                                         have qq129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq128
                                         have qq130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq129
                                         let qq131 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377169790000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + qq14))
                                         let qq132 := qq131 + qq65
                                         have qq133 := HeckeWeil.Money.payRight _ _ _ qq132 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq130)
                                         let qq134 := qq57 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         have qq135 := HeckeWeil.Money.payScale 40960000 1 (qq132 + qq134) (qq132 + (qq57 + (HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq133
                                         have qq136 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have qq137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq136
                                         have qq138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq137
                                         have qq139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq138
                                         have qq140 := HeckeWeil.Money.payRight _ _ _ qq132 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq139)
                                         have qq141 := HeckeWeil.Money.payRight _ _ _ qq131 _ (@HeckeWeil.Money.payLeft 40960000 qq30 _ qq64 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq29 _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                         have qq142 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq135 qq140) (HeckeWeil.Money.payLeft _ _ _ qq134 _ qq141) (@HeckeWeil.Money.flipEq _ _
                                           (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                         have qq143 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377087870000 81920000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq144 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq143)
                                         let qq145 := qq29 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                         let qq146 := qq145 + qq64
                                         have qq147 := HeckeWeil.Money.payLeft _ _ _ qq134 _ (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq144)
                                         let qq148 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377087870000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq90)
                                         let qq149 := qq148 + qq146
                                         have qq150 := HeckeWeil.Money.payScale 40960000 2 (qq149 + qq134) (qq91 + qq146 + qq134) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq147
                                         have qq151 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq150 (@HeckeWeil.Money.payLeft 40960000 _ _ qq134 _ (@HeckeWeil.Money.payLeft 40960000 qq91 qq131 qq146 _ qq124))
                                         have qq152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq136
                                         have qq153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq152
                                         have qq154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq153
                                         have qq155 := HeckeWeil.Money.payRight _ _ _ qq149 _ (HeckeWeil.Money.payRight _ _ _ qq57 _ qq154)
                                         have qq156 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq151 qq155 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                         have qq157 := HeckeWeil.Money.stepLL _ _ _ qq126 (HeckeWeil.Money.stepLL _ _ _ qq142 qq156)
                                         have qq158 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq99 qq110) qq157
                                         have qq159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 qq9)
                                         have qq160 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq39 _ qq159)
                                         let qq161 := qq57 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         have qq162 := HeckeWeil.Money.payLeft _ _ _ qq161 _ (HeckeWeil.Money.payRight _ _ _ qq148 _ qq160)
                                         have qq163 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0))
                                         let qq164 := HeckeWeil.Money.scale 0 qq9
                                         have qq165 := HeckeWeil.Money.payRight _ _ _ qq39 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq163)
                                         have qq166 := HeckeWeil.Money.payRight _ _ _ qq148 _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq165)
                                         have qq167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000 20480000 qq13)
                                         have qq168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377087870000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq167
                                         have qq169 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq168
                                         let qq170 := qq39 + (qq164 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0)))
                                         let qq171 := qq145 + qq170
                                         have qq172 := HeckeWeil.Money.payLeft _ _ _ qq161 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq169)
                                         have qq173 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq161 _ qq166) qq172
                                         have qq174 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                         have qq175 := HeckeWeil.Money.NormLemma.ticomm qq2 (HeckeWeil.Money.NormLemma.qp 99 0)
                                         have qq176 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have qq177 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                         have qq178 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                         have qq179 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                         have qq180 := HeckeWeil.Money.NormLemma.tr _ _ _ qq177 (HeckeWeil.Money.NormLemma.tr _ _ _ qq178 qq179)
                                         have qq181 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq180
                                         have qq182 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq181
                                         have qq183 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                         have qq184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq182 qq183)
                                         have qq185 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) qq184
                                         have qq186 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                         have qq187 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq174 qq175) (HeckeWeil.Money.NormLemma.tr _ _ _ qq185 qq186)
                                         have qq188 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) qq2 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)
                                         have qq189 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq2 _))
                                           (@HeckeWeil.Money.NormLemma.tr _ _ qq8 (@HeckeWeil.Money.NormLemma.tiass' _ _ qq2) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq2 qq2
                                           (@HeckeWeil.Money.NormLemma.qp_mul 99 0 6399999999999999999999 0 639999999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr qq2)))
                                         have qq190 := HeckeWeil.Money.NormLemma.tr _ _ _ qq187 (HeckeWeil.Money.NormLemma.tr _ _ _ qq188 qq189)
                                         have qq191 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2)
                                           (@HeckeWeil.Money.NormLemma.tr _ _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ _ qq3 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq174 qq175) (@HeckeWeil.Money.NormLemma.qp_nat 1))
                                           (@HeckeWeil.Money.NormLemma.rpnat qq3 1))
                                         have qq192 := HeckeWeil.Money.Translate.r_le (L u * r0) _ _ _ qq190 qq191
                                         have qq197 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                         have qq198 := HeckeWeil.Money.payLeft _ _ _ qq170 _ (HeckeWeil.Money.payRight _ _ _ qq29 _ qq197)
                                         let qq199 := HeckeWeil.Money.scale 81920000 (Real.log 1) + HeckeWeil.Money.scale 20480000 qq13
                                         let qq200 := HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377087870000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + qq199
                                         let qq201 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq200
                                         have qq202 := HeckeWeil.Money.payLeft _ _ _ qq161 _ (HeckeWeil.Money.payRight _ _ _ qq201 _ qq198)
                                         have qq203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 40960000 qq13)
                                         have qq204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377087870000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq203
                                         have qq205 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq204
                                         have qq206 := HeckeWeil.Money.payLeft _ _ _ qq161 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq205)
                                         have qq209 := HeckeWeil.Money.DB.scaleSame 639999999999999999999999 0 qq2
                                         have qq212 := fun (qq207 : 0 < qq8) => have qq211 := (fun (qq208 : qq2 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np qq209 qq208) qq207 :); (HeckeWeil.Money.refuteLe _ _ qq211 :)
                                         have qq216 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                         let qq217 := HeckeWeil.Money.scale 0 qq24 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)))
                                         have qq218 := HeckeWeil.Money.payLeft _ _ _ qq217 _ (HeckeWeil.Money.payLeft _ _ _ qq22 _ qq216)
                                         have qq219 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq218
                                         let qq220 := qq31 + qq170
                                         let qq221 := qq201 + qq220
                                         have qq222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 qq24)
                                         have qq223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq222)
                                         have qq224 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq221 _ qq219) (HeckeWeil.Money.payRight _ _ _ qq221 _ qq223)
                                         have qq225 := HeckeWeil.Money.payRight 20480000 qq22 (HeckeWeil.Money.scale 40960000 qq21) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq21
                                           (HeckeWeil.Money.payLeaf 20480000 20480000 qq21)
                                         have qq226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq217 _ qq225)
                                         let qq228 := HeckeWeil.Money.scale 1 qq8
                                         let qq229 := HeckeWeil.Money.scale 640000000000000000000000 qq2
                                         let qq231 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq19)
                                         let qq236 := HeckeWeil.Money.scale 0 qq8
                                         let qq237 := HeckeWeil.Money.scale 1 qq6
                                         let qq238 := HeckeWeil.Money.scale 640000000000000000000000 qq20
                                         let qq239 := qq237 + (qq238 + HeckeWeil.Money.scale 640000000000000000000000 qq231)
                                         let qq240 := qq229 + qq236 + qq239
                                         let qq241 := qq229 + qq228
                                         have qq242 := HeckeWeil.Money.payScale 1 1 qq240 (qq241 + qq239) qq8 (@HeckeWeil.Money.payLeft 1 _ _ _ qq8 (@HeckeWeil.Money.payRight 1 _ qq228 qq229 qq8 (@HeckeWeil.Money.payLeaf 0 1 qq8)))
                                         let qq243 := HeckeWeil.Money.scale 1280000000000000000000000 qq2 + qq236
                                         have qq244 := HeckeWeil.Money.payScale 1 640000000000000000000000 qq240 (qq243 + qq239) qq2 (@HeckeWeil.Money.payLeft 640000000000000000000000 _ _ qq239 qq2
                                           (@HeckeWeil.Money.payLeft 640000000000000000000000 qq229 _ qq236 qq2 (@HeckeWeil.Money.payLeaf 640000000000000000000000 640000000000000000000000 qq2)))
                                         have qq246 := HeckeWeil.Money.payLeaf 0 640000000000000000000000 qq231
                                         have qq247 := HeckeWeil.Money.payRight _ _ _ qq237 _ (HeckeWeil.Money.payRight _ _ _ qq238 _ qq246)
                                         have qq248 := HeckeWeil.Money.payLeaf 640000000000000000000000 640000000000000000000000 qq20
                                         let qq249 := HeckeWeil.Money.scale 0 qq231
                                         have qq250 := HeckeWeil.Money.payRight _ _ _ qq237 _ (HeckeWeil.Money.payLeft _ _ _ qq249 _ qq248)
                                         let qq252 := HeckeWeil.Money.scale 1280000000000000000000000 qq20 + qq249
                                         have qq253 := HeckeWeil.Money.payLeft _ _ _ qq252 _ (HeckeWeil.Money.payLeaf 0 1 qq6)
                                         have qq254 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1280000000000000000000000 qq2) _ (HeckeWeil.Money.payLeaf 0 1 qq8)
                                         have qq255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq6 + qq252) _ qq254
                                         have qq263 := fun (qq227 : qq228 = qq229) (qq230 : qq231 = qq20) (qq232 : qq6 < qq8) (qq233 : 0 < qq6) (qq234 : qq2 ≤ qq231) => have qq245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq242 qq244
                                           (HeckeWeil.Money.weakenEq _ _ qq227) :); have qq251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq243 _ qq247) (HeckeWeil.Money.payRight _ _ _ qq243 _ qq250)
                                           (HeckeWeil.Money.weakenEq _ _ qq230) :); have qq256 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq243 _ qq253) qq255 qq232 :);
                                           have qq257 := (HeckeWeil.Money.stepLT _ _ _ qq245 (HeckeWeil.Money.stepLT _ _ _ qq251 qq256) :); have qq258 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@HeckeWeil.Money.payLeft 640000000000000000000000 qq241 _ _ qq2 (@HeckeWeil.Money.payLeft 640000000000000000000000 qq229 _ qq228 qq2
                                           (@HeckeWeil.Money.payLeaf 640000000000000000000000 640000000000000000000000 qq2))) (@HeckeWeil.Money.payRight 640000000000000000000000 _ qq239 qq241 qq231 qq247) qq234 :); have qq262 := (fun
                                           (qq235 : qq20 ≤ 0) => have qq259 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 640000000000000000000000 _ _ _ qq20 _ (@HeckeWeil.Money.payRight 640000000000000000000000 _ _ _ qq20 qq250)
                                           (@HeckeWeil.Money.payZero 640000000000000000000000 _) qq235) qq258 :); have qq260 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ qq6 (@HeckeWeil.Money.payZero 1 _)
                                           (@HeckeWeil.Money.payRight 1 _ _ _ qq6 qq253) qq233) qq259 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq257 qq260) :) :); (HeckeWeil.Money.refuteLe _ _ qq262 :)
                                         have qq264 := HeckeWeil.Money.DB.mulScale 639999999999999999999999 0 qq2
                                         have qq265 := HeckeWeil.Money.NormLemma.ticomm qq19 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq266 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                         have qq267 := HeckeWeil.Money.DB.rpPos _ qq19 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                         have qq268 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq19)
                                         have qq269 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq268
                                         have qq270 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq269
                                         have qq271 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq270
                                         have qq272 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq271 (r_eq u))
                                         have qq273 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq271 (r_eq u))
                                         have qq274 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ qq267 qq272) qq273
                                         have qq278 := HeckeWeil.Money.payLeaf 0 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1
                                         have qq279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq278
                                         have qq280 := HeckeWeil.Money.payLeft _ _ _ qq220 _ (HeckeWeil.Money.payLeft _ _ _ qq200 _ qq279)
                                         let qq281 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 40960000 qq21
                                         let qq282 := qq281 + qq217 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         let qq283 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq200 + qq220 + qq282
                                         have qq284 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999037512596 6931 qq283 (qq221 + qq282) 1
                                           (HeckeWeil.Money.payLeft _ _ _ qq282 _ qq280)
                                         have qq285 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990377087870000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375125960000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq285)
                                         have qq287 := HeckeWeil.Money.payLeft _ _ _ qq282 _ (HeckeWeil.Money.payLeft _ _ _ qq220 _ qq286)
                                         let qq288 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980752213830000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq199) + qq220 + qq282
                                         have qq289 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999037512596 10000 qq283 qq288 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) qq287
                                         have qq290 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq284 qq289 HeckeWeil.Money.LogConst.lower
                                         have qq291 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375699400000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990376514430000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq291)
                                         have qq293 := HeckeWeil.Money.payLeft _ _ _ qq282 _ (HeckeWeil.Money.payLeft _ _ _ qq220 _ qq292)
                                         let qq294 := HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375699400000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + qq199
                                         let qq295 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq294 + qq220 + qq282
                                         have qq296 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999037651443 10000 qq295 qq288 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) qq293
                                         have qq297 := HeckeWeil.Money.payLeaf 0 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1
                                         have qq298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq297
                                         have qq299 := HeckeWeil.Money.payLeft _ _ _ qq220 _ (HeckeWeil.Money.payLeft _ _ _ qq294 _ qq298)
                                         let qq300 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq294
                                         let qq301 := qq300 + qq220
                                         have qq302 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999037651443 6932 qq295 (qq301 + qq282) 1
                                           (HeckeWeil.Money.payLeft _ _ _ qq282 _ qq299)
                                         have qq303 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq296 qq302 HeckeWeil.Money.LogConst.upper
                                         have qq306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq24) _ qq52
                                         have qq307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq281 _ qq306)
                                         have qq308 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 20480000 _ qq26 qq281 qq24
                                           (@HeckeWeil.Money.payLeft 20480000 _ qq25 _ qq24 (HeckeWeil.Money.payLeaf 0 20480000 qq24)))
                                         have qq309 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                           (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                         have qq310 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq309
                                         have qq311 := HeckeWeil.Money.NormLemma.tr _ _ _ qq310 (@HeckeWeil.Money.NormLemma.ti1' _)
                                         have qq312 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq311
                                         have qq313 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq312) (HeckeWeil.Money.NormLemma.rr qq19)
                                         have qq314 := HeckeWeil.Money.Translate.yes _ _ qq313 (t_big u)
                                         have qq315 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) qq314
                                         have qq316 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq301 _ qq307) (HeckeWeil.Money.payRight _ _ _ qq301 _ qq308) qq315
                                         have qq317 := HeckeWeil.Money.payRight _ _ _ qq300 _ (@HeckeWeil.Money.payRight 20480000 _ qq170 qq31 qq7 (@HeckeWeil.Money.payLeft 20480000 _ qq39 _ qq7
                                           (@HeckeWeil.Money.payLeaf 20480000 20480000 qq7)))
                                         let qq318 := qq281 + qq26 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         have qq319 := HeckeWeil.Money.payRight _ _ _ qq300 _ (@HeckeWeil.Money.payRight 20480000 _ qq12 qq31 qq9 (@HeckeWeil.Money.payRight 20480000 _ qq11 _ qq9
                                           (@HeckeWeil.Money.payLeft 20480000 qq164 qq10 _ qq9 (HeckeWeil.Money.payLeaf 0 20480000 qq9))))
                                         have qq322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 20480000 qq13)
                                         have qq323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375699400000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq322
                                         have qq324 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq323
                                         let qq325 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq22 + qq26 + (HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                         have qq326 := HeckeWeil.Money.payLeft _ _ _ qq325 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq324)
                                         have qq330 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq231) _ (HeckeWeil.Money.payLeaf 0 1 qq20)
                                         have qq331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq2) _ qq330
                                         have qq332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq20) _ (HeckeWeil.Money.payLeaf 1 1 qq231)
                                         have qq333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq2) _ qq332
                                         have qq338 := fun (qq327 : qq231 = qq20) (qq328 : qq231 ≤ qq2) => have qq334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq331 qq333 (HeckeWeil.Money.flipEq _ _ qq327) :); have qq337 := (fun
                                           (qq329 : qq2 < qq20) => have qq335 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq231 qq2 qq333 (@HeckeWeil.Money.payLeft 1 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 1 1 qq2)) qq328)
                                           (@HeckeWeil.Money.payLt 0 _ _ _ qq2 qq20 (@HeckeWeil.Money.payLeft 1 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 1 1 qq2)) qq331 qq329) :); (HeckeWeil.Money.crash _
                                           (HeckeWeil.Money.stepLT _ _ _ qq334 qq335) :) :); (HeckeWeil.Money.refuteLt _ _ qq337 :)
                                         have qq339 := HeckeWeil.Money.protectCut _ qq338 (HeckeWeil.Money.DB.rpLog _ _ _ qq265 qq266) (HeckeWeil.Money.DB.logPosLe _ _ qq267 qq272)
                                         have qq342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375699400000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq14 _ qq80)
                                         have qq343 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq342
                                         have qq344 := HeckeWeil.Money.payLeft _ _ _ qq325 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq343)
                                         have qq345 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375699400000 40960000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq346 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq15 _ qq345)
                                         have qq347 := HeckeWeil.Money.payLeft _ _ _ qq325 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq346)
                                         let qq348 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375740360000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq15) + qq32
                                         have qq349 := HeckeWeil.Money.payScale 20480000 2
                                           (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375699400000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq15) + qq32 + qq325) (qq348 + qq325) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq347
                                         have qq350 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq349 (@HeckeWeil.Money.payRight 20480000 qq325 _ qq348 _ (@HeckeWeil.Money.payLeft 20480000 _ qq27 _ _
                                           (@HeckeWeil.Money.payLeft 20480000 _ qq23 qq26 _ (HeckeWeil.Money.payLeft _ _ _ qq22 _ qq216))))
                                         have qq351 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq357 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                         have qq361 := fun (qq352 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq353 : HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                           (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                           (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq352 :); have qq356 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _
                                           (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq353 :);
                                           have qq360 := (fun (qq354 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq358 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                           (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq357 qq354 :); have qq359 := (HeckeWeil.Money.stepTT _ _ _ qq355
                                           (HeckeWeil.Money.stepTT _ _ _ qq356 qq358) :); (HeckeWeil.Money.crash _ qq359 :) :); (HeckeWeil.Money.refuteLt _ _ qq360 :)
                                         have qq362 := HeckeWeil.Money.protectCut _ qq361 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                         have qq363 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                           (HeckeWeil.Money.Bridge.dyadic _ _ _ qq351 2) HeckeWeil.Money.DB.onePos qq362
                                         have qq364 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq344 qq350 qq363
                                         have qq365 := HeckeWeil.Money.payLeaf 225280000 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         have qq366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq365
                                         have qq367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq366
                                         have qq368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq367
                                         have qq369 := HeckeWeil.Money.payRight _ _ _ qq348 _ (HeckeWeil.Money.payRight _ _ _ qq27 _ qq368)
                                         let qq370 := qq348 + qq28
                                         have qq371 := HeckeWeil.Money.payScale 45000 4096 qq370 (qq348 + (qq27 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 20480000
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq369
                                         have qq372 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990375740360000 855990000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq373 := HeckeWeil.Money.payRight _ _ _
                                           (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993328999802876 1 + HeckeWeil.Money.scale 20480000
                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq15 _ qq372)
                                         have qq374 := HeckeWeil.Money.payLeft _ _ _ qq28 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq373)
                                         have qq375 := HeckeWeil.Money.payScale 45000 19022 qq370 qq33 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq374
                                         have qq376 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                         have qq377 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq371 qq375 qq376
                                         have qq381 := fun (qq1 : ¬L u * r0 ≤ L u ^ 2) => have qq193 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq192 qq1) :); have qq194 := (HeckeWeil.Money.stepLT _ _ _
                                           (HeckeWeil.Money.DB.evenNN qq3 1) qq193 :); have qq195 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq194) :);
                                           have qq196 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq162 qq173 qq195 :); have qq213 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq2)
                                           (HeckeWeil.Money.protectCut _ qq212 qq194) :); have qq214 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq213) :); have qq215 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq202 qq206) (@HeckeWeil.Money.payLeft 40960000 _ _ qq161 qq4 (@HeckeWeil.Money.payRight 40960000 _ _ qq201 qq4
                                           (@HeckeWeil.Money.payLeft 40960000 qq30 qq31 qq170 qq4 qq5))) qq214 :); have qq275 := (HeckeWeil.Money.protectCut _ qq263 qq264 (HeckeWeil.Money.DB.rpLog _ _ _ qq265 qq266) qq193
                                           (HeckeWeil.Money.DB.evenPos _ 2 qq213) qq274 :); have qq276 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq275) :); have qq277 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq224
                                           (HeckeWeil.Money.payRight _ _ _ qq221 _ qq226) qq276 :); have qq304 := (HeckeWeil.Money.stepLT _ _ _ qq277 (HeckeWeil.Money.stepTT _ _ _ qq290 qq303) :); have qq305 := (HeckeWeil.Money.stepLT _ _ _
                                           (HeckeWeil.Money.stepLL _ _ _ qq196 qq215) qq304 :); have qq320 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.evenPos _ 2 qq213) qq193 :); have qq321 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (HeckeWeil.Money.payLeft _ _ _ qq318 _ qq317) (HeckeWeil.Money.payLeft _ _ _ qq318 _ qq319) qq320 :); have qq340 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq20) _ _ _
                                           (HeckeWeil.Money.Bridge.right qq2) qq275 qq339 :); have qq341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ qq318 _ qq21 (@HeckeWeil.Money.payLeft 20480000 _ _ _ qq21
                                           (@HeckeWeil.Money.payLeft 20480000 _ qq281 qq26 qq21 qq225))) qq326 qq340 :); have qq378 := (HeckeWeil.Money.stepLL _ _ _ qq341 (HeckeWeil.Money.stepLL _ _ _ qq364 qq377) :);
                                           have qq379 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq316 qq321) qq378 :); have qq380 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq86 qq158)
                                           (HeckeWeil.Money.stepTT _ _ _ qq305 qq379) :); (HeckeWeil.Money.crash _ qq380 :)
                                         exact Classical.byContradiction qq381)) (by positivity)
  have hb : (u.L * r0 + 1) / N ≤ α / 2 := by
    rw [div_le_div_iff₀ hN' (by norm_num), mul_comm α]
    exact le_trans (by (set_option backward.isDefEq.respectTransparency false in
                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let qq3 := (L u * r0 + 1) * 2
                        let qq4 : ℝ := Nat.cast (r u)
                        let qq5 := Real.log qq4
                        have qq6 := HeckeWeil.Money.payRight _ _ _
                          (HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999795200000000000000000000000000000000000000000000000000139379657490816394634598239204052259412377600000000000 1) _
                          (HeckeWeil.Money.payLeaf 0 409600000000000 qq5)
                        let qq7 := scale q
                        let qq8 := (Nat.cast J)⁻¹ * (qq7 * (Nat.cast n * qq5))
                        let qq9 := HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0 * qq8
                        let qq10 := HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 qq9 + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        let qq11 := HeckeWeil.Money.scale 892029807941224925661428730905934460239216639868927999999999999999999999999999999999999999999999992112422669837465664322461961285073840915979487733159605760000000000000000000000 qq8 + qq10
                        let qq12 := qq4 ^ 100
                        let qq13 := HeckeWeil.Money.scale 4096000000000 (Real.log qq12)
                        let qq14 := HeckeWeil.Money.scale 20480000 (Real.log (qq12 ^ 200000))
                        let qq15 := Real.log qq5
                        let qq16 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377600000000000 qq15
                        let qq17 := qq14 + qq16
                        let qq18 := qq13 + qq17
                        let qq19 := HeckeWeil.Money.scale 17979975816315314907863172857322741464196710401640130000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                          (Real.log 1) + qq18
                        have qq20 := HeckeWeil.Money.payLeft _ _ _ qq19 _ (HeckeWeil.Money.payLeft _ _ _ qq11 _ qq6)
                        let qq21 := HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0 * qq5
                        let qq22 := Real.log qq21
                        let qq23 := HeckeWeil.Money.scale 20480000 qq22
                        let qq24 := qq21 + 1
                        let qq25 := HeckeWeil.Money.NormLemma.qp 1 0 * qq24
                        let qq26 := Real.log qq25
                        let qq27 := HeckeWeil.Money.scale 20480000 qq26
                        let qq28 := Real.log qq24
                        let qq29 := HeckeWeil.Money.scale 20480000 qq28 + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        let qq30 := qq27 + qq29
                        let qq31 := qq23 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0)) + qq30
                        let qq32 : ℝ := Nat.cast u.t
                        let qq33 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq32
                        let qq34 := Real.log qq33
                        let qq35 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 qq34
                        let qq36 := Real.log qq32
                        let qq37 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 qq36
                        let qq38 := qq35 + qq37
                        let qq39 := qq38 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 225280000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))))
                        let qq40 := qq31 + qq39
                        let qq41 := HeckeWeil.Money.scale 0 qq5
                        let qq42 := HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999795200000000000000000000000000000000000000000000000000139379657490816394634598239204052259412377600000000000 1 + qq41
                        let qq43 := qq42 + qq11
                        let qq44 := HeckeWeil.Money.scale 409600000000000 qq5
                        let qq45 := HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999795200000000000000000000000000000000000000000000000000139379657490816394634598239204052259412377600000000000 1 + qq44 + qq11 + qq19 + qq40
                        have qq46 := HeckeWeil.Money.payScale 4096000000000 100 (qq43 + qq19 + qq40) qq45 qq5 (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq20)
                        have qq47 := HeckeWeil.Money.payLeaf 4096000000000 4096000000000 (Real.log qq12)
                        have qq48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710401640130000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq47)
                        have qq49 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payRight _ _ _ qq43 _ qq48)
                        have qq50 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq4 100)
                        have qq51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710401640130000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 20480000 qq17 _ qq13 _
                          (@HeckeWeil.Money.payLeft 20480000 qq14 _ qq16 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                        have qq52 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payRight _ _ _ qq43 _ qq51)
                        have qq53 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 20480000 200000 _ _ _ qq49) qq52 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.powLog qq12 200000))
                        have qq54 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq46 qq49 qq50) qq53
                        let qq55 := HeckeWeil.Money.scale 40960000 (Real.log (qq12 ^ 200000))
                        let qq56 := qq13 + (qq55 + qq16)
                        let qq57 := HeckeWeil.Money.scale 17979975816315314907863172857322741464196710401640130000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                          (Real.log 1) + qq56
                        have qq58 := HeckeWeil.Money.payLeft _ _ _ qq57 _
                          (@HeckeWeil.Money.payRight 892029807941224925661428730905934460239216639868927999999999999999999999999999999999999999999999992112422669837465664322461961285073840915979487733159605760000000000000000000000 _ qq11 qq42 qq8
                          (@HeckeWeil.Money.payLeft 892029807941224925661428730905934460239216639868927999999999999999999999999999999999999999999999992112422669837465664322461961285073840915979487733159605760000000000000000000000 _ _ qq10 qq8
                          (@HeckeWeil.Money.payLeaf 0 892029807941224925661428730905934460239216639868927999999999999999999999999999999999999999999999992112422669837465664322461961285073840915979487733159605760000000000000000000000 qq8)))
                        let qq59 := HeckeWeil.Money.scale 0 qq8
                        let qq60 := qq59 + qq10
                        let qq61 := qq42 + qq60 + qq57 + qq40
                        have qq62 := HeckeWeil.Money.payScale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 640000000000000000000000 qq61
                          (qq43 + qq57 + qq40) qq8 (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq58)
                        have qq63 := HeckeWeil.Money.payRight _ _ _ qq42 _
                          (@HeckeWeil.Money.payRight 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 qq10 _ qq59 qq9
                          (@HeckeWeil.Money.payLeft 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 _ _ _ qq9
                          (@HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 qq9)))
                        have qq64 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq57 _ qq63)
                        let qq65 := HeckeWeil.Money.scale 2787593149816327892691964784081045188247551999590399999999999999999999999999999999999999999999999975351320843242080201007693629015855752862435899166123768 qq9
                        let qq66 := qq59 + (qq65 + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                        let qq67 := qq42 + qq66 + qq57 + qq40
                        have qq68 := HeckeWeil.Money.payScale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 1 qq61 qq67 qq9 qq64
                        have qq69 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq62 qq68 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 639999999999999999999999 0 qq8))
                        have qq70 := HeckeWeil.Money.payLeft _ _ _ qq57 _
                          (@HeckeWeil.Money.payLeft 1393796574908163946345982392040522594123775999795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq42 qq66 _
                          (@HeckeWeil.Money.payLeft 1393796574908163946345982392040522594123775999795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq41 _
                          (@HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 1393796574908163946345982392040522594123775999795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                        let qq71 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377600000000000 1 + qq41
                        let qq72 := qq71 + qq66
                        let qq73 := qq72 + qq57
                        let qq74 := qq73 + qq40
                        have qq75 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599979520000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq74 qq67 1
                          (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq70)
                        have qq76 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        have qq77 := HeckeWeil.Money.payRight _ _ _ qq59 _ (HeckeWeil.Money.payRight _ _ _ qq65 _ qq76)
                        have qq78 := HeckeWeil.Money.payLeft _ _ _ qq57 _ (HeckeWeil.Money.payRight _ _ _ qq71 _ qq77)
                        have qq79 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599979520000 1 qq74 (qq71 + (qq59 + (qq65 + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq57 + qq40)
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq78)
                        have qq80 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq75 qq79 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                        have qq81 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        have qq82 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 225280000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq81
                        have qq83 := HeckeWeil.Money.payRight _ _ _ qq31 _ (HeckeWeil.Money.payRight _ _ _ qq38 _ qq82)
                        have qq84 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq78) (HeckeWeil.Money.payRight _ _ _ qq73 _ qq83) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                        have qq85 := HeckeWeil.Money.stepLL _ _ _ qq69 (HeckeWeil.Money.stepLL _ _ _ qq80 qq84)
                        have qq86 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599959040000 (Real.log 1)
                        have qq87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710401640130000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq86
                        have qq88 := HeckeWeil.Money.payRight _ _ _ qq72 _ (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq87)
                        let qq89 := qq38 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 225280000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))))
                        have qq90 := HeckeWeil.Money.payLeft _ _ _ (qq31 + qq89) _ qq88
                        have qq91 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 139379657490816394634598239204052259412377599959040000 _) qq90 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                        have qq92 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0))
                        have qq93 := HeckeWeil.Money.payLeft _ _ _ qq30 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq92)
                        let qq94 := qq72 + (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710401640130000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199938560000 (Real.log 1) + qq56)
                        have qq95 := HeckeWeil.Money.payRight _ _ _ qq94 _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq93)
                        have qq96 := HeckeWeil.Money.payLeaf 225280000 225280000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                        have qq97 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq96
                        have qq98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq97
                        let qq99 := qq23 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0))
                        let qq100 := qq99 + qq30
                        have qq101 := HeckeWeil.Money.payRight _ _ _ qq100 _ (HeckeWeil.Money.payRight _ _ _ qq38 _ qq98)
                        let qq102 := qq38 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))))
                        let qq103 := qq100 + qq102
                        let qq104 := qq94 + qq103
                        have qq105 := HeckeWeil.Money.payScale 20480000 11 (qq94 + (qq100 + qq89)) qq104 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq94 _ qq101)
                        have qq106 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))
                        have qq107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq106
                        have qq108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq107
                        have qq109 := HeckeWeil.Money.payRight _ _ _ qq100 _ (HeckeWeil.Money.payRight _ _ _ qq38 _ qq108)
                        have qq110 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq105 (HeckeWeil.Money.payRight _ _ _ qq94 _ qq109)
                        have qq111 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq95 qq110 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 639999999999999999999999 24 11 268435455 rfl))
                        have qq112 := HeckeWeil.Money.payLeaf 17979975816315314907863172857322741464196710401640130000 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199938560000 (Real.log 1)) _ qq112
                        have qq114 := HeckeWeil.Money.payRight _ _ _ qq72 _ (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq113)
                        have qq115 := HeckeWeil.Money.payScale 20480000 28 qq104 (qq72 + (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710402213570000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199938560000 (Real.log 1) + qq56) + qq103) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq114)
                        have qq116 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199938560000 20480000 (Real.log 1)
                        have qq117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710402213570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq116
                        have qq118 := HeckeWeil.Money.payRight _ _ _ qq72 _ (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq117)
                        have qq119 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq115 (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq118)
                        have qq120 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq94 _ qq109) qq119 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 268435455 1 28 0 rfl))
                        have qq121 := HeckeWeil.Money.payLeft _ _ _ qq102 _ (@HeckeWeil.Money.payRight 20480000 _ qq30 qq99 qq26 (@HeckeWeil.Money.payLeft 20480000 _ qq27 qq29 qq26 (@HeckeWeil.Money.payLeaf 0 20480000 qq26)))
                        have qq122 := HeckeWeil.Money.payRight _ _ _ (qq72 + (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710402213570000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1) + qq56)) _ qq121
                        have qq123 := HeckeWeil.Money.payLeaf 17979975816315314907863172857322741464196710402213570000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq124 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _ qq123
                        have qq125 := HeckeWeil.Money.payRight _ _ _ qq72 _ (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq124)
                        let qq126 := HeckeWeil.Money.scale 0 qq26
                        have qq127 := HeckeWeil.Money.payLeft _ _ _ (qq99 + (qq126 + qq29) + qq102) _ qq125
                        have qq128 := HeckeWeil.Money.payRight _ _ _ qq99 _ (@HeckeWeil.Money.payRight 20480000 qq29 _ qq126 qq28 (@HeckeWeil.Money.payLeft 20480000 _ _ _ qq28 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq28)))
                        let qq129 := qq72 + (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710402234050000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1) + qq56)
                        have qq130 := HeckeWeil.Money.payRight _ _ _ qq129 _ (HeckeWeil.Money.payLeft _ _ _ qq102 _ qq128)
                        have qq131 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.qp_nat 99)
                        have qq132 := HeckeWeil.Money.NormLemma.ticomm qq5 (HeckeWeil.Money.NormLemma.qp 99 0)
                        have qq133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have qq134 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                        have qq135 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                        have qq136 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                        have qq137 := HeckeWeil.Money.NormLemma.tr _ _ _ qq134 (HeckeWeil.Money.NormLemma.tr _ _ _ qq135 qq136)
                        have qq138 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq137
                        have qq139 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq138
                        have qq140 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                        have qq141 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq139 qq140)
                        have qq142 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) qq141
                        have qq143 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                        have qq144 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq131 qq132) (HeckeWeil.Money.NormLemma.tr _ _ _ qq142 qq143)
                        have qq145 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) qq5 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)
                        have qq146 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) (@HeckeWeil.Money.NormLemma.tr _ _ qq21
                          (@HeckeWeil.Money.NormLemma.tiass' _ _ qq5) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq5 qq5 (@HeckeWeil.Money.NormLemma.qp_mul 99 0 6399999999999999999999 0 639999999999999999999999 0 rfl)
                          (HeckeWeil.Money.NormLemma.rr qq5)))
                        have qq147 := HeckeWeil.Money.NormLemma.tr _ _ _ qq144 (HeckeWeil.Money.NormLemma.tr _ _ _ qq145 qq146)
                        have qq148 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq147 (HeckeWeil.Money.NormLemma.rr 1)
                        have qq149 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq148 (HeckeWeil.Money.NormLemma.qp_nat 1)
                        have qq150 := HeckeWeil.Money.NormLemma.ticomm qq24 (HeckeWeil.Money.NormLemma.qp 1 0)
                        have qq151 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                        have qq152 := HeckeWeil.Money.NormLemma.tr _ _ _ qq151 (HeckeWeil.Money.NormLemma.rpnat qq4 99)
                        have qq153 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) qq152
                        have qq154 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                        have qq155 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
                        have qq156 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq154 qq155)
                        have qq157 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq153 qq156
                        have qq158 := HeckeWeil.Money.NormLemma.tr _ _ _ qq157 (HeckeWeil.Money.NormLemma.rpnat qq12 199999)
                        have qq159 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100) * A))) _ (HeckeWeil.Money.Translate.rpowN (P u) (100 * A)) qq158
                        have qq160 := HeckeWeil.Money.Translate.r_le qq3 _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq149 qq150) qq159
                        have qq165 := HeckeWeil.Money.payLeaf 0 139379657490816394634598239204052259412377599979520000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        let qq166 := HeckeWeil.Money.scale 40960000 qq28
                        have qq167 := HeckeWeil.Money.payRight _ _ _ qq126 _ (HeckeWeil.Money.payRight _ _ _ qq166 _ qq165)
                        let qq168 := HeckeWeil.Money.scale 0 qq36
                        have qq169 := HeckeWeil.Money.payLeft _ _ _ (qq35 + qq168 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq99 _ qq167)
                        have qq170 := HeckeWeil.Money.payLeaf 0 139379657490816394634598239204052259412377599979520000 qq36
                        have qq171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq170)
                        let qq172 := qq166 + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        have qq173 := HeckeWeil.Money.payRight _ _ _ (qq99 + (qq126 + qq172)) _ qq171
                        have qq174 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq129 _ qq169) (HeckeWeil.Money.payRight _ _ _ qq129 _ qq173)
                        have qq175 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000 qq34
                        have qq176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq168 _ qq175)
                        let qq177 := qq166 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        let qq178 := qq126 + qq177
                        have qq179 := HeckeWeil.Money.payRight _ _ _ (qq99 + qq178) _ qq176
                        have qq188 := fun (qq180 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq181 : HeckeWeil.Money.scale 10000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq183 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                          (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq180 :);
                          have qq184 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                          (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq181 :); have qq187 := (fun (qq182 : Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq185 := (HeckeWeil.Money.stepTL _ _ _ qq184 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                          (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq182) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq183 qq185) :) :); (HeckeWeil.Money.refuteLe _ _ qq187 :)
                        have qq189 := HeckeWeil.Money.protectCut _ qq188 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                        have qq190 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                          (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                        have qq191 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq190
                        have qq192 := HeckeWeil.Money.NormLemma.tr _ _ _ qq191 (@HeckeWeil.Money.NormLemma.ti1' _)
                        have qq193 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq192
                        have qq194 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq193) (HeckeWeil.Money.NormLemma.rr qq32)
                        have qq195 := HeckeWeil.Money.Translate.yes _ _ qq194 (t_big u)
                        have qq196 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq195
                        have qq197 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq189 qq196)
                        have qq198 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq174 (HeckeWeil.Money.payRight _ _ _ qq129 _ qq179) (HeckeWeil.Money.flipEq _ _ qq197)
                        let qq202 := HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 qq34
                        let qq203 := qq202 + qq168
                        let qq204 := qq203 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))))
                        have qq205 := HeckeWeil.Money.payLeft _ _ _ qq204 _ (@HeckeWeil.Money.payLeft 20480000 _ qq99 qq178 qq22 (@HeckeWeil.Money.payLeft 20480000 _ qq23 _ qq22 (@HeckeWeil.Money.payLeaf 0 20480000 qq22)))
                        let qq206 := HeckeWeil.Money.scale 0 qq22
                        have qq207 := HeckeWeil.Money.payLeft _ _ _ qq178 _ (HeckeWeil.Money.payRight _ _ _ qq206 _ qq92)
                        have qq208 := HeckeWeil.Money.payRight _ _ _ qq129 _ (HeckeWeil.Money.payLeft _ _ _ qq204 _ qq207)
                        have qq209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710402234050000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 20480000 _ _ qq13 qq15
                          (@HeckeWeil.Money.payRight 20480000 qq16 _ qq55 qq15 (@HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 20480000 qq15)))
                        let qq210 := qq206 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0))
                        let qq211 := qq210 + qq178
                        let qq212 := qq211 + qq204
                        have qq213 := HeckeWeil.Money.payLeft _ _ _ qq212 _ (HeckeWeil.Money.payRight _ _ _ qq72 _ qq209)
                        let qq215 := HeckeWeil.Money.scale 1 qq21
                        let qq216 := HeckeWeil.Money.scale 640000000000000000000000 qq5
                        let qq218 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq32)
                        let qq222 := HeckeWeil.Money.scale 640000000000000000000000 qq218
                        let qq223 := HeckeWeil.Money.scale 640000000000000000000000 qq33 + qq222
                        let qq224 := qq41 + qq215 + qq223
                        have qq225 := HeckeWeil.Money.payScale 1 640000000000000000000000 qq224 (qq216 + qq215 + qq223) qq5 (@HeckeWeil.Money.payLeft 640000000000000000000000 _ _ _ qq5
                          (@HeckeWeil.Money.payLeft 640000000000000000000000 qq41 qq216 qq215 qq5 (@HeckeWeil.Money.payLeaf 0 640000000000000000000000 qq5)))
                        let qq226 := HeckeWeil.Money.scale 2 qq21
                        let qq227 := qq41 + qq226
                        have qq228 := HeckeWeil.Money.payScale 1 1 qq224 (qq227 + qq223) qq21 (@HeckeWeil.Money.payLeft 1 _ _ qq223 qq21 (@HeckeWeil.Money.payRight 1 qq215 _ qq41 qq21 (@HeckeWeil.Money.payLeaf 1 1 qq21)))
                        have qq230 := HeckeWeil.Money.payLeaf 0 640000000000000000000000 qq33
                        have qq231 := HeckeWeil.Money.payRight _ _ _ qq227 _ (HeckeWeil.Money.payLeft _ _ _ qq222 _ qq230)
                        have qq232 := HeckeWeil.Money.payLeaf 640000000000000000000000 640000000000000000000000 qq218
                        let qq233 := HeckeWeil.Money.scale 0 qq33
                        have qq234 := HeckeWeil.Money.payRight _ _ _ qq227 _ (HeckeWeil.Money.payRight _ _ _ qq233 _ qq232)
                        have qq241 := fun (qq214 : qq215 = qq216) (qq217 : qq218 = qq33) (qq219 : qq218 ≤ qq5) (qq220 : 0 < qq33) => have qq229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq225 qq228 (HeckeWeil.Money.flipEq _ _ qq214) :);
                          have qq235 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq231 qq234 (HeckeWeil.Money.flipEq _ _ qq217) :); have qq236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq234
                          (@HeckeWeil.Money.payLeft 640000000000000000000000 qq227 _ _ qq5 (@HeckeWeil.Money.payLeft 640000000000000000000000 qq41 qq216 qq226 qq5 (@HeckeWeil.Money.payLeaf 0 640000000000000000000000 qq5))) qq219 :);
                          have qq240 := (fun (qq221 : qq21 ≤ 0) => have qq237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ qq223 qq21 (@HeckeWeil.Money.payRight 1 qq215 qq226 qq216 qq21
                          (@HeckeWeil.Money.payLeaf 1 1 qq21))) (@HeckeWeil.Money.payZero 1 _) qq221 :); have qq238 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 639999999999999999999999 _ _ _ _ qq33
                          (@HeckeWeil.Money.payZero 640000000000000000000000 _) (@HeckeWeil.Money.payRight 640000000000000000000000 _ qq223 _ qq33 (HeckeWeil.Money.payLeft _ _ _ qq222 _ qq230)) qq220) qq237 :);
                          have qq239 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq229 qq235) (HeckeWeil.Money.stepLT _ _ _ qq236 qq238) :); (HeckeWeil.Money.crash _ qq239 :) :); (HeckeWeil.Money.refuteLe _ _ qq240 :)
                        have qq242 := HeckeWeil.Money.DB.mulScale 639999999999999999999999 0 qq5
                        have qq243 := HeckeWeil.Money.NormLemma.ticomm qq32 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq244 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have qq245 := HeckeWeil.Money.DB.rpPos _ qq32 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have qq246 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq32)
                        have qq247 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq246
                        have qq248 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq247
                        have qq249 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq248
                        have qq250 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq249 (r_eq u))
                        have qq251 := HeckeWeil.Money.protectCut _ qq241 qq242 (HeckeWeil.Money.DB.rpLog _ _ _ qq243 qq244) (HeckeWeil.Money.DB.logPosLe _ _ qq245 qq250) (HeckeWeil.Money.DB.mulPP _ _ qq189 qq196)
                        have qq252 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq251)
                        have qq253 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq129 _ qq205) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq208 qq213) qq252
                        have qq254 := HeckeWeil.Money.payRight _ _ _ qq71 _
                          (@HeckeWeil.Money.payRight 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 qq10 _ qq59 qq9
                          (@HeckeWeil.Money.payLeft 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 _ qq65 _ qq9
                          (@HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 qq9)))
                        let qq255 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377600020480000 qq15
                        let qq256 := qq13 + (qq55 + qq255)
                        let qq257 := HeckeWeil.Money.scale 17979975816315314907863172857322741464196710402234050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000
                          (Real.log 1) + qq256
                        have qq258 := HeckeWeil.Money.payLeft _ _ _ qq212 _ (HeckeWeil.Money.payLeft _ _ _ qq257 _ qq254)
                        have qq259 := HeckeWeil.Money.payLeft _ _ _ qq257 _
                          (@HeckeWeil.Money.payLeft 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 qq71 _ qq60 _
                          (@HeckeWeil.Money.payLeft 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 _ _ qq41 _
                          (@HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 _)))
                        let qq260 := qq7 * Nat.cast n
                        have qq261 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 639999999999999999999999 0) qq5 qq260
                        have qq262 := HeckeWeil.Money.NormLemma.tr _ _ _ qq261 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq5 qq260)
                          (@HeckeWeil.Money.NormLemma.tiass qq7 _ qq5)))
                        have qq263 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm qq260 qq21) qq262
                        have qq264 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq21 (@HeckeWeil.Money.NormLemma.ticomm _ qq7) qq147) qq263
                        have qq265 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq264 (HeckeWeil.Money.NormLemma.rr ((Nat.cast J)⁻¹))
                        have qq266 := HeckeWeil.Money.NormLemma.tr _ _ _ qq265 (@HeckeWeil.Money.NormLemma.tr _ _ qq9 (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq8 (@HeckeWeil.Money.NormLemma.rr _)
                          (@HeckeWeil.Money.NormLemma.ticomm _ _)))
                        have qq267 := HeckeWeil.Money.Translate.rdiv (Nat.cast n * qq7 * (L u * r0)) (Nat.cast J)
                        have qq268 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast n * qq7 * (qq5 * 100 * (64 * OfScientific.ofScientific 1 false 20)) * (Nat.cast J)⁻¹) _ qq267 qq266
                        have qq269 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq268 (HeckeWeil.Money.NormLemma.rr 1)
                        have qq270 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq258 (HeckeWeil.Money.payLeft _ _ _ qq212 _ qq259) (HeckeWeil.Money.Translate.yes _ _ qq269 ha)
                        let qq271 := HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987815040079111856495138445053711980135843595549583061884 1 + qq41
                        let qq272 := qq271 + qq60
                        let qq273 := qq272 + qq257
                        let qq274 := qq211 + (qq203 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 225280000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)))))
                        let qq275 := qq273 + qq274
                        have qq276 := HeckeWeil.Money.payScale 55000 4096 qq275 (qq273 + qq212) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 225280000 _ qq212 _ _
                          (@HeckeWeil.Money.payRight 225280000 _ qq204 qq211 _ (@HeckeWeil.Money.payRight 225280000 _ _ qq203 _ qq98)))
                        have qq277 := HeckeWeil.Money.payLeaf 17979975816315314907863172857322741464196710402234050000 1046210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq278 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _ qq277
                        have qq279 := HeckeWeil.Money.payRight _ _ _ qq272 _ (HeckeWeil.Money.payLeft _ _ _ qq256 _ qq278)
                        let qq280 := qq272 + (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710403280260000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1) + qq256)
                        have qq281 := HeckeWeil.Money.payScale 55000 19022 qq275 (qq280 + qq274) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq274 _ qq279)
                        have qq282 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                        have qq283 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq276 qq281 qq282
                        have qq284 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 225280000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq202 _ qq170)
                        have qq285 := HeckeWeil.Money.payRight _ _ _ qq280 _ (HeckeWeil.Money.payRight _ _ _ qq211 _ qq284)
                        have qq286 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ qq274 qq280 _
                          (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ _ qq211 _ (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ _ qq203 _ qq82))) qq285
                          (@HeckeWeil.Money.DB.logPosLe _ qq32 (@Real.exp_pos _) qq195)
                        have qq287 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710403280260000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 20480000 _ _ qq13 _
                          (@HeckeWeil.Money.payLeft 20480000 qq14 qq55 qq255 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                        let qq288 := qq202 + qq37 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 225280000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))))
                        have qq289 := HeckeWeil.Money.payLeft _ _ _ (qq211 + qq288) _ (HeckeWeil.Money.payRight _ _ _ qq272 _ qq287)
                        have qq290 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (@HeckeWeil.Money.payRight 20480000 qq178 _ qq210 qq26 (@HeckeWeil.Money.payLeft 20480000 qq126 qq27 qq177 qq26 (@HeckeWeil.Money.payLeaf 0 20480000 qq26)))
                        let qq291 := HeckeWeil.Money.scale 17979975816315314907863172857322741464196710403280260000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000
                          (Real.log 1) + (qq13 + (qq14 + qq255))
                        have qq292 := HeckeWeil.Money.payRight _ _ _ (qq272 + qq291) _ qq290
                        have qq293 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ qq245 qq250)
                        have qq298 := HeckeWeil.Money.payRight _ _ _ qq271 _
                          (@HeckeWeil.Money.payLeft 892029807941224925661428730905934460239216639868927999999999999999999999999999999999999999999999992112422669837465664322461961285073840915979487733159605760000000000000000000000 qq59 _ qq10 qq8
                          (@HeckeWeil.Money.payLeaf 0 892029807941224925661428730905934460239216639868927999999999999999999999999999999999999999999999992112422669837465664322461961285073840915979487733159605760000000000000000000000 qq8))
                        let qq299 := qq210 + (qq27 + qq177)
                        have qq300 := HeckeWeil.Money.payLeft _ _ _ (qq299 + qq288) _ (HeckeWeil.Money.payLeft _ _ _ qq291 _ qq298)
                        have qq301 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (Nat.cast J)) hJ'
                        have qq307 := fun (qq302 : 0 < qq260) (qq303 : 0 ≤ qq7) => have qq306 := (fun (qq304 : @LE.le ℝ _ (Nat.cast n) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq303 qq304) qq302 :);
                          (HeckeWeil.Money.refuteLe _ _ qq306 :)
                        have qq313 := fun (qq308 : 0 < α * qq260) (qq309 : 0 ≤ α) => have qq312 := (fun (qq310 : qq260 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq309 qq310) qq308 :);
                          (HeckeWeil.Money.refuteLe _ _ qq312 :)
                        have qq314 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast n) qq7
                        have qq315 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq314 (HeckeWeil.Money.NormLemma.rr α)
                        have qq316 := HeckeWeil.Money.NormLemma.tr _ _ _ qq315 (HeckeWeil.Money.NormLemma.ticomm qq260 α)
                        have qq317 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq316
                        have qq318 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0) (HeckeWeil.Money.Translate.yes _ _ qq317 hn)
                        have qq324 := fun (qq319 : 0 ≤ α * Nat.cast N) (qq320 : @LT.lt ℝ _ 0 (Nat.cast N)) => have qq323 := (fun (qq321 : α < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ qq321 qq320) qq319 :);
                          (HeckeWeil.Money.refuteLt _ _ qq323 :)
                        have qq325 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq12 100000) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ qq159 (@HeckeWeil.Money.NormLemma.ticomm _ α)) hN)
                        have qq326 := HeckeWeil.Money.protectCut _ qq313 qq318 (HeckeWeil.Money.protectCut _ qq324 qq325 hN')
                        have qq327 := HeckeWeil.Money.protectCut _ qq307 qq326 (HeckeWeil.Money.relax _ _ hs)
                        have qq330 := HeckeWeil.Money.DB.scaleSame 639999999999999999999999 0 qq5
                        have qq333 := fun (qq328 : 0 < qq21) => have qq332 := (fun (qq329 : qq5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np qq330 qq329) qq328 :); (HeckeWeil.Money.refuteLe _ _ qq332 :)
                        have qq334 := HeckeWeil.Money.DB.mulPP _ _ qq327 (HeckeWeil.Money.protectCut _ qq333 qq251)
                        have qq335 := HeckeWeil.Money.DB.mulPP _ _ qq301 (HeckeWeil.Money.DB.mulPP _ _ hs qq334)
                        have qq336 := HeckeWeil.Money.payLt _ _ _ _ _ _
                          (@HeckeWeil.Money.payZero 892029807941224925661428730905934460239216639868927999999999999999999999999999999999999999999999992112422669837465664322461961285073840915979487733159605760000000000000000000000 _) qq300 qq335
                        have qq337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 225280000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq37 _ qq175)
                        let qq338 := qq271 + qq11
                        have qq339 := HeckeWeil.Money.payRight _ _ _ (qq338 + qq291) _ (HeckeWeil.Money.payRight _ _ _ qq299 _ qq337)
                        have qq340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710403280260000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _
                          (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ _ qq13 qq15 (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 qq255 _ qq14 qq15
                          (@HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600020480000 139379657490816394634598239204052259412377599979520000 qq15)))
                        let qq341 := qq299 + qq39
                        have qq342 := HeckeWeil.Money.payLeft _ _ _ qq341 _ (HeckeWeil.Money.payRight _ _ _ qq338 _ qq340)
                        have qq346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq218) _ (HeckeWeil.Money.payLeaf 0 1 qq33)
                        have qq347 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq346
                        have qq348 := HeckeWeil.Money.payRight _ _ _ qq233 _ (HeckeWeil.Money.payLeaf 1 1 qq218)
                        have qq349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq348
                        have qq354 := fun (qq343 : qq218 = qq33) (qq344 : qq218 ≤ qq5) => have qq350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq347 qq349 (HeckeWeil.Money.flipEq _ _ qq343) :); have qq353 := (fun (qq345 : qq5 < qq33) =>
                          have qq351 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq218 qq5 qq349 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq344) (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq33
                          (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq347 qq345) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq350 qq351) :) :); (HeckeWeil.Money.refuteLt _ _ qq353 :)
                        have qq355 := HeckeWeil.Money.protectCut _ qq354 (HeckeWeil.Money.DB.rpLog _ _ _ qq243 qq244) (HeckeWeil.Money.DB.logPosLe _ _ qq245 qq250)
                        have qq356 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq33) _ _ _ (HeckeWeil.Money.Bridge.right qq5) (HeckeWeil.Money.DB.mulPP _ _ qq189 qq196) qq355
                        have qq357 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq339 qq342 qq356
                        have qq358 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000 (Real.log 1)
                        have qq359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710403280260000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq358
                        let qq360 := qq13 + (qq14 + HeckeWeil.Money.scale 278759314981632789269196478408104518824755200000000000 qq15)
                        have qq361 := HeckeWeil.Money.payRight _ _ _ qq338 _ (HeckeWeil.Money.payLeft _ _ _ qq360 _ qq359)
                        have qq362 := HeckeWeil.Money.payLeaf 17979975816315314907863172857322741464196710403280260000 139379657490816394634598239204052259412377599979520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq363 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ qq362
                        have qq364 := HeckeWeil.Money.payRight _ _ _ qq338 _ (HeckeWeil.Money.payLeft _ _ _ qq360 _ qq363)
                        let qq365 := qq338 + (HeckeWeil.Money.scale 18119355473806131302497771096526793723609088003259780000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1) + qq360)
                        have qq366 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599979520000 1 (qq338 + (HeckeWeil.Money.scale 17979975816315314907863172857322741464196710403280260000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1) + qq360) + qq341) (qq365 + qq341) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          (HeckeWeil.Money.payLeft _ _ _ qq341 _ qq364)
                        have qq367 := HeckeWeil.Money.payRight _ _ _ qq365 _ (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377599979520000 qq299 _ qq39 _
                          (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ _ qq210 _ (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 qq177 qq172 qq27 _
                          (HeckeWeil.Money.payRight _ _ _ qq166 _ qq165))))
                        have qq368 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        let qq374 := HeckeWeil.Money.scale 6931 1 + qq59
                        let qq375 := HeckeWeil.Money.scale 1931 qq9
                        let qq376 := qq375 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        let qq377 := qq374 + qq376
                        let qq378 := HeckeWeil.Money.scale 1235840000000000000000000000 qq8
                        have qq379 := HeckeWeil.Money.payScale 1931 640000000000000000000000 qq377 (HeckeWeil.Money.scale 6931 1 + qq378 + qq376) qq8 (@HeckeWeil.Money.payLeft 1235840000000000000000000000 _ _ _ qq8
                          (@HeckeWeil.Money.payRight 1235840000000000000000000000 qq59 _ _ qq8 (@HeckeWeil.Money.payLeaf 0 1235840000000000000000000000 qq8)))
                        have qq380 := HeckeWeil.Money.payScale 1931 1 qq377 (qq374 + (HeckeWeil.Money.scale 3862 qq9 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq9
                          (@HeckeWeil.Money.payRight 1931 qq376 _ qq374 qq9 (@HeckeWeil.Money.payLeft 1931 qq375 _ _ qq9 (@HeckeWeil.Money.payLeaf 1931 1931 qq9)))
                        let qq383 := HeckeWeil.Money.scale 1931 1 + qq59
                        let qq384 := qq383 + qq376
                        have qq385 := HeckeWeil.Money.payScale 1 6931 qq384 (HeckeWeil.Money.scale 8862 1 + qq59 + qq376) 1 (@HeckeWeil.Money.payLeft 6931 _ _ qq376 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq59 _
                          (@HeckeWeil.Money.payLeaf 1931 6931 _)))
                        let qq386 := qq375 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq387 := HeckeWeil.Money.payScale 1 10000 qq384 (qq383 + qq386) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 10000 qq376 _ qq383 _ (@HeckeWeil.Money.payRight 10000 _ _ qq375 _
                          (@HeckeWeil.Money.payLeaf 10000 10000 _)))
                        let qq390 := HeckeWeil.Money.scale 1931 1 + qq378
                        have qq391 := HeckeWeil.Money.payScale 5000 2 (qq390 + qq376) (qq390 + qq386) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 10000 qq376 qq386 _ _
                          (@HeckeWeil.Money.payRight 10000 _ _ qq375 _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
                        have qq396 := fun (qq369 : HeckeWeil.Money.scale 1 qq9 = HeckeWeil.Money.scale 640000000000000000000000 qq8) (qq370 : qq9 ≤ 1) (qq371 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0))) (qq372 : 0 < qq8) => have qq381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq379 qq380 (@HeckeWeil.Money.flipEq _ _ qq369) :); have qq382 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                          (@HeckeWeil.Money.payRight 1931 qq376 _ qq374 qq9 (@HeckeWeil.Money.payLeft 1931 qq375 _ _ qq9 (@HeckeWeil.Money.payLeaf 1931 1931 qq9))) (@HeckeWeil.Money.payLeft 1931 qq374 _ qq376 _
                          (@HeckeWeil.Money.payLeft 1931 _ _ qq59 _ (@HeckeWeil.Money.payLeaf 6931 1931 _))) qq370 :); have qq388 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq385 qq387 qq371 :); have qq389 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                          (@HeckeWeil.Money.payZero 1235840000000000000000000000 _) (@HeckeWeil.Money.payLeft 1235840000000000000000000000 qq383 _ qq386 qq8 (@HeckeWeil.Money.payRight 1235840000000000000000000000 qq59 qq378 _ qq8
                          (@HeckeWeil.Money.payLeaf 0 1235840000000000000000000000 qq8))) qq372 :); have qq395 := (fun (qq373 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                          have qq392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq391 (@HeckeWeil.Money.payLeft 5000 qq390 _ qq376 _ (@HeckeWeil.Money.payLeft 5000 _ _ qq378 _ (@HeckeWeil.Money.payLeaf 1931 5000 _))) qq373 :);
                          have qq393 := (HeckeWeil.Money.stepTT _ _ _ qq388 (HeckeWeil.Money.stepTL _ _ _ qq389 qq392) :); have qq394 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq381 qq382) qq393 :);
                          (HeckeWeil.Money.crash _ qq394 :) :); (HeckeWeil.Money.refuteLe _ _ qq395 :)
                        have qq397 := HeckeWeil.Money.DB.mulScale 639999999999999999999999 0 qq8
                        have qq398 := HeckeWeil.Money.protectCut _ qq396 qq397 (HeckeWeil.Money.Translate.yes _ _ qq269 ha) HeckeWeil.Money.LogConst.lower qq335
                        have qq399 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                          (HeckeWeil.Money.Bridge.dyadic _ _ _ qq368 1) HeckeWeil.Money.DB.onePos qq398
                        have qq400 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq341 _ qq361) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq366 qq367) qq399
                        have qq401 := HeckeWeil.Money.stepTT _ _ _ qq336 (HeckeWeil.Money.stepLT _ _ _ qq357 qq400)
                        have qq402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35959951632630629815726345714645482928393420803259780000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _
                          (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377600000000000 qq17 _ qq13 qq15 (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377600000000000 qq16 _ qq14 qq15
                          (@HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 139379657490816394634598239204052259412377600000000000 qq15)))
                        let qq403 := HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 1 + qq41 + qq11
                        let qq404 := qq210 + (qq27 + qq172) + qq39
                        have qq405 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payRight _ _ _ qq403 _ qq402)
                        let qq406 := HeckeWeil.Money.scale 35959951632630629815726345714645482928393420803259780000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                          (Real.log 1) + qq360
                        have qq407 := HeckeWeil.Money.payLeft _ _ _ qq406 _ (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377600000000000 _ qq271 qq11 _
                          (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377600000000000 _ _ qq41 _
                          (@HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 139379657490816394634598239204052259412377600000000000 _)))
                        have qq408 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq405 (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq407)
                        have qq409 := HeckeWeil.Money.payLeaf 18119355473806131302497771096526793723609088003259780000 17840596158824498513228574618118689204784332800000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ qq409
                        have qq411 := HeckeWeil.Money.payRight _ _ _ qq338 _ (HeckeWeil.Money.payLeft _ _ _ qq360 _ qq410)
                        let qq412 := qq365 + qq404
                        have qq413 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377600000000000 128 qq412 (qq338 + qq406 + qq404) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq411)
                        have qq414 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq408 (HeckeWeil.Money.payNeg _ _ _ _ qq413)
                        let qq415 := HeckeWeil.Money.scale 35959951632630629815726345714645482928393420803259780000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                          (Real.log 1) + qq18
                        let qq416 := qq15 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq417 := HeckeWeil.Money.payScale 409600000000000 340282366920938463463374607431768211456 (qq403 + qq415 + qq404) qq412 qq416 qq414
                        have qq418 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (@HeckeWeil.Money.payLeft 409600000000000 qq403 _ qq415 qq5 (@HeckeWeil.Money.payLeft 409600000000000 _ _ qq11 qq5
                          (@HeckeWeil.Money.payRight 409600000000000 qq41 qq44 _ qq5 (HeckeWeil.Money.payLeaf 0 409600000000000 qq5))))
                        have qq419 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq5) 128 (HeckeWeil.Money.protectCut _ qq333 qq251)
                        have qq420 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq417 qq418 qq419
                        have qq421 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                          (HeckeWeil.Money.payLeaf 20480000 20480000 qq28)
                        have qq422 := HeckeWeil.Money.payRight _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq27 _ qq421)
                        let qq423 := HeckeWeil.Money.scale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 1 + qq44 + qq11
                        let qq424 := qq423 + qq415
                        have qq425 := HeckeWeil.Money.payRight _ _ _ qq424 _ (HeckeWeil.Money.payLeft _ _ _ qq39 _ qq422)
                        have qq426 := HeckeWeil.Money.payLeaf 35959951632630629815726345714645482928393420803259780000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq427 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ qq426
                        have qq428 := HeckeWeil.Money.payRight _ _ _ qq423 _ (HeckeWeil.Money.payLeft _ _ _ qq18 _ qq427)
                        let qq429 := qq210 + qq30 + qq39
                        let qq430 := qq423 + (HeckeWeil.Money.scale 35959951632630629815726345714645482928393420803280260000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1) + qq18)
                        have qq431 := HeckeWeil.Money.payScale 20480000 1 (qq424 + qq429) (qq430 + qq429) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq429 _ qq428)
                        have qq432 := HeckeWeil.Money.payLeft _ _ _ qq39 _ (@HeckeWeil.Money.payLeft 20480000 qq210 _ qq30 qq22 (@HeckeWeil.Money.payLeft 20480000 qq206 qq23 _ qq22 (@HeckeWeil.Money.payLeaf 0 20480000 qq22)))
                        have qq433 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq431 (HeckeWeil.Money.payRight _ _ _ qq430 _ qq432)
                        have qq438 := fun (qq434 : 0 < qq25) => have qq437 := (fun (qq435 : qq24 ≤ 0) => have qq436 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 qq24) qq435 :);
                          (HeckeWeil.Money.absurdLe _ _ qq436 qq434 :) :); (HeckeWeil.Money.refuteLe _ _ qq437 :)
                        have qq454 := HeckeWeil.Money.payLeaf 0 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361280000000000000000000000 qq5
                        let qq455 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504 qq21
                        have qq456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000212676479325586539664609129644855132160000 1) _
                          (HeckeWeil.Money.payLeft _ _ _ qq455 _ qq454)
                        let qq457 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 qq24 + HeckeWeil.Money.scale 212676479325586539664609129644855132160000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        let qq458 := HeckeWeil.Money.scale 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq33
                        let qq459 := HeckeWeil.Money.scale 27435265833000663616734577724186312048640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq458
                        let qq460 := qq457 + qq459
                        let qq461 := HeckeWeil.Money.scale 212676479325586539664609129644855132160000 qq15
                        let qq462 := HeckeWeil.Money.scale 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq218
                        let qq463 := qq461 + qq462
                        let qq464 := HeckeWeil.Money.scale 212676479325586539664609129644855132160000 (Real.log 1) + qq463
                        let qq465 := HeckeWeil.Money.scale 212676479325586539664609129644855132160000 qq34
                        let qq466 := HeckeWeil.Money.scale 212676479325586539664609129644855132160000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq465
                        let qq467 := HeckeWeil.Money.scale 212676479325586539664609129644855132160000 qq36
                        let qq468 := qq467 + HeckeWeil.Money.scale 212676479325586539664609129644855132160000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        let qq469 := qq466 + qq468
                        let qq470 := qq464 + qq469
                        have qq471 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (HeckeWeil.Money.payLeft _ _ _ qq460 _ qq456)
                        let qq472 := HeckeWeil.Money.scale 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000212676479325586539664609129644855132160000 1 + (qq41 + qq455) + qq460 + qq470
                        let qq473 := HeckeWeil.Money.scale 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361280000000000000000000000 qq5
                        let qq474 := qq473 + qq455
                        let qq475 := HeckeWeil.Money.scale 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000212676479325586539664609129644855132160000 1 + qq474 + qq460 + qq470
                        have qq476 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 640000000000000000000000 qq472 qq475 qq5 qq471
                        have qq477 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000212676479325586539664609129644855132160000 1) _
                          (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 qq455 _ qq41 qq21
                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 qq21))
                        have qq478 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (HeckeWeil.Money.payLeft _ _ _ qq460 _ qq477)
                        let qq479 := HeckeWeil.Money.scale 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000212676479325586539664609129644855132160000 1 + (qq41 + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999999999999999999999999999999999999999999999999999999999943583650611668579561632599553716710860128256 qq21)
                        have qq480 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 1 qq472
                          (qq479 + qq460 + qq470) qq21 qq478
                        have qq482 := HeckeWeil.Money.payRight _ _ _ qq479 _
                          (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 _ qq457 qq459 qq24
                          (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 _ _ _ qq24
                          (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 qq24)))
                        have qq483 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000212676479325586539664609129644855132160000 1) _
                          (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 _ _ qq41 qq21
                          (@HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964799999999999999999999999999999999999999999999999999999999999943583650611668579561632599553716710860128256 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 qq21))
                        let qq484 := HeckeWeil.Money.scale 0 qq24
                        let qq485 := qq484 + HeckeWeil.Money.scale 212676479325586539664609129644855132160000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        let qq486 := qq485 + qq459
                        have qq487 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (HeckeWeil.Money.payLeft _ _ _ qq486 _ qq483)
                        have qq488 := HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000212676479325586539664609129644855132160000 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 1
                        let qq489 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq21
                        let qq490 := qq41 + qq489
                        have qq491 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq490 _ qq488)
                        have qq492 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq487 (HeckeWeil.Money.payLeft _ _ _ qq470 _ qq491)
                        have qq494 := HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981407226683215113060208808980883758752202752 2126764793255865396646091296448551321600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                        have qq495 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq490 _ qq494)
                        let qq496 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981407226683215113060208808980883758752202752 1 + qq490
                        let qq497 := qq496 + qq486
                        let qq498 := qq497 + qq470
                        have qq499 := HeckeWeil.Money.payScale 212676479325586539664609129644855132160000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq498
                          (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999981407226683215113060208808980883758752202752 1 + qq490 + qq486 + qq470) 1
                          (HeckeWeil.Money.payLeft _ _ _ qq470 _ qq495)
                        have qq500 := HeckeWeil.Money.payRight _ _ _ qq496 _ (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 qq485 _ qq459 _
                          (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 _ _ qq484 _ (@HeckeWeil.Money.payLeaf 212676479325586539664609129644855132160000 212676479325586539664609129644855132160000 _)))
                        have qq501 := HeckeWeil.Money.payScale 212676479325586539664609129644855132160000 1 qq498 (qq496 + (qq484 + HeckeWeil.Money.scale 425352958651173079329218259289710264320000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq459) + qq470)
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq470 _ qq500)
                        have qq504 := HeckeWeil.Money.payRight _ _ _ qq464 _ (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 qq468 _ qq466 _
                          (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 _ _ qq467 _ (@HeckeWeil.Money.payLeaf 212676479325586539664609129644855132160000 212676479325586539664609129644855132160000 _)))
                        have qq506 := HeckeWeil.Money.payLeaf 212676479325586539664609129644855132160000 212676479325586539664609129644855132160000 (Real.log 1)
                        let qq507 := qq466 + (qq467 + HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                        have qq508 := HeckeWeil.Money.payLeft _ _ _ qq507 _ (HeckeWeil.Money.payLeft _ _ _ qq463 _ qq506)
                        have qq510 := HeckeWeil.Money.payRight _ _ _ qq496 _
                          (@HeckeWeil.Money.payRight 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 _ qq459 qq485 qq33
                          (@HeckeWeil.Money.payRight 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq233 qq458 _ qq33
                          (@HeckeWeil.Money.payLeaf 0 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq33)))
                        let qq511 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log 1) + qq463
                        have qq512 := HeckeWeil.Money.payLeft _ _ _ (qq511 + qq507) _ qq510
                        have qq513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log 1)) _
                          (@HeckeWeil.Money.payRight 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq462 _ qq461 qq218
                          (@HeckeWeil.Money.payLeaf 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq218))
                        let qq514 := qq485 + (HeckeWeil.Money.scale 27435265833000663616734577724186312048640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq233)
                        let qq515 := qq496 + qq514
                        have qq516 := HeckeWeil.Money.payRight _ _ _ qq515 _ (HeckeWeil.Money.payLeft _ _ _ qq507 _ qq513)
                        have qq518 := HeckeWeil.Money.payLeaf 0 212676479325586539664609129644855132160000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        let qq519 := qq168 + HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        have qq520 := HeckeWeil.Money.payLeft _ _ _ qq519 _ (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq518)
                        let qq521 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000
                          (Real.log 1) + (qq461 + HeckeWeil.Money.scale 2722258935367507707706996859454145691647999999999999999999999999999999999999999999999999999999999975929024260978593946296575809585796633654722559999999999999999998750 qq218)
                        have qq522 := HeckeWeil.Money.payRight _ _ _ qq515 _ (HeckeWeil.Money.payRight _ _ _ qq521 _ qq520)
                        have qq523 := HeckeWeil.Money.payLeaf 0 212676479325586539664609129644855132160000 qq36
                        have qq524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq523
                        have qq525 := HeckeWeil.Money.payRight _ _ _ qq521 _ (HeckeWeil.Money.payRight _ _ _ qq466 _ qq524)
                        have qq526 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq522 (HeckeWeil.Money.payRight _ _ _ qq515 _ qq525)
                        have qq527 := HeckeWeil.Money.payLeaf 212676479325586539664609129644855132160000 212676479325586539664609129644855132160000 qq34
                        have qq528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq527
                        have qq529 := HeckeWeil.Money.payRight _ _ _ qq521 _ (HeckeWeil.Money.payLeft _ _ _ qq519 _ qq528)
                        have qq532 := HeckeWeil.Money.payLeaf 212676479325586539664609129644855132160000 212676479325586539664609129644855132160000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        let qq533 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 425352958651173079329218259289710264320000 qq34
                        have qq534 := HeckeWeil.Money.payRight _ _ _ qq533 _ (HeckeWeil.Money.payRight _ _ _ qq168 _ qq532)
                        have qq535 := HeckeWeil.Money.payRight _ _ _ qq515 _ (HeckeWeil.Money.payRight _ _ _ qq521 _ qq534)
                        have qq536 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 212676479325586539664609129644855132160000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq523
                        have qq537 := HeckeWeil.Money.payRight _ _ _ qq521 _ (HeckeWeil.Money.payRight _ _ _ qq533 _ qq536)
                        have qq539 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981407226683215113060208808980883758752202752 1) _
                          (@HeckeWeil.Money.payLeft 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq41 _ qq489 qq5
                          (@HeckeWeil.Money.payLeaf 0 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq5))
                        let qq540 := qq533 + qq468
                        let qq541 := qq511 + qq540
                        have qq542 := HeckeWeil.Money.payLeft _ _ _ qq541 _ (HeckeWeil.Money.payLeft _ _ _ qq514 _ qq539)
                        let qq544 := HeckeWeil.Money.scale 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq5 + qq489
                        let qq545 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981407226683215113060208808980883758752202752 1 + qq544
                        have qq546 := HeckeWeil.Money.payRight _ _ _ qq545 _
                          (@HeckeWeil.Money.payRight 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 _ qq459 qq485 qq33
                          (@HeckeWeil.Money.payRight 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq233 qq458 _ qq33
                          (@HeckeWeil.Money.payLeaf 0 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq33)))
                        have qq548 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 qq461 _ qq462 qq15
                          (@HeckeWeil.Money.payLeaf 212676479325586539664609129644855132160000 212676479325586539664609129644855132160000 qq15))
                        let qq549 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq465 + qq468
                        let qq550 := qq545 + qq486
                        have qq551 := HeckeWeil.Money.payRight _ _ _ qq550 _ (HeckeWeil.Money.payLeft _ _ _ qq549 _ qq548)
                        have qq554 := HeckeWeil.Money.payRight _ _ _ qq545 _ (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 qq459 _ qq485 _
                          (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 _ _ qq458 _ (@HeckeWeil.Money.payLeaf 27435265833000663616734577724186312048640000 212676479325586539664609129644855132160000 _)))
                        let qq555 := HeckeWeil.Money.scale 212676479325586539664609129644855132160000 (Real.log 1) + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000 qq15 + qq462)
                        let qq556 := qq555 + qq549
                        let qq557 := qq545 + (qq485 + (HeckeWeil.Money.scale 27647942312326250156399186853831167180800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq458))
                        have qq558 := HeckeWeil.Money.payScale 212676479325586539664609129644855132160000 1 (qq550 + qq556) (qq557 + qq556) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq556 _ qq554)
                        have qq559 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq558 (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 qq556 _ qq557 _
                          (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 qq549 qq469 qq555 _ (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 _ qq466 qq468 _
                          (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq518))))
                        have qq561 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 212676479325586539664609129644855132160000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 qq461 _ qq462 qq15
                          (@HeckeWeil.Money.payLeaf 212676479325586539664609129644855132160000 212676479325586539664609129644855132160000 qq15))
                        let qq562 := HeckeWeil.Money.scale 54870531666001327233469155448372624097280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq458
                        let qq563 := qq485 + qq562
                        let qq564 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 1 + qq544 + qq563
                        have qq565 := HeckeWeil.Money.payRight _ _ _ qq564 _ (HeckeWeil.Money.payLeft _ _ _ qq469 _ qq561)
                        let qq566 := qq555 + qq469
                        have qq567 := HeckeWeil.Money.payLeft _ _ _ qq566 _ (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 _ qq545 qq563 _
                          (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 _ _ qq544 _
                          (@HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 212676479325586539664609129644855132160000 _)))
                        have qq568 := HeckeWeil.Money.payRight _ _ _ qq545 _ (@HeckeWeil.Money.payRight 27222589353675077077069968594541456916480000 _ qq562 qq485 _
                          (@HeckeWeil.Money.payLeft 27222589353675077077069968594541456916480000 _ _ qq458 _ (@HeckeWeil.Money.payLeaf 27647942312326250156399186853831167180800000 27222589353675077077069968594541456916480000 _)))
                        let qq569 := qq557 + qq566
                        have qq570 := HeckeWeil.Money.payScale 212676479325586539664609129644855132160000 128 qq569 (qq545 + qq563 + qq566) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq566 _ qq568)
                        have qq571 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq565 qq567) (HeckeWeil.Money.payNeg _ _ _ _ qq570)
                        have qq572 := HeckeWeil.Money.payScale 625 340282366920938463463374607431768211456 (qq564 + qq470) qq569 qq416 qq571
                        have qq573 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 1) _
                          (@HeckeWeil.Money.payLeft 625 _ qq473 qq489 qq5
                          (@HeckeWeil.Money.payLeaf 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 625 qq5))
                        have qq574 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (HeckeWeil.Money.payLeft _ _ _ qq563 _ qq573)
                        have qq576 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504 qq21
                        have qq577 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 1) _
                          (HeckeWeil.Money.payRight _ _ _ qq473 _ qq576)
                        have qq578 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (HeckeWeil.Money.payLeft _ _ _ qq563 _ qq577)
                        let qq579 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 1 + qq474
                        have qq580 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 2 (qq579 + qq563 + qq470)
                          (HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 1 + (qq473 + qq489) + qq563 + qq470) qq21 qq578
                        have qq581 := HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 qq24
                        have qq582 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 212676479325586539664609129644855132160000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq581
                        have qq583 := HeckeWeil.Money.payRight _ _ _ qq579 _ (HeckeWeil.Money.payLeft _ _ _ qq562 _ qq582)
                        have qq585 := HeckeWeil.Money.payLeaf 27435265833000663616734577724186312048640000 27435265833000663616734577724186312048640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq586 := HeckeWeil.Money.payRight _ _ _ qq457 _ (HeckeWeil.Money.payLeft _ _ _ qq458 _ qq585)
                        have qq587 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (HeckeWeil.Money.payRight _ _ _ qq579 _ qq586)
                        let qq588 := qq579 + qq460 + qq470
                        have qq589 := HeckeWeil.Money.payScale 2743526583300066361673457772418631204864 10000 qq588 (qq579 + (qq457 + qq562) + qq470) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq587
                        have qq590 := HeckeWeil.Money.payLeft _ _ _ qq470 _ (@HeckeWeil.Money.payLeft 19018126275436060019120409278405951512117248 qq579 _ qq460 _
                          (@HeckeWeil.Money.payLeft 19018126275436060019120409278405951512117248 _ _ qq474 _
                          (@HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 19018126275436060019120409278405951512117248 _)))
                        have qq591 := HeckeWeil.Money.payScale 2743526583300066361673457772418631204864 6932 qq588 qq475 1 qq590
                        have qq596 := fun (qq439 : qq215 = qq216) (qq440 : qq24 = qq24) (qq441 : HeckeWeil.Money.scale 1
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                          (qq442 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                          (qq443 : Real.log 1 = 0) (qq444 : qq218 = qq33) (qq445 : qq34 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq36) (qq446 : Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq36) (qq447 : qq218 ≤ qq5) (qq448 : 0 < qq33) (qq449 : qq34 ≤ qq15)
                          (qq450 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                          (qq451 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq416 ≤ qq5) (qq452 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                          have qq481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq476 qq480 (HeckeWeil.Money.flipEq _ _ qq439) :); have qq493 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq470 _ qq482) qq492
                          (HeckeWeil.Money.weakenEq _ _ qq440) :); have qq502 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq499 qq501 (@HeckeWeil.Money.flipEq _ _ qq441) :); have qq503 := (HeckeWeil.Money.stepLL _ _ _ qq481
                          (HeckeWeil.Money.stepLL _ _ _ qq493 qq502) :); have qq505 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq470 _ qq500) (HeckeWeil.Money.payRight _ _ _ qq497 _ qq504)
                          (@HeckeWeil.Money.flipEq _ _ qq442) :); have qq509 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 212676479325586539664609129644855132160000 _) (HeckeWeil.Money.payRight _ _ _ qq497 _ qq508)
                          (HeckeWeil.Money.flipEq _ _ qq443) :); have qq517 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq512 qq516 (HeckeWeil.Money.flipEq _ _ qq444) :); have qq530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq526
                          (HeckeWeil.Money.payRight _ _ _ qq515 _ qq529) (@HeckeWeil.Money.flipEq qq34 _ qq445) :); have qq531 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq505 qq509)
                          (HeckeWeil.Money.stepLL _ _ _ qq517 qq530) :); have qq538 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq535 (HeckeWeil.Money.payRight _ _ _ qq515 _ qq537) qq446 :); have qq543 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                          (@HeckeWeil.Money.payRight 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 _ _ qq515 qq218
                          (@HeckeWeil.Money.payLeft 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 qq511 qq521 _ qq218 qq513)) qq542 qq447 :);
                          have qq547 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                          (@HeckeWeil.Money.payZero 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987964512130489296973148287904792898316827361279999999999999999999375 _)
                          (HeckeWeil.Money.payLeft _ _ _ qq541 _ qq546) qq448 :); have qq552 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 _ qq541 _ qq34
                          (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 _ qq540 qq511 qq34 (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 _ qq533 qq468 qq34 qq528))) qq551 qq449 :);
                          have qq553 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq538 qq543) (HeckeWeil.Money.stepTL _ _ _ qq547 qq552) :); have qq560 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                          (@HeckeWeil.Money.payRight 212676479325586539664609129644855132160000 _ _ qq550 _ (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 _ _ qq549 _
                          (@HeckeWeil.Money.payLeft 212676479325586539664609129644855132160000 _ _ _ _ qq506))) qq559 qq450 :); have qq575 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq572 qq574 qq451 :);
                          have qq592 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq589 qq591 qq452 :); have qq595 := (fun (qq453 : qq226 < qq24) => have qq584 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq580
                          (HeckeWeil.Money.payLeft _ _ _ qq470 _ qq583) qq453 :); have qq593 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq560 qq575) (HeckeWeil.Money.stepTT _ _ _ qq584 qq592) :);
                          have qq594 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq503 qq531) (HeckeWeil.Money.stepTT _ _ _ qq553 qq593) :); (HeckeWeil.Money.crash _ qq594 :) :); (HeckeWeil.Money.refuteLt _ _ qq595 :)
                        have qq597 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                        have qq598 := HeckeWeil.Money.protectCut _ qq596 qq242 (HeckeWeil.Money.NormLemma.rr qq24) qq597 (@Real.log_exp _) Real.log_one (HeckeWeil.Money.DB.rpLog _ _ _ qq243 qq244) qq197 (@HeckeWeil.Money.DB.logPosLe _ qq32
                          (@Real.exp_pos _) qq195) (HeckeWeil.Money.DB.logPosLe _ _ qq245 qq250) (HeckeWeil.Money.DB.mulPP _ _ qq189 qq196) qq356 qq399 qq419 HeckeWeil.Money.LogConst.upper
                        have qq601 := HeckeWeil.Money.payLeaf 17979975816315314907863172857322741464196710401640130000 17979975816315314907863172857322741464196710401640130000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have qq602 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ qq601
                        have qq603 := HeckeWeil.Money.payRight _ _ _ qq423 _ (HeckeWeil.Money.payLeft _ _ _ qq18 _ qq602)
                        let qq604 := qq423 + qq19 + qq40
                        have qq605 := HeckeWeil.Money.payScale 1797997581631531490786317285732274146419671040164013 10000 qq604 (qq430 + qq40) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq603)
                        have qq606 := HeckeWeil.Money.payLeaf 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987675660421621040100503846814507927876431217949583061884 12463719235869776294130751424696124382981159650416938116 1
                        have qq607 := HeckeWeil.Money.payLeft _ _ _ qq11 _ (HeckeWeil.Money.payLeft _ _ _ qq44 _ qq606)
                        have qq608 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq19 _ qq607)
                        have qq609 := HeckeWeil.Money.payScale 1797997581631531490786317285732274146419671040164013 6932 qq604 qq45 1 qq608
                        have qq610 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq605 qq609 HeckeWeil.Money.LogConst.upper
                        have qq614 := fun (qq1 : ¬qq3 ≤ P u ^ (100 * A)) => have qq161 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq160 qq1) :); have qq162 := (HeckeWeil.Money.stepLT _ _ _
                          (HeckeWeil.Money.DB.evenNN qq12 100000) qq161 :); have qq163 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq162) :); have qq164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq122
                          (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq127 qq130) qq163 :); have qq199 := (HeckeWeil.Money.stepLL _ _ _ qq120 (HeckeWeil.Money.stepLL _ _ _ qq164 qq198) :); have qq200 := (HeckeWeil.Money.stepLL _ _ _
                          (HeckeWeil.Money.stepLL _ _ _ qq91 qq111) qq199 :); have qq201 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq54 qq85) qq200 :); have qq294 := (HeckeWeil.Money.DB.logPosLt _ _
                          (HeckeWeil.Money.DB.evenPos _ 200000 qq293) qq161 :); have qq295 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq289 qq292 qq294 :); have qq296 := (HeckeWeil.Money.stepLT _ _ _ qq283
                          (HeckeWeil.Money.stepLT _ _ _ qq286 qq295) :); have qq297 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq253 qq270) qq296 :); have qq599 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                          (HeckeWeil.Money.Bridge.right qq24) _ qq226 _ (@HeckeWeil.Money.Bridge.dyadic _ qq21 qq22 (@HeckeWeil.Money.Bridge.right qq21) 1) (HeckeWeil.Money.protectCut _ qq438 qq162) qq598 :);
                          have qq600 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq425 qq433 qq599 :); have qq611 := (HeckeWeil.Money.stepLT _ _ _ qq420 (HeckeWeil.Money.stepLT _ _ _ qq600 qq610) :);
                          have qq612 := (HeckeWeil.Money.stepTT _ _ _ qq297 (HeckeWeil.Money.stepTT _ _ _ qq401 qq611) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq201 qq612) :)
                        exact Classical.byContradiction qq614)) hN
  have hr : n * scale q ≤ ((actSlot q).m n : ℝ) := Nat.le_ceil _
  let m (l : Fin J) := (request u N x (bucketStd N J l)).val / (N : ℝ)
  calc
    _ ≤ n * scale q * m j + 1 - n * scale q * m i :=
      sub_le_sub (Nat.ceil_lt_add_one (by positivity)).le (Nat.le_ceil _)
    _ = n * scale q * (m j - m i) + 1 := by ring
    _ ≤ n * scale q * (u.L * r0 * (j.val - (i.val : ℝ)) / J +
        (u.L * r0 + 1) / N) + 1 := by
      gcongr
      exact mark_diff_div _ _ _ _ _ _ h
    _ = (n * scale q * (u.L * r0) / J) * (j.val - (i.val : ℝ)) +
        n * scale q * ((u.L * r0 + 1) / N) + 1 := by ring
    _ ≤ 1 * (j.val - (i.val : ℝ)) + n * scale q * (α/2) + 1 := by gcongr
    _ ≤ _ := by linarith only [hn, mul_le_mul_of_nonneg_right hr hα.le]

end column

lemma padding (u : Param) (q : ℚ) (n J : ℕ) (hn : 2 ≤ n * scale q)
    (hJ : n * (scale q * u.L ^ 2) ≤ (J : ℝ)) :
    2 * (actSlot q).m n ≤ J := by
  have hs := scale_pos q
  have hr : ((actSlot q).m n : ℝ) < n * scale q + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [← mul_assoc] at hJ
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left
    (show 4 ≤ u.L ^ 2 by (set_option backward.isDefEq.respectTransparency false in
                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                          let qq3 := Real.log (Nat.cast (r u))
                          let qq4 := HeckeWeil.Money.NormLemma.qp 99 0 * qq3
                          let qq5 := Real.log qq4
                          have qq6 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1638400 qq5)
                          let qq7 := Real.log qq3
                          let qq8 := HeckeWeil.Money.scale 1638400 qq7
                          let qq9 := HeckeWeil.Money.scale 2457600 (Real.log 1) + qq8
                          have qq10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq9 _ qq6)
                          let qq11 := Real.log (qq4 ^ 2)
                          let qq12 := HeckeWeil.Money.scale 819200 qq11
                          let qq13 : ℝ := Nat.cast u.t
                          let qq14 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq13
                          let qq15 := Real.log qq14
                          let qq16 := HeckeWeil.Money.scale 1638400 qq15
                          let qq17 := HeckeWeil.Money.scale 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq16
                          let qq18 := Real.log qq13
                          let qq19 := HeckeWeil.Money.scale 1638400 qq18
                          let qq20 := qq19 + HeckeWeil.Money.scale 1638400 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                          let qq21 := qq20 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                          let qq22 := qq12 + qq17 + qq21
                          let qq23 := HeckeWeil.Money.scale 0 qq5
                          let qq24 := qq23 + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                          let qq25 := qq9 + qq24
                          let qq26 := HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq25
                          let qq27 := HeckeWeil.Money.scale 1638400 qq5 + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                          let qq28 := qq9 + qq27
                          let qq29 := HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq28
                          have qq30 := HeckeWeil.Money.payScale 819200 2 (qq26 + qq22) (qq29 + qq22) qq5 (HeckeWeil.Money.payLeft _ _ _ qq22 _ qq10)
                          have qq31 := HeckeWeil.Money.payRight _ _ _ qq26 _ (@HeckeWeil.Money.payLeft 819200 _ _ qq21 qq11 (@HeckeWeil.Money.payLeft 819200 qq12 _ qq17 qq11 (@HeckeWeil.Money.payLeaf 819200 819200 qq11)))
                          have qq32 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq30 qq31 (@HeckeWeil.Money.flipEq qq11 _ (@HeckeWeil.Money.DB.powLog qq4 2))
                          have qq33 := HeckeWeil.Money.payLeaf 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                          have qq34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq33
                          let qq35 := HeckeWeil.Money.scale 1638400 qq11
                          let qq36 := qq35 + qq17
                          let qq37 := qq36 + qq21
                          have qq38 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq25 _ qq34)
                          let qq39 := HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq25
                          let qq40 := qq39 + qq37
                          have qq41 := HeckeWeil.Money.payScale 1638400 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq40 (qq26 + qq37) 1 qq38
                          have qq42 := HeckeWeil.Money.payLeaf 1638400 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                          have qq43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq42
                          have qq44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ qq43
                          have qq45 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq25 _ qq44)
                          have qq46 := HeckeWeil.Money.payScale 1638400 1 qq40
                            (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 3276800
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq25 + qq37) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq45
                          have qq47 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq41 qq46 (@HeckeWeil.Money.flipEq _ _
                            (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                          have qq48 := HeckeWeil.Money.payLeaf 1638400 1638400 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                          have qq49 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _
                            (HeckeWeil.Money.payRight _ _ _ qq19 _ qq48)
                          have qq50 := HeckeWeil.Money.payRight _ _ _ qq39 _ (HeckeWeil.Money.payRight _ _ _ qq36 _ qq49)
                          have qq51 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq45 qq50 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                          have qq52 := HeckeWeil.Money.stepLL _ _ _ qq32 (HeckeWeil.Money.stepLL _ _ _ qq47 qq51)
                          have qq53 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 2457600 qq9 _ qq24 _ (@HeckeWeil.Money.payLeft 2457600 _ _ qq8 _ (@HeckeWeil.Money.payLeaf 2457600 2457600 _)))
                          let qq54 := qq19 + HeckeWeil.Money.scale 3276800 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                          let qq55 := qq36 + (qq54 + (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                          have qq56 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2457600 _) (HeckeWeil.Money.payLeft _ _ _ qq55 _ qq53) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                          have qq57 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq57
                          have qq59 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ qq58
                          let qq60 := HeckeWeil.Money.scale 4096000 (Real.log 1) + qq8
                          let qq61 := qq60 + qq24
                          have qq62 := HeckeWeil.Money.payLeft _ _ _ qq55 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq59)
                          let qq63 := HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq61
                          have qq64 := HeckeWeil.Money.payScale 819200 2 (qq63 + qq55)
                            (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq61 + qq55) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq62
                          have qq65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 819200 qq60 _ qq24 _ (@HeckeWeil.Money.payLeft 819200 _ _ qq8 _ (@HeckeWeil.Money.payLeaf 4096000 819200 _)))
                          have qq66 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq64 (HeckeWeil.Money.payLeft _ _ _ qq55 _ qq65)
                          have qq67 := HeckeWeil.Money.payLeaf 1638400 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                          have qq68 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq67
                          have qq69 := HeckeWeil.Money.payRight _ _ _ qq36 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq68)
                          have qq70 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq66 (HeckeWeil.Money.payRight _ _ _ qq63 _ qq69) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                          have qq71 := HeckeWeil.Money.payLeaf 0 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                          have qq72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq71
                          have qq73 := HeckeWeil.Money.payRight _ _ _ qq36 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq72)
                          let qq74 := qq36 + (qq54 + (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                          have qq75 := HeckeWeil.Money.payScale 1638400 1 (qq63 + qq74) (qq63 + (qq36 + (qq54 + (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 24 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq63 _ qq73)
                          have qq76 := HeckeWeil.Money.payLeaf 819200 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                          have qq77 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq76
                          have qq78 := HeckeWeil.Money.payRight _ _ _ qq36 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq77)
                          have qq79 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq75 (HeckeWeil.Money.payRight _ _ _ qq63 _ qq78)
                          have qq80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 1638400 qq24 _ qq60 _ (@HeckeWeil.Money.payRight 1638400 _ _ qq23 _ (@HeckeWeil.Money.payLeaf 1638400 1638400 _)))
                          have qq81 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq79 (HeckeWeil.Money.payLeft _ _ _ qq74 _ qq80) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                          let qq82 := HeckeWeil.Money.scale 0 qq18 + HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                          let qq83 := qq82 + (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                          have qq84 := HeckeWeil.Money.payLeft _ _ _ qq83 _ (@HeckeWeil.Money.payRight 1638400 _ qq17 qq35 _ (@HeckeWeil.Money.payLeft 1638400 _ _ qq16 _ (@HeckeWeil.Money.payLeaf 0 1638400 _)))
                          let qq85 := qq23 + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                          let qq86 := HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq60 + qq85)
                          have qq87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 1638400 qq18)
                          have qq88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq87
                          have qq89 := HeckeWeil.Money.payRight _ _ _ qq86 _ (HeckeWeil.Money.payRight _ _ _ qq36 _ qq88)
                          have qq90 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq86 _ qq84) qq89
                          have qq91 := HeckeWeil.Money.payRight 1638400 qq16 (HeckeWeil.Money.scale 3276800 qq15) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq15
                            (HeckeWeil.Money.payLeaf 1638400 1638400 qq15)
                          have qq92 := HeckeWeil.Money.payLeft _ _ _ qq83 _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq91)
                          have qq101 := fun (qq93 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq94 : HeckeWeil.Money.scale 10000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq96 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq93 :);
                            have qq97 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                            (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq94 :); have qq100 := (fun (qq95 : Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq98 := (HeckeWeil.Money.stepTL _ _ _ qq97 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq95) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq96 qq98) :) :); (HeckeWeil.Money.refuteLe _ _ qq100 :)
                          have qq102 := HeckeWeil.Money.protectCut _ qq101 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                          have qq103 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have qq104 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                            (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                          have qq105 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq104
                          have qq106 := HeckeWeil.Money.NormLemma.tr _ _ _ qq105 (@HeckeWeil.Money.NormLemma.ti1' _)
                          have qq107 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq106
                          have qq108 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq107) (HeckeWeil.Money.NormLemma.rr qq13)
                          have qq109 := HeckeWeil.Money.Translate.yes _ _ qq108 (t_big u)
                          have qq110 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq109
                          have qq111 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq102 qq110)
                          have qq112 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq90 (HeckeWeil.Money.payRight _ _ _ qq86 _ qq92) (HeckeWeil.Money.flipEq _ _ qq111)
                          have qq113 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq56 qq70) (HeckeWeil.Money.stepLL _ _ _ qq81 qq112)
                          have qq114 := HeckeWeil.Money.payLeaf 1638400 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                          let qq115 := HeckeWeil.Money.scale 4096000 (Real.log 1) + HeckeWeil.Money.scale 0 qq7
                          have qq116 := HeckeWeil.Money.payRight _ _ _ qq115 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq114)
                          have qq117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq116
                          let qq118 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 3276800 qq15
                          let qq119 := qq35 + qq118
                          let qq120 := qq119 + qq83
                          have qq121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1638400 qq7)
                          have qq122 := HeckeWeil.Money.payRight 1638400 (qq115 + qq85) (qq60 + qq85)
                            (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq7 (HeckeWeil.Money.payLeft _ _ _ qq85 _ qq121)
                          have qq123 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq117) (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq122)
                          let qq125 := HeckeWeil.Money.scale 1 qq4
                          let qq126 := HeckeWeil.Money.scale 100 qq3
                          let qq128 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq13)
                          let qq132 := HeckeWeil.Money.scale 100 qq128
                          let qq133 := HeckeWeil.Money.scale 100 qq14 + qq132
                          let qq134 := HeckeWeil.Money.scale 0 qq3 + qq125 + qq133
                          let qq135 := qq126 + qq125 + qq133
                          have qq136 := HeckeWeil.Money.payScale 1 100 qq134 qq135 qq3 (@HeckeWeil.Money.payLeft 100 _ _ _ qq3 (@HeckeWeil.Money.payLeft 100 _ qq126 qq125 qq3 (@HeckeWeil.Money.payLeaf 0 100 qq3)))
                          let qq137 := HeckeWeil.Money.scale 0 qq3 + HeckeWeil.Money.scale 2 qq4
                          have qq138 := HeckeWeil.Money.payScale 1 1 qq134 (qq137 + qq133) qq4 (@HeckeWeil.Money.payLeft 1 _ _ qq133 qq4 (@HeckeWeil.Money.payRight 1 qq125 _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)))
                          have qq140 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (HeckeWeil.Money.payLeaf 0 100 qq14)
                          let qq141 := HeckeWeil.Money.scale 0 qq14
                          have qq142 := HeckeWeil.Money.payRight _ _ _ qq141 _ (HeckeWeil.Money.payLeaf 100 100 qq128)
                          have qq145 := HeckeWeil.Money.payRight _ _ _ qq126 _ (HeckeWeil.Money.payLeaf 1 1 qq4)
                          have qq150 := fun (qq124 : qq125 = qq126) (qq127 : qq128 = qq14) (qq129 : qq128 ≤ qq3) (qq130 : 0 < qq14) => have qq139 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq136 qq138 (HeckeWeil.Money.flipEq _ _ qq124) :);
                            have qq143 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq137 _ qq140) (HeckeWeil.Money.payRight _ _ _ qq137 _ qq142) (HeckeWeil.Money.flipEq _ _ qq127) :);
                            have qq144 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq137 _ qq142) (@HeckeWeil.Money.payLeft 100 qq137 _ _ qq3 (@HeckeWeil.Money.payLeft 100 _ qq126 _ qq3
                            (@HeckeWeil.Money.payLeaf 0 100 qq3))) qq129 :); have qq149 := (fun (qq131 : qq4 ≤ 0) => have qq146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq145)
                            (HeckeWeil.Money.payZero 1 qq135) qq131 :); have qq147 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq14 (@HeckeWeil.Money.payZero 100 _)
                            (@HeckeWeil.Money.payRight 100 _ qq133 _ qq14 qq140) qq130) qq146 :); have qq148 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq139 qq143) (HeckeWeil.Money.stepLT _ _ _ qq144 qq147) :);
                            (HeckeWeil.Money.crash _ qq148 :) :); (HeckeWeil.Money.refuteLe _ _ qq149 :)
                          have qq151 := HeckeWeil.Money.NormLemma.ticomm qq13 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq152 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have qq153 := HeckeWeil.Money.DB.rpPos _ qq13 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have qq154 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq13)
                          have qq155 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq154
                          have qq156 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq155
                          have qq157 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq156
                          have qq158 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq157 (r_eq u))
                          have qq159 := HeckeWeil.Money.protectCut _ qq150 (HeckeWeil.Money.DB.mulScale 99 0 qq3) (HeckeWeil.Money.DB.rpLog _ _ _ qq151 qq152) (HeckeWeil.Money.DB.logPosLe _ _ qq153 qq158)
                            (HeckeWeil.Money.DB.mulPP _ _ qq102 qq110)
                          have qq160 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq159)
                          have qq161 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq123 (@HeckeWeil.Money.payLeft 1638400 _ _ qq120 qq5 (@HeckeWeil.Money.payRight 1638400 _ _ _ qq5 (@HeckeWeil.Money.payRight 1638400 qq24 qq27 qq115 qq5 qq6))) qq160
                          have qq162 := HeckeWeil.Money.payLeaf 0 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1
                          have qq163 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq162
                          let qq164 := qq115 + qq27
                          have qq165 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq163)
                          let qq166 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq164 + qq120
                          have qq167 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004138404 6931 qq166
                            (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq164 + qq120) 1 qq165
                          have qq168 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq168
                          have qq170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq169
                          have qq171 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq170)
                          let qq172 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 327680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082769718400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq164 + qq120
                          have qq173 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004138404 10000 qq166 qq172 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) qq171
                          have qq174 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq167 qq173 HeckeWeil.Money.LogConst.lower
                          have qq175 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041378070000
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq175
                          have qq177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq176
                          have qq178 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq177)
                          let qq179 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq164 + qq120
                          have qq180 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004137807 10000 qq179 qq172 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) qq178
                          have qq181 := HeckeWeil.Money.payLeaf 0 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1
                          have qq182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq181
                          have qq183 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq182)
                          let qq184 := HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq164 + qq120
                          have qq185 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004137807 6932 qq179 qq184 1 qq183
                          have qq186 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq180 qq185 HeckeWeil.Money.LogConst.upper
                          have qq187 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000 7608400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq187
                          have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ qq188
                          have qq190 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq189)
                          let qq191 := HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq164
                          let qq192 := qq191 + qq120
                          have qq193 := HeckeWeil.Money.payScale 400 19021 qq192 qq184 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq190
                          have qq194 := HeckeWeil.Money.payScale 400 4096 qq192 (qq191 + (qq119 + (qq82 + (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 24 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 1638400 qq120 _ qq191 _ (@HeckeWeil.Money.payRight 1638400 qq83 _ qq119 _
                            (@HeckeWeil.Money.payRight 1638400 _ _ qq82 _ qq72)))
                          have qq195 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                          have qq196 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq193 qq194 qq195
                          have qq197 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq161 qq174) (HeckeWeil.Money.stepTL _ _ _ qq186 qq196)
                          have qq198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq18) _ qq48
                          have qq199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq198
                          have qq200 := HeckeWeil.Money.payRight _ _ _ qq191 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq199)
                          have qq201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (Real.exp
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 1638400 qq18)
                          have qq202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq201
                          have qq203 := HeckeWeil.Money.payRight _ _ _ qq191 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq202)
                          have qq204 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq200 qq203 (@HeckeWeil.Money.DB.logPosLe _ qq13 (@Real.exp_pos _) qq109)
                          have qq205 := HeckeWeil.Money.payLeft _ _ _ qq118 _ (HeckeWeil.Money.payLeaf 819200 819200 qq11)
                          have qq206 := HeckeWeil.Money.payLeft _ _ _ (qq20 + (HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1638400 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 24 0)))) _ qq205
                          have qq207 := HeckeWeil.Money.payLeaf 819200 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                          have qq208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq207
                          have qq209 := HeckeWeil.Money.payRight _ _ _ (qq12 + qq118) _ (HeckeWeil.Money.payRight _ _ _ qq20 _ qq208)
                          have qq210 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                          have qq211 := HeckeWeil.Money.NormLemma.ticomm qq3 (HeckeWeil.Money.NormLemma.qp 99 0)
                          have qq212 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq210 qq211) (HeckeWeil.Money.NormLemma.qp_nat 1)
                          have qq213 := HeckeWeil.Money.NormLemma.tr _ _ _ qq212 (HeckeWeil.Money.NormLemma.rpnat qq4 1)
                          have qq214 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) qq213
                          have qq215 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) qq214
                          have qq222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq128) _ (HeckeWeil.Money.payLeaf 0 1 qq14)
                          have qq223 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq222
                          have qq224 := HeckeWeil.Money.payRight _ _ _ qq141 _ (HeckeWeil.Money.payLeaf 1 1 qq128)
                          have qq225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq224
                          have qq230 := fun (qq219 : qq128 = qq14) (qq220 : qq128 ≤ qq3) => have qq226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq223 qq225 (HeckeWeil.Money.flipEq _ _ qq219) :); have qq229 := (fun (qq221 : qq3 < qq14) =>
                            have qq227 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq128 qq3 qq225 (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq220)
                            (@HeckeWeil.Money.payLt 0 _ _ _ qq3 qq14 (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq223 qq221) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq226 qq227) :) :);
                            (HeckeWeil.Money.refuteLt _ _ qq229 :)
                          have qq231 := HeckeWeil.Money.protectCut _ qq230 (HeckeWeil.Money.DB.rpLog _ _ _ qq151 qq152) (HeckeWeil.Money.DB.logPosLe _ _ qq153 qq158)
                          have qq232 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq14) _ _ _ (HeckeWeil.Money.Bridge.right qq3) (HeckeWeil.Money.DB.mulPP _ _ qq102 qq110) qq231
                          have qq233 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1638400 _ _ qq191 qq15 (@HeckeWeil.Money.payLeft 1638400 _ _ qq21 qq15 (@HeckeWeil.Money.payRight 1638400 _ qq118 qq12 qq15 qq91)))
                            (@HeckeWeil.Money.payLeft 1638400 qq191 _ _ qq7 (@HeckeWeil.Money.payRight 1638400 qq164 _ _ qq7 (@HeckeWeil.Money.payLeft 1638400 qq115 qq60 qq27 qq7 qq121))) qq232
                          have qq234 := HeckeWeil.Money.payLeaf 2457600 1638400 (Real.log 1)
                          have qq235 := HeckeWeil.Money.payLeft _ _ _ qq27 _ (HeckeWeil.Money.payLeft _ _ _ qq8 _ qq234)
                          have qq236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq235
                          let qq237 := qq12 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq16) + qq21
                          have qq238 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq239 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq238
                          have qq240 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ qq239
                          have qq241 := HeckeWeil.Money.payLeft _ _ _ qq237 _ (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq240)
                          have qq242 := HeckeWeil.Money.payScale 1638400 2
                            (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq28 + qq237) (qq29 + qq237) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq241
                          have qq243 := HeckeWeil.Money.payLeft _ _ _ qq21 _ (@HeckeWeil.Money.payRight 1638400 _ qq17 qq12 _ (@HeckeWeil.Money.payLeft 1638400 _ _ qq16 _ (@HeckeWeil.Money.payLeaf 0 1638400 _)))
                          have qq244 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq242 (HeckeWeil.Money.payRight _ _ _ qq29 _ qq243)
                          have qq245 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                          have qq255 := fun (qq246 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq247 : HeckeWeil.Money.scale 10000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq249 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq246 :);
                            have qq250 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                            (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq247 :); have qq254 := (fun (qq248 : HeckeWeil.Money.scale 4 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq252 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq251 qq248 :); have qq253 := (HeckeWeil.Money.stepTT _ _ _ qq249 (HeckeWeil.Money.stepTT _ _ _ qq250 qq252) :); (HeckeWeil.Money.crash _ qq253 :) :);
                            (HeckeWeil.Money.refuteLt _ _ qq254 :)
                          have qq256 := HeckeWeil.Money.protectCut _ qq255 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                          have qq257 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                            (HeckeWeil.Money.Bridge.dyadic _ _ _ qq245 2) HeckeWeil.Money.DB.onePos qq256
                          have qq258 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq237 _ qq236) qq244 qq257
                          have qq261 := fun (qq1 : ¬4 ≤ L u ^ 2) => have qq216 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq215 qq1) :); have qq217 := (HeckeWeil.Money.DB.logPosLt _ _
                            (HeckeWeil.Money.DB.evenPos _ 2 qq159) qq216 :); have qq218 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq191 _ qq206) (HeckeWeil.Money.payRight _ _ _ qq191 _ qq209) qq217 :);
                            have qq259 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq204 qq218) (HeckeWeil.Money.stepLL _ _ _ qq233 qq258) :); have qq260 := (HeckeWeil.Money.stepLT _ _ _
                            (HeckeWeil.Money.stepLL _ _ _ qq52 qq113) (HeckeWeil.Money.stepTT _ _ _ qq197 qq259) :); (HeckeWeil.Money.crash _ qq260 :)
                          exact Classical.byContradiction qq261)) (show 0 ≤ n * scale q by positivity)]

namespace Plan

variable {u : Param} {q : ℚ} {D : Script} (p : Plan u D q)

lemma l_eq (x : ℝ) :
    (p.ramp x).l = ((@Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @col u q p.N (by
                        (set_option backward.isDefEq.respectTransparency false in
                         exact @pos u D q p)) x (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% p.g.4)) (delta% D.6)) (Arr (HFin p.g.J) (fixed ℕ)) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         have qq11 := @pos u D q p
                         have qq19 := fun (qq1 : ShelfModel.Stage) => have qq17 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 p.g.J qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq2
                           (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                           (HFin p.g.J) _ (fun i => Fin (qq2 i)) (@Transfer.Prog.models_empty qq1) qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq8
                           (@Transfer.tr_std qq1 Type ℕ) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq2
                           (@Transfer.Prog.models_empty qq1) qq3 :); have qq15 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 D.n qq4) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq4 qq12 qq5 :);
                           have qq14 := (@Transfer.Prog.fits qq1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty p.g.J) D.n) (Arr (HFin p.g.J) (fixed ℕ)) (fun i => ⟨⟨PUnit.unit, qq2 i⟩, qq4 i⟩) qq13 qq10 :); (Transfer.doneBase qq1 _ qq14 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq17 :)
                         exact Transfer.doneClose _ _ qq19))) : HFin p.g.J ⟶ᵢ fixed ℕ) := by
  unfold Gauge.Ramp.l ramp ofRequests
  dsimp only
  (suffices qqq0 : ∀ (capture : ℕ), ∀ (x7 : ℕ), @Eq (Fin capture → ℕ) (fun (j : Fin capture) => @Option.elim Stamp ℕ (@thinner q p.N _ (@request u p.N x (@bucketStd p.N (@Gauge.Ramp.pos D p.g
     ({ slot := actSlot q, N := p.N, pos := p.pos, thinner := fun i => thinner q p.N (request u p.N x i), thin := ofRequests._proof_1 p (request u p.N x) })) capture j))) 0 (fun s => Stamp.m s x7)) (col u q p.N x capture x7) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq6 := @pos u D q p
      have qq7 := @ofRequests._proof_1 u D q p (request u p.N x)
      have qq8 := @l._proof_2 D p.g ({ slot := actSlot q, N := p.N, pos := qq6, thinner := fun i => thinner q p.N (request u p.N x i), thin := qq7 })
      have qq27 := fun (qq10 : ShelfModel.Stage) => have qq25 := (fun (qq11 : ShelfModel.Sample → ℕ) (qq12 : Rep qq10 p.g.J qq11) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq11
        (@Transfer.Prog.models_empty qq10) qq12 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin p.g.J) _ (fun i =>
        Fin (qq11 i)) (@Transfer.Prog.models_empty qq10) qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq17 (@Transfer.tr_std qq10 Type ℕ) :);
        have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq11 (@Transfer.Prog.models_empty qq10) qq12 :); have qq23 := (fun
        (qq13 : ShelfModel.Sample → ℕ) (qq14 : Rep qq10 D.n qq13) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq13 qq20 qq14 :); have qq22 := (@Transfer.Prog.fits qq10 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
        (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty p.g.J) D.n) (Arr (HFin p.g.J)
        (fixed ℕ)) (fun i => ⟨⟨PUnit.unit, qq11 i⟩, qq13 i⟩) qq21 qq19 :); (Transfer.doneBase qq10 _ qq22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 Type ℕ) qq23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 Type ℕ) qq25 :)
      have qq36 := fun (qq1 : ShelfModel.Stage) => have qq34 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 p.g.J qq2) => have qq32 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 D.n qq4) =>
        have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ qq8 _ (@Transfer.Prog.models_push qq1 _ _ _ _ D.n _ qq4 (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3) qq5) :);
        have qq28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq27) _ (@Transfer.Prog.models_push qq1 _ _ _ _ D.n _ qq4 (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
        (@Transfer.Prog.models_empty qq1) qq3) qq5) :); have qq30 := (fun (qq29 : ShelfModel.Sample) => qqq0 (qq2 qq29) (qq4 qq29) :); have qq31 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq9 qq28) qq30 :);
        (Transfer.doneBase qq1 _ qq31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq34 :)
      exact Transfer.doneClose _ _ qq36); intro capture capture)
  ext
  exact elim_thinner ..

lemma large : 1 ≺ (D.n : ℝˢ) :=
  Fits.large (S := D.S)

set_option maxHeartbeats 4000000 in
lemma eligible {x : ℝ} (hx : -(4*C0) < x) : (p.ramp x).Eligible := by
  have hα : (0 : ℝˢ) < std (slack D) := std_strictMono (slack_pos _)
  have hs : (0 : ℝˢ) < std (scale q) := std_strictMono (scale_pos _)
  have hn : 2 ≤ (D.n : ℝˢ) * std (scale q) := by (set_option backward.isDefEq.respectTransparency false in
                                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let qq3 : (Hy ℝ) := hnatCast D.n
                                                  let qq4 := std (scale q)
                                                  let qq5 := qq3 * qq4
                                                  have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let qq8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                                                  have qq10 := fun (qq6 : Tropic.Good qq8 false false qq4) => @Iff.mp (0 < qq4) (¬Tropic.Good qq8 true true qq4) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq4) hs
                                                    (Tropic.Step.of_zero qq8 qq4 true qq6)
                                                  let qq11 := Tropic.Step.two qq8
                                                  let qq12 := Tropic.Step.one qq8
                                                  have qq13 := Tropic.Step.cmp_link qq8 qq11 qq4 qq12 (@And.left _ _ (@trop_std _)) qq10
                                                  have qq14 := @Iff.mp _ (¬Tropic.Cmp qq8 qq11 qq3 qq12) (@Iff.refl _) (@large D)
                                                  have qq15 := Tropic.Step.prod_nz qq8 qq3 qq4 qq5 rfl (Tropic.Step.cmp_z _ _ _ _ qq14) qq10
                                                  let qq16 := Tropic.Op.sub qq8 2 qq5
                                                  let qq17 : (Tropic.Basis qq8) := { base := 11, env := Tropic.fork qq8 2 (Tropic.fork qq8 0 (fun h => qq12) (Tropic.fork qq8 1 (fun h => qq3) fun h => qq4)) (Tropic.fork qq8 3 (fun h => qq5)
                                                    (Tropic.fork qq8 4 (fun h => 2) fun h => qq16)) }
                                                  have qq18 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq8 qq17 1 qq3 11 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 2 qq4 11 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 3 qq5 11 rfl rfl)
                                                    (@Eq.refl (Hy ℝ) qq5) qq15
                                                  have qq19 := Tropic.Mag.ofUnit _ _ qq11 _ (Tropic.Mag.negUnit _ _ _ qq18)
                                                  have qq20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 _ qq11 _ (@Tropic.Mag.ofOne qq8 _ _ (@Tropic.spot_intro qq8 _ 0 qq12 11 rfl rfl))) _ qq19
                                                  have qq21 := Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq8 qq17 0 qq12 11 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 2 qq4 11 rfl rfl) (@Tropic.Op.orElim _ _ (@And.right _ _
                                                    (@trop_std _)) qq10) qq13 (Tropic.Mag.rootMark qq8 qq11)
                                                  have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq17 _ (@Tropic.Lin.rscale qq8 qq17 _ _ (@Tropic.spot_intro qq8 qq17 4 _ 11 rfl rfl) qq12 _
                                                    (Tropic.spot_intro qq8 qq17 0 qq12 11 rfl rfl) 1 2 (@Tropic.Op.castRow qq8 2))) _ (@Tropic.Lin.rzNeg qq8 qq17 _ (@Tropic.Lin.radd qq8 qq17 qq16 _
                                                    (@Tropic.spot_intro qq8 qq17 5 qq16 11 rfl rfl) qq5 _ (Tropic.spot_intro qq8 qq17 3 qq5 11 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq17 4 _ 11 rfl rfl) (@Tropic.Op.subRow qq8 _ qq5)))
                                                  have qq35 := fun (qq33 : ¬Tropic.Good qq8 true false qq4) => @Iff.mp (0 < qq4) (¬Tropic.Good qq8 true true qq4) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq4) hs
                                                    (Tropic.Step.sign_cover _ _ qq33)
                                                  have qq36 := Tropic.Step.prod_sign qq8 qq3 qq4 qq5 rfl false false (trop_hnatCast D.n) (Classical.byContradiction qq35)
                                                  have qq38 := fun (qq32 : Tropic.Good qq8 true true qq5) => Tropic.Step.prod_nz qq8 qq3 qq4 qq5 rfl (Tropic.Step.cmp_z _ _ _ _ qq14) qq10 (Tropic.Step.sign_zero _ _ qq36 qq32)
                                                  have qq43 := Tropic.checked qq8 qq17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                  have qq45 := fun (qq1 : ¬2 ≤ qq5) => have qq28 := (fun (qq26 : ¬Tropic.Good qq8 true false qq16) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq8 _ qq5)
                                                    (@Tropic.Step.sign_cover qq8 qq16 qq26)) :); have qq29 := (Tropic.Lin.ofGood qq8 qq17 true qq5 false qq16 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro qq8 qq17 5 qq16 11 rfl rfl)
                                                    (Classical.byContradiction qq28) :); have qq40 := (fun (qq22 : ¬Tropic.Cmp qq8 qq11 qq5 qq12) => have qq24 := (Tropic.Lin.ofSmall qq8 qq17 true qq5 true qq12 (Tropic.Pack.spot
                                                    (Nat.pow 11 0)) (Tropic.spot_intro qq8 qq17 0 qq12 11 rfl rfl) qq22 :); have qq25 := (Tropic.Lin.times qq8 qq17 true qq5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) qq24 2 :);
                                                    have qq30 := (Tropic.Lin.plus qq8 qq17 true qq5 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) qq25 (Tropic.Pack.spot (Nat.pow 11 5)) qq29 :);
                                                    have qq31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq23) _ qq30 :); (Tropic.Lin.finish qq8 qq17 true qq5 true (Tropic.Pack.spot (Nat.pow 11 3))
                                                    (Tropic.spot_intro qq8 qq17 3 qq5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1)
                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                                                    (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot
                                                    (Nat.pow 11 5)))) qq31 0 (@Tropic.checked qq8 qq17 _ 11 rfl rfl) qq38 :) :); have qq41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq17 3 qq5 11 rfl rfl) _ _
                                                    (Tropic.spot_intro qq8 qq17 0 qq12 11 rfl rfl) (Classical.byContradiction qq40) qq15 (Tropic.Mag.rootMark qq8 qq11) :); have qq42 := (Tropic.Mag.plus _ _ _ _ qq20 _
                                                    (Tropic.Mag.plus _ _ _ _ qq21 _ qq41) :); have qq44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq17 0 qq12 11 rfl rfl) _ _
                                                    (Tropic.spot_intro qq8 qq17 1 qq3 11 rfl rfl) qq14 qq13 _ qq42 qq43 :); (Tropic.Mag.finish _ _ qq44 :)
                                                  exact Classical.byContradiction qq45)
  have hn' : 2 ≤ (D.n : ℝˢ) * std (scale q) * std (slack D) := by (set_option backward.isDefEq.respectTransparency false in
                                                                   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let qq3 : (Hy ℝ) := hnatCast D.n
                                                                   let qq4 := std (scale q)
                                                                   let qq5 := qq3 * qq4
                                                                   let qq6 := std (slack D)
                                                                   let qq7 := qq5 * qq6
                                                                   have qq9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let qq10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq9 }
                                                                   let qq11 := Tropic.Step.zero qq10
                                                                   have qq13 := fun (qq8 : Tropic.Good qq10 false false qq4) => @Iff.mp (0 < qq4) (¬Tropic.Good qq10 true true qq4) (Tropic.Op.ltNot qq10 qq11 qq4) hs
                                                                     (Tropic.Step.of_zero qq10 qq4 true qq8)
                                                                   let qq14 := Tropic.Step.two qq10
                                                                   let qq15 := Tropic.Step.one qq10
                                                                   have qq16 := Tropic.Step.cmp_link qq10 qq14 qq4 qq15 (@And.left _ _ (@trop_std _)) qq13
                                                                   let qq17 := Tropic.Op.sub qq10 2 qq7
                                                                   let qq18 : (Tropic.Basis qq10) := { base := 17, env := Tropic.fork qq10 3 (Tropic.fork qq10 1 (Tropic.fork qq10 0 (fun h => qq15) fun h => qq3) (Tropic.fork qq10 2 (fun h =>
                                                                                                         qq4) fun h => qq5)) (Tropic.fork qq10 5 (Tropic.fork qq10 4 (fun h => qq6) fun h => qq7) (Tropic.fork qq10 6 (fun h => 2) fun h =>
                                                                     qq17)) }
                                                                   have qq19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq10 qq18 0 qq15 17 rfl rfl)
                                                                   have qq20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq14 _ qq19) 2
                                                                   have qq21 := @Iff.mp _ (¬Tropic.Cmp qq10 qq14 qq3 qq15) (@Iff.refl _) (@large D)
                                                                   have qq22 := Tropic.Step.prod_nz qq10 qq3 qq4 qq5 rfl (Tropic.Step.cmp_z _ _ _ _ qq21) qq13
                                                                   have qq23 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq10 qq18 1 qq3 17 rfl rfl) _ _ (Tropic.spot_intro qq10 qq18 2 qq4 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq10 qq18 3 qq5 17 rfl rfl) (@Eq.refl (Hy ℝ) qq5) qq22
                                                                   have qq24 := Tropic.Mag.ofUnit _ _ qq14 _ (Tropic.Mag.negUnit _ _ _ qq23)
                                                                   have qq27 := fun (qq25 : Tropic.Good qq10 false false qq6) => @Iff.mp (0 < qq6) (¬Tropic.Good qq10 true true qq6) (Tropic.Op.ltNot qq10 qq11 qq6) hα
                                                                     (Tropic.Step.of_zero qq10 qq6 true qq25)
                                                                   have qq28 := Tropic.Step.prod_nz qq10 qq5 qq6 qq7 rfl qq22 qq27
                                                                   have qq29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq10 qq18 3 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq10 qq18 4 qq6 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq10 qq18 5 qq7 17 rfl rfl) rfl qq28
                                                                   have qq30 := Tropic.Mag.ofUnit _ _ qq14 _ (Tropic.Mag.negUnit _ _ _ qq29)
                                                                   have qq31 := Tropic.Mag.plus _ _ _ _ qq20 _ (Tropic.Mag.plus _ _ _ _ qq24 _ qq30)
                                                                   have qq32 := Tropic.Mag.weak _ _ _ qq14 _ _ (Tropic.spot_intro qq10 qq18 0 qq15 17 rfl rfl) _ _ (Tropic.spot_intro qq10 qq18 2 qq4 17 rfl rfl) (@Tropic.Op.orElim _ _
                                                                     (@And.right _ _ (@trop_std _)) qq13) qq16 (Tropic.Mag.rootMark qq10 qq14)
                                                                   have qq33 := Tropic.Mag.weak _ _ _ qq14 _ _ (Tropic.spot_intro qq10 qq18 0 qq15 17 rfl rfl) _ _ (Tropic.spot_intro qq10 qq18 4 qq6 17 rfl rfl) (@Tropic.Op.orElim _ _
                                                                     (@And.right _ _ (@trop_std _)) qq27) qq16 (Tropic.Mag.rootMark qq10 qq14)
                                                                   have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq10 qq18 _ (@Tropic.Lin.rscale qq10 qq18 _ _ (@Tropic.spot_intro qq10 qq18 6 _ 17 rfl rfl) qq15 _
                                                                     (Tropic.spot_intro qq10 qq18 0 qq15 17 rfl rfl) 1 2 (@Tropic.Op.castRow qq10 2))) _ (@Tropic.Lin.rzNeg qq10 qq18 _ (@Tropic.Lin.radd qq10 qq18 qq17 _
                                                                     (@Tropic.spot_intro qq10 qq18 7 qq17 17 rfl rfl) qq7 _ (Tropic.spot_intro qq10 qq18 5 qq7 17 rfl rfl) _ _ (@Tropic.spot_intro qq10 qq18 6 _ 17 rfl rfl)
                                                                     (@Tropic.Op.subRow qq10 _ qq7)))
                                                                   have qq47 := fun (qq45 : ¬Tropic.Good qq10 true false qq4) => @Iff.mp (0 < qq4) (¬Tropic.Good qq10 true true qq4) (Tropic.Op.ltNot qq10 qq11 qq4) hs
                                                                     (Tropic.Step.sign_cover _ _ qq45)
                                                                   have qq48 := Tropic.Step.prod_sign qq10 qq3 qq4 qq5 rfl false false (trop_hnatCast D.n) (Classical.byContradiction qq47)
                                                                   have qq51 := fun (qq49 : ¬Tropic.Good qq10 true false qq6) => @Iff.mp (0 < qq6) (¬Tropic.Good qq10 true true qq6) (Tropic.Op.ltNot qq10 qq11 qq6) hα
                                                                     (Tropic.Step.sign_cover _ _ qq49)
                                                                   have qq52 := Tropic.Step.prod_sign qq10 qq5 qq6 qq7 rfl false false qq48 (Classical.byContradiction qq51)
                                                                   have qq54 := fun (qq44 : Tropic.Good qq10 true true qq7) => Tropic.Step.prod_nz qq10 qq5 qq6 qq7 rfl qq22 qq27 (Tropic.Step.sign_zero _ _ qq52 qq44)
                                                                   have qq59 := Tropic.checked qq10 qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 17 5)))))))) 17 rfl rfl
                                                                   have qq61 := fun (qq1 : ¬2 ≤ qq7) => have qq40 := (fun (qq38 : ¬Tropic.Good qq10 true false qq17) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq10 _ qq7)
                                                                     (@Tropic.Step.sign_cover qq10 qq17 qq38)) :); have qq41 := (Tropic.Lin.ofGood qq10 qq18 true qq7 false qq17 (Tropic.Pack.spot (Nat.pow 17 7))
                                                                     (Tropic.spot_intro qq10 qq18 7 qq17 17 rfl rfl) (Classical.byContradiction qq40) :); have qq56 := (fun (qq34 : ¬Tropic.Cmp qq10 qq14 qq7 qq15) =>
                                                                     have qq36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq10 qq18 0 qq15 17 rfl rfl) qq34 :); have qq37 := (Tropic.Lin.times qq10 qq18 true qq7
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) qq36 2 :); have qq42 := (Tropic.Lin.plus qq10 qq18 true qq7 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 17 0))) 2) qq37 (Tropic.Pack.spot (Nat.pow 17 7)) qq41 :); have qq43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq35) _ qq42 :);
                                                                     (Tropic.Lin.finish qq10 qq18 true qq7 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro qq10 qq18 5 qq7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 17 6)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) 2) (Tropic.Pack.spot (Nat.pow 17 7)))) qq43 0
                                                                     (@Tropic.checked qq10 qq18 _ 17 rfl rfl) qq54 :) :); have qq57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq10 qq18 5 qq7 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq10 qq18 0 qq15 17 rfl rfl) (Classical.byContradiction qq56) qq28 (Tropic.Mag.rootMark qq10 qq14) :); have qq58 := (Tropic.Mag.plus _ _ _ _ qq32 _
                                                                     (Tropic.Mag.plus _ _ _ _ qq33 _ qq57) :); have qq60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq10 qq18 0 qq15 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq10 qq18 1 qq3 17 rfl rfl) qq21 qq16 _ (Tropic.Mag.plus _ _ _ _ qq31 _ qq58) qq59 :); (Tropic.Mag.finish _ _ qq60 :)
                                                                   exact Classical.byContradiction qq61)
  have hJ := p.lo
  have hord : (p.ramp x).order = Square.Slot.m (std (actSlot q)) D.n := rfl
  have hN : 4 ≤ p.N := le_trans (by decide : 4 ≤ 64)
    (Nat.le_of_dvd (NeZero.pos _) p.many)
  refine ⟨core_actSlot q, ?_, p.dvd, ?_, ?_, ?_⟩
  · change 2 * Square.Slot.m (std (actSlot q)) D.n ≤ p.g.J
    (suffices qqq0 : ∀ (capture : ℕ), Nat.cast (nat_lit 2) ≤ Nat.cast capture * scale q → ∀ (capture_1 : ℕ), Nat.cast capture * (scale q * L u ^ OfNat.ofNat (nat_lit 2)) ≤ Nat.cast capture_1 → Nat.cast (nat_lit 2) * Stamp.m
       (actSlot q) capture ≤ capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := fixed ℝ
        have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let qq7 : (Hy ℝ) := hnatCast D.n
        let qq8 := scale q
        let qq20 := std (qq8 * L u ^ 2)
        let qq31 := Square.Slot.m (std (actSlot q)) D.n
        have qq48 := fun (qq1 : ShelfModel.Stage) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ (Nat.cast 2)) :); have qq46 := (fun
          (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 D.n qq2) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq7 _ (fun i => Nat.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq10 :);
          have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (std qq8) _ (fun i => qq8) qq11 (@Transfer.tr_std qq1 ℝ qq8) :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq7
          (std qq8)) _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (qq7 * std qq8) _ (fun i => Nat.cast (qq2 i) * qq8) qq6 qq13 :); have qq15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq14 :);
          have qq45 := (fun (qq16 : Reidx qq1) (qq17 : ∀ (i : ShelfModel.Sample), Nat.cast 2 ≤ Nat.cast (qq2 (qq16.run i)) * qq8) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq7 _ (fun i => Nat.cast (qq2 (qq16.run i)))
          (@Transfer.Prog.models_empty qq16.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq4 (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq16.stage)
          (@Rep.reidx qq1 _ _ D.n qq2 qq3 qq16))) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq20 _ (fun i => qq8 * L u ^ 2) qq21 (@Transfer.tr_std _ ℝ _) :); have qq23 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul qq7 qq20) _ qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (qq7 * qq20) _ (fun i => Nat.cast (qq2 (qq16.run i)) * (qq8 * L u ^ 2))
          (@Transfer.Prog.models_empty qq16.stage) qq23 :); have qq43 := (fun (qq18 : ShelfModel.Sample → ℕ) (qq19 : Rep qq16.stage p.g.J qq18) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq18
          (@Transfer.Prog.models_empty qq16.stage) qq19 :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast p.g.J) _ qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _
          (hnatCast p.g.J) _ (fun i => Nat.cast (qq18 i)) qq24 qq26 :); have qq28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq27 :); have qq42 := (fun (qq29 : Reidx qq16.stage) (qq30 : ∀ (i : ShelfModel.Sample), Nat.cast
          (qq2 (qq16.run (qq29.run i))) * (qq8 * L u ^ 2) ≤ Nat.cast (qq18 (qq29.run i))) => have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq29.stage)
          (@Transfer.tr_std qq29.stage ℕ (Nat.cast 2)) :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (Square.Slot.m._proof_1 (std (actSlot q)) D.n) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq29.stage) (@Transfer.tr_std _ _ _)) (@Rep.reidx _ _ _ D.n _ (@Rep.reidx qq1 _ _ D.n qq2 qq3 qq16) qq29)) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ qq31 _ (fun i => Stamp.m (actSlot q) (qq2 (qq16.run (qq29.run i)))) qq32 qq33 :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 qq31) _ qq34 :);
          have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * qq31) _ (fun i => Nat.cast 2 * Stamp.m (actSlot q) (qq2 (qq16.run (qq29.run i)))) (@Transfer.Prog.models_empty qq29.stage) qq35 :);
          have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ (fun i => qq18 (qq29.run i)) qq36 (Rep.reidx qq19 qq29) :); have qq38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq37 :); have qq40 := (fun
          (qq39 : ShelfModel.Sample) => qqq0 _ (qq17 (qq29.run qq39)) _ (qq30 qq39) :); (Transfer.doneBase qq29.stage _ (Transfer.finish _ _ qq38 qq40) :) :); (Transfer.dischargeProof _ _ _ hJ _ qq28 qq42 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq16.stage Type ℕ) qq43 :) :); (Transfer.dischargeProof _ _ _ hn _ qq15 qq45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq46 :)
        exact Transfer.doneClose _ _ qq48); clear hn hJ; intro capture hn capture hJ)
    exact padding u q _ _ hn hJ
  · rw [p.l_eq]
    (suffices qqq0 : ∀ (capture capture_1 : ℕ) {j j' : Fin capture}, j.val ≤ j'.val → col u q p.N x capture capture_1 j ≤ col u q p.N x capture capture_1 j' from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq7 := HFin p.g.J
        have qq23 := @pos u D q p
        let qq24 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty p.g.J) D.n
        let qq25 := Arr qq7 (fixed ℕ)
        have qq43 := fun (qq26 : ShelfModel.Stage) => have qq41 := (fun (qq27 : ShelfModel.Sample → ℕ) (qq28 : Rep qq26 p.g.J qq27) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq27
          (@Transfer.Prog.models_empty qq26) qq28 :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin
          (qq27 i)) (@Transfer.Prog.models_empty qq26) qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq33 (@Transfer.tr_std qq26 Type ℕ) :);
          have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq27 (@Transfer.Prog.models_empty qq26) qq28 :); have qq39 := (fun
          (qq29 : ShelfModel.Sample → ℕ) (qq30 : Rep qq26 D.n qq29) => have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq29 qq36 qq30 :); have qq38 := (@Transfer.Prog.fits qq26 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
          (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) qq24 qq25 (fun i => ⟨⟨PUnit.unit, qq27 i⟩, qq29 i⟩) qq37 qq35 :); (Transfer.doneBase qq26 _ qq38 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq26 Type ℕ) qq39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq26 Type ℕ) qq41 :)
        have qq44 := Transfer.doneClose _ _ qq43
        let qq45 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) qq24 qq25 qq44
        have qq72 := fun (qq1 : ShelfModel.Stage) => have qq70 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 p.g.J qq2) => have qq62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq63 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq62 :); have qq68 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 D.n qq4) => have qq61 := (fun (qq6 : Obj.El qq7)
          (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → Fin (qq2 (qq8.run i))) (qq10 : Rep qq8.stage qq6 qq9) => have qq57 := (fun (qq11 : Obj.El qq7) (qq12 : Reidx qq8.stage) (qq13 : (i : ShelfModel.Sample) → Fin (qq2 (qq8.run
          (qq12.run i)))) (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ (fun i => qq2 (qq8.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx
          (Rep.reidx qq3 qq8) qq12) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) qq7 _ qq6 _ (fun i => qq9 (qq12.run i)) qq15 (Rep.reidx qq10 qq12) :); have qq17 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 p.g.J qq6) _ qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qq6) _ (fun i => (qq9 (qq12.run i)).val) (@Transfer.Prog.models_empty qq12.stage) qq17 :);
          have qq19 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) qq7 _ qq11 _ qq13 qq15 qq14 :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 p.g.J qq11) _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (hval qq11) _ (fun i => (qq13 i).val) qq18 qq20 :); have qq22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq21 :); have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ qq44 _
          (@Transfer.Prog.models_push _ _ _ _ _ D.n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq12)) (@Rep.reidx _ _ _ D.n _
          (@Rep.reidx qq1 _ _ D.n qq4 qq5 qq8) qq12)) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq2 (qq8.run (qq12.run i)))) (@Transfer.Prog.models_empty qq12.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ qq15) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq47 (@Transfer.tr_std qq12.stage Type ℕ) :);
          have qq49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq25 _ qq45 _ (fun i => col u q p.N x (qq2 (qq8.run (qq12.run i))) (qq4 (qq8.run (qq12.run i)))) qq48 qq46 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) qq7 _ qq6 _ (fun i => qq9 (qq12.run i)) qq49 (Rep.reidx qq10 qq12) :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 (fixed ℕ) qq45 qq6) _ qq50 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (ieval qq45 qq6) _ (fun i => col u q p.N x (qq2 (qq8.run (qq12.run i))) (qq4 (qq8.run (qq12.run i))) (qq9 (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) qq51 :); have qq53 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) qq7 _ qq11 _ qq13 qq49 qq14 :); have qq54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 (fixed ℕ) qq45 qq11) _ qq53 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (ieval qq45 qq11) _ (fun i => col u q p.N x (qq2 (qq8.run (qq12.run i))) (qq4 (qq8.run (qq12.run i))) (qq13 i)) qq52 qq54 :); have qq56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq55 :);
          (Transfer.tr_arrow _ _ _ _ qq22 qq56 :) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ (fun i => qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :);
          have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq58 :); (@Transfer.tr_all qq8.stage qq7 (fun i => Fin (qq2 (qq8.run i))) (fun {j'} => hval qq6 ≤ hval j' → ieval qq45 qq6 ≤ ieval qq45 j') (fun i {j'} =>
          (qq9 i).val ≤ j'.val → col u q p.N x (qq2 (qq8.run i)) (qq4 (qq8.run i)) (qq9 i) ≤ col u q p.N x (qq2 (qq8.run i)) (qq4 (qq8.run i)) j') qq59 qq57 :) :); have qq64 := (@Transfer.tr_all qq1 qq7 (fun i => Fin (qq2 i)) (fun {j} =>
          ∀ {j' : Obj.El qq7}, hval j ≤ hval j' → ieval qq45 j ≤ ieval qq45 j') (fun i {j} => ∀ {j' : Fin (qq2 i)}, j.val ≤ j'.val → col u q p.N x (qq2 i) (qq4 i) j ≤ col u q p.N x (qq2 i) (qq4 i) j') qq63 qq61 :); have qq66 := (fun
          (qq65 : ShelfModel.Sample) => @qqq0 (qq2 qq65) (qq4 qq65) :); (Transfer.doneBase qq1 _ (@Transfer.finish _ _ _ qq64 qq66) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq68 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq70 :)
        exact @Transfer.doneClose _ _ qq72); intro capture capture)
    intro i j h
    exact col_mono _ _ _ _ _ _ (show i ≤ j from h)
  · rw [p.l_eq, hord]
    (suffices qqq0 : ∀ (capture capture_1 : ℕ) {j : Fin capture}, capture ≤ Nat.cast (nat_lit 2) * j.val → col u q p.N x capture capture_1 j = Stamp.m (actSlot q) capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq7 := HFin p.g.J
        have qq12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have qq20 := @pos u D q p
        let qq21 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty p.g.J) D.n
        let qq22 := Arr qq7 (fixed ℕ)
        have qq40 := fun (qq23 : ShelfModel.Stage) => have qq38 := (fun (qq24 : ShelfModel.Sample → ℕ) (qq25 : Rep qq23 p.g.J qq24) => have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq24
          (@Transfer.Prog.models_empty qq23) qq25 :); have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin
          (qq24 i)) (@Transfer.Prog.models_empty qq23) qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq30 (@Transfer.tr_std qq23 Type ℕ) :);
          have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq24 (@Transfer.Prog.models_empty qq23) qq25 :); have qq36 := (fun
          (qq26 : ShelfModel.Sample → ℕ) (qq27 : Rep qq23 D.n qq26) => have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq26 qq33 qq27 :); have qq35 := (@Transfer.Prog.fits qq23 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
          (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) qq21 qq22 (fun i => ⟨⟨PUnit.unit, qq24 i⟩, qq26 i⟩) qq34 qq32 :); (Transfer.doneBase qq23 _ qq35 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq23 Type ℕ) qq36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq23 Type ℕ) qq38 :)
        have qq41 := Transfer.doneClose _ _ qq40
        let qq42 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) qq21 qq22 qq41
        have qq62 := fun (qq1 : ShelfModel.Stage) => have qq60 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 p.g.J qq2) => have qq52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq52 :); have qq58 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 D.n qq4) => have qq51 := (fun (qq6 : Obj.El qq7)
          (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → Fin (qq2 (qq8.run i))) (qq10 : Rep qq8.stage qq6 qq9) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ (fun i => qq2 (qq8.run i))
          (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq8.stage) (@Transfer.tr_std qq8.stage ℕ
          (Nat.cast 2)) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) qq7 _ qq6 _ qq9 qq11 qq10 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 p.g.J qq6) _ qq14 :);
          have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qq6) _ (fun i => (qq9 i).val) qq13 qq15 :); have qq17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (hval qq6)) _ qq16 :);
          have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval qq6) _ (fun i => Nat.cast 2 * (qq9 i).val) qq11 qq17 :); have qq19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq18 :);
          have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => Fin (qq2 (qq8.run i))) (@Transfer.Prog.models_empty qq8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq11) :);
          have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq43 (@Transfer.tr_std qq8.stage Type ℕ) :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ qq41 _
          (@Transfer.Prog.models_push _ _ _ _ _ D.n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8)) (@Rep.reidx qq1 _ _ D.n qq4 qq5 qq8)) :);
          have qq46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq22 _ qq42 _ (fun i => col u q p.N x (qq2 (qq8.run i)) (qq4 (qq8.run i))) qq44 qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) qq7 _ qq6 _ qq9 qq46 qq10 :); have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 (fixed ℕ) qq42 qq6) _ qq47 :); have qq49 := (Transfer.Prog.rep_read _ _ _ _ _ (Square.Slot.m._proof_1 (std
          (actSlot q)) D.n) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq8.stage) (@Transfer.tr_std _ _ _)) (@Rep.reidx qq1 _ _ D.n qq4 qq5 qq8)) :);
          have qq50 := (Transfer.tr_eq _ _ (ieval qq42 qq6) (Square.Slot.m (std (actSlot q)) D.n) _ _ qq48 qq49 :); (Transfer.tr_arrow _ _ _ _ qq19 qq50 :) :); have qq54 := (@Transfer.tr_all qq1 qq7 (fun i => Fin (qq2 i)) (fun {j} =>
          p.g.J ≤ 2 * hval j → ieval qq42 j = Square.Slot.m (std (actSlot q)) D.n) (fun i {j} => qq2 i ≤ Nat.cast 2 * j.val → col u q p.N x (qq2 i) (qq4 i) j = Stamp.m (actSlot q) (qq4 i)) qq53 qq51 :); have qq56 := (fun
          (qq55 : ShelfModel.Sample) => @qqq0 (qq2 qq55) (qq4 qq55) :); (Transfer.doneBase qq1 _ (@Transfer.finish _ _ _ qq54 qq56) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq58 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq60 :)
        exact @Transfer.doneClose _ _ qq62); intro capture capture)
    intro i
    exact col_edge _ _ _ _ _ _ hN hx i
  · rw [p.l_eq, hord]
    (suffices qqq0 : OfNat.ofNat (nat_lit 0) < slack D → ∀ (capture : ℕ), Nat.cast (R := ℝ) (nat_lit 2) ≤ Nat.cast (R := ℝ) capture * scale q * slack D → ∀ (capture_1 : ℕ), Nat.cast (R := ℝ) capture * (scale q * L u ^ OfNat.ofNat
       (nat_lit 2)) ≤ Nat.cast (R := ℝ) capture_1 → ∀ {j j' : Fin capture_1}, j.val ≤ j'.val → Nat.cast (R := ℝ) (col u q p.N x capture_1 capture j') - Nat.cast (R := ℝ) (col u q p.N x capture_1 capture j) ≤ Nat.cast
       (R := ℝ) j'.val - Nat.cast (R := ℝ) j.val + slack D * Nat.cast (R := ℝ) (Stamp.m (actSlot q) capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq2 := fixed ℝ
        let qq4 := std (slack D)
        have qq12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let qq14 := hnatCast (α := ℝ) D.n
        let qq15 := scale q
        let qq16 := qq14 * std qq15
        have qq17 := @instMulHy._proof_1 ℝ Real.instMul qq14 (std qq15)
        let qq31 := p.g.J
        let qq32 := std (qq15 * L u ^ 2)
        let qq44 := HFin qq31
        have qq62 := @pos u D q p
        let qq63 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq31) D.n
        let qq64 := Arr qq44 (fixed ℕ)
        have qq82 := fun (qq65 : ShelfModel.Stage) => have qq80 := (fun (qq66 : ShelfModel.Sample → ℕ) (qq67 : Rep qq65 qq31 qq66) => have qq70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq31 _ qq66
          (@Transfer.Prog.models_empty qq65) qq67 :); have qq71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq44 _ (fun i => Fin
          (qq66 i)) (@Transfer.Prog.models_empty qq65) qq71 :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq72 (@Transfer.tr_std qq65 Type ℕ) :);
          have qq74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq73 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ p.g.J _ qq66 (@Transfer.Prog.models_empty qq65) qq67 :); have qq78 := (fun
          (qq68 : ShelfModel.Sample → ℕ) (qq69 : Rep qq65 D.n qq68) => have qq76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq68 qq75 qq69 :); have qq77 := (@Transfer.Prog.fits qq65 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
          (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) qq63 qq64 (fun i => ⟨⟨PUnit.unit, qq66 i⟩, qq68 i⟩) qq76 qq74 :); (Transfer.doneBase qq65 _ qq77 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq65 Type ℕ) qq78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq65 Type ℕ) qq80 :)
        have qq83 := Transfer.doneClose _ _ qq82
        let qq84 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ => col u q p.N x ρ.1.2 ρ.2) qq63 qq64 qq83
        let qq107 := Square.Slot.m (std (actSlot q)) D.n
        let qq108 := hnatCast (α := ℝ) qq107
        let qq109 := qq4 * qq108
        have qq142 := fun (qq1 : ShelfModel.Stage) => have qq3 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ 0) :); have qq5 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) qq2 _ qq4 _ (fun i => slack D) qq3 (@Transfer.tr_std qq1 ℝ (slack D)) :); have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq5 :); have qq141 := (fun (qq7 : Reidx qq1)
          (qq8 : ∀ (i : ShelfModel.Sample), 0 < slack D) => have qq11 := (@Transfer.tr_std qq7.stage ℝ (Nat.cast (R := ℝ) 2) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ 2 _ (fun i => Nat.cast (R := ℝ) 2)
          (@Transfer.Prog.models_empty qq7.stage) qq11 :); have qq139 := (fun (qq9 : ShelfModel.Sample → ℕ) (qq10 : Rep qq7.stage D.n qq9) => have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq9
          (@Transfer.Prog.models_empty qq7.stage) qq10 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq14 _ (fun i =>
          Nat.cast (R := ℝ) (qq9 i)) (@Transfer.Prog.models_empty qq7.stage) qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (std qq15) _ (fun i => qq15) qq20 (@Transfer.tr_std qq7.stage ℝ qq15) :);
          have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq16 _ (fun i => Nat.cast (R := ℝ) (qq9 i) * qq15) (@Transfer.Prog.models_empty qq7.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq17 _ qq21) :);
          have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq4 _ (fun i => slack D) qq22 (@Transfer.tr_std qq7.stage ℝ (slack D)) :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul qq16 qq4) _ qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (qq16 * qq4) _ (fun i => Nat.cast (R := ℝ) (qq9 i) * qq15 * slack D) qq13 qq24 :);
          have qq26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq25 :); have qq138 := (fun (qq27 : Reidx qq7.stage) (qq28 : ∀ (i : ShelfModel.Sample), Nat.cast (R := ℝ) 2 ≤ Nat.cast (R := ℝ) (qq9
          (qq27.run i)) * qq15 * slack D) => have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq14 _ (fun i => Nat.cast (R := ℝ) (qq9 (qq27.run i))) (@Transfer.Prog.models_empty qq27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq2
          (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq27.stage) (@Rep.reidx _ _ _ D.n qq9 qq10 qq27))) :); have qq34 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) qq2 _ qq32 _ ((fun i => qq15 * L u ^ 2 : (ShelfModel.Sample → ℝ)) :) qq33 (@Transfer.tr_std _ ℝ _) :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq14 qq32) _ qq34 :);
          have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (qq14 * qq32) _ (fun i => Nat.cast (R := ℝ) (qq9 (qq27.run i)) * (qq15 * L u ^ 2) :) (@Transfer.Prog.models_empty qq27.stage) qq35 :); have qq136 := (fun
          (qq29 : ShelfModel.Sample → ℕ) (qq30 : Rep qq27.stage qq31 qq29) => have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq31 _ qq29 (@Transfer.Prog.models_empty qq27.stage) qq30 :);
          have qq38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast qq31) _ qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (hnatCast (α := ℝ) qq31) _ (fun i => Nat.cast (R := ℝ)
          (qq29 i)) qq36 qq38 :); have qq40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq39 :); have qq135 := (fun (qq41 : Reidx qq27.stage) (qq42 : (∀ (i : ShelfModel.Sample), Nat.cast (R := ℝ) (qq9 (qq27.run
          (qq41.run i))) * (qq15 * L u ^ 2) ≤ Nat.cast (R := ℝ) (qq29 (qq41.run i)) :)) =>
          have qq129 : (∀ (qq43 : Obj.El qq44) (qq45 : Reidx qq41.stage) (qq46 : (i : ShelfModel.Sample) → Fin (qq29 (qq41.run (qq45.run i)))), Rep qq45.stage qq43 qq46 → Transfer.Tr qq45.stage
            (∀ (x : Obj.El qq44), hval qq43 ≤ hval x → hnatCast (α := ℝ) (ieval qq84 x) - hnatCast (α := ℝ) (ieval qq84 qq43) ≤ hnatCast (α := ℝ) (hval x) - hnatCast (α := ℝ) (hval qq43) + qq109) fun i => ∀ (y : Fin (qq29 (qq41.run
            (qq45.run i)))), (qq46 i).val ≤ y.val → Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run i))) (qq9 (qq27.run (qq41.run (qq45.run i)))) y) - Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run i))) (qq9 (qq27.run
            (qq41.run (qq45.run i)))) (qq46 i)) ≤ Nat.cast (R := ℝ) y.val - Nat.cast (R := ℝ) (qq46 i).val + slack D * Nat.cast (R := ℝ) (Stamp.m (actSlot q) (qq9 (qq27.run (qq41.run (qq45.run i)))))) := (fun (qq43 : Obj.El qq44)
          (qq45 : Reidx qq41.stage) (qq46 : (i : ShelfModel.Sample) → Fin (qq29 (qq41.run (qq45.run i)))) (qq47 : Rep qq45.stage qq43 qq46) => have qq48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq31 _ (fun i => qq29
          (qq41.run (qq45.run i))) (@Transfer.Prog.models_empty qq45.stage) (Rep.reidx (Rep.reidx qq30 qq41) qq45) :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq48 :); let qq87 := (ieval qq84 qq43 :);
          let qq88 := (hnatCast (α := ℝ) qq87 :); have qq90 := (Rep.reidx (Rep.reidx (Rep.reidx qq10 qq27) qq41) qq45 :); have qq114 := (@hnatCast._proof_1 ℝ Real.instNatCast (hval qq43) :);
          have qq127 : (∀ (qq50 : Obj.El qq44), ∀ (qq51 : Reidx qq45.stage), ∀ (qq52 : (i : ShelfModel.Sample) → Fin (qq29 (qq41.run (qq45.run (qq51.run i))))), (Rep qq51.stage qq50 qq52) → @Transfer.Tr qq51.stage (Transfer.Prog.readProp
            ((_ : (_ : Unit) × ℕ) × ℕ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval qq43))
            (hval qq50)) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) qq2 (Transfer.Prog.push Unit (fun ρ => ℝ) qq2 Transfer.Prog.empty (hnatCast (α := ℝ)
            (ieval qq84 qq50) - qq88)) (hnatCast (α := ℝ) (hval qq50) - hnatCast (α := ℝ) (hval qq43) + qq109))) (fun (i : ShelfModel.Sample) => (@LE.le ℕ _ (@Sigma.snd Unit (fun ρ => ℕ) (@Sigma.fst ((_ : Unit) × ℕ) (fun ρ => ℕ)
            (⟨⟨(), (qq46 (qq51.run i)).val⟩, (qq52 i).val⟩))) (@Sigma.snd ((_ : Unit) × ℕ) (fun ρ => ℕ) (⟨⟨(), (qq46 (qq51.run i)).val⟩, (qq52 i).val⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ)
            (⟨⟨(), Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq52 i)) - Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9
            (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq46 (qq51.run i)))⟩, Nat.cast (R := ℝ) (qq52 i).val - Nat.cast (R := ℝ) (qq46 (qq51.run i)).val + slack D * Nat.cast (R := ℝ) (Stamp.m (actSlot q) (qq9 (qq27.run (qq41.run
            (qq45.run (qq51.run i))))))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq52 i)) - Nat.cast
            (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq46 (qq51.run i)))⟩, Nat.cast (R := ℝ) (qq52 i).val - Nat.cast (R := ℝ) (qq46
            (qq51.run i)).val + slack D * Nat.cast (R := ℝ) (Stamp.m (actSlot q) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))))⟩)))) := (fun (qq50 : Obj.El qq44) (qq51 : Reidx qq45.stage) (qq52 : (i : ShelfModel.Sample) → Fin (qq29
          (qq41.run (qq45.run (qq51.run i))))) (qq53 : Rep qq51.stage qq50 qq52) => have qq54 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq31 qq43) _ (@Transfer.Prog.models_push _ _ _ qq44 _ qq43 _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ qq31 _ _ (@Transfer.Prog.models_empty qq51.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq30 qq41) qq45) qq51)) (@Rep.reidx _ qq44 _ qq43 qq46 qq47 qq51)) :); have qq55 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (hval qq43) _ (fun i => (qq46 (qq51.run i)).val) (@Transfer.Prog.models_empty qq51.stage) qq54 :); have qq56 := (Rep.reidx (Rep.reidx (Rep.reidx qq30 qq41) qq45) qq51 :);
          have qq57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq31 _ (fun i => qq29 (qq41.run (qq45.run (qq51.run i)))) (@Transfer.Prog.models_empty qq51.stage) qq56 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.2) qq44 _ qq50 _ qq52 qq57 qq53 :); have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq31 qq50) _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qq50) _ (fun i =>
          (qq52 i).val) qq55 qq59 :); have qq61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq60 :); let qq85 := (ieval qq84 qq50 :); let qq86 := (hnatCast (α := ℝ) qq85 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ p.g.J _ (fun i => qq29 (qq41.run (qq45.run (qq51.run i)))) (@Transfer.Prog.models_empty qq51.stage) qq56 :); have qq91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => qq9 (qq27.run (qq41.run
          (qq45.run (qq51.run i))))) qq89 (Rep.reidx qq90 qq51) :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq44 _ (fun i => Fin (qq29 (qq41.run (qq45.run (qq51.run i)))))
          (@Transfer.Prog.models_empty qq51.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq57) :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq92
          (@Transfer.tr_std qq51.stage Type ℕ) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq64 _ qq84 _ (fun i => col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run
          (qq51.run i)))))) qq93 (Transfer.Prog.rep_read _ _ _ _ _ qq83 _ qq91) :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq44 _ qq50 _ qq52 qq94 qq53 :); have qq96 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 qq44 (fixed ℕ) qq84 qq50) _ qq95 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq85 _ (fun i => col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run
          (qq51.run i))))) (qq52 i)) (@Transfer.Prog.models_empty qq51.stage) qq96 :); have qq98 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast qq85) _ qq97 :); have qq99 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) qq2 _ qq86 _ (fun i => Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq52 i))) (@Transfer.Prog.models_empty qq51.stage) qq98 :);
          have qq100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq44 (fixed ℕ) qq84 qq43) _ (@Transfer.Prog.models_push _ _ _ qq44 _ qq43 _ _ qq94 (@Rep.reidx _ qq44 _ qq43 qq46 qq47 qq51)) :);
          have qq101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq87 _ (fun i => col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq46 (qq51.run i)))
          (@Transfer.Prog.models_empty qq51.stage) qq100 :); have qq102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast qq87) _ qq101 :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq88 _
          (fun i => Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq46 (qq51.run i)))) qq99 qq102 :); have qq104 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℝ Real.instSub qq86 qq88) _ qq103 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (qq86 - qq88) _ (fun i => Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9
          (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq52 i)) - Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run (qq51.run i)))) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))) (qq46 (qq51.run i))))
          (@Transfer.Prog.models_empty qq51.stage) qq104 :); let qq106 := (hnatCast (α := ℝ) (hval qq50) - hnatCast (α := ℝ) (hval qq43) :); have qq110 := (@instSubHy._proof_1 ℝ Real.instSub (hnatCast (α := ℝ) (hval qq50)) (hnatCast
          (α := ℝ) (hval qq43)) :); have qq111 := (@hnatCast._proof_1 ℝ Real.instNatCast (hval qq50) :); have qq112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qq50) _ (fun i => (qq52 i).val)
          (@Transfer.Prog.models_empty qq51.stage) qq59 :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (hnatCast (α := ℝ) (hval qq50)) _ (fun i => Nat.cast (R := ℝ) (qq52 i).val) (@Transfer.Prog.models_empty qq51.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ qq111 _ qq112) :); have qq115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (hnatCast (α := ℝ) (hval qq43)) _ (fun i => Nat.cast (R := ℝ) (qq46 (qq51.run i)).val) qq113
          (Transfer.Prog.rep_read _ _ _ _ _ qq114 _ qq55) :); have qq116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq106 _ (fun i => Nat.cast (R := ℝ) (qq52 i).val - Nat.cast (R := ℝ) (qq46 (qq51.run i)).val)
          (@Transfer.Prog.models_empty qq51.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq110 _ qq115) :); have qq117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq4 _ (fun i => slack D) (@Transfer.Prog.models_empty qq51.stage)
          (@Transfer.tr_std qq51.stage ℝ (slack D)) :); have qq118 := (Transfer.Prog.rep_read _ _ _ _ _ (Square.Slot.m._proof_1 (std (actSlot q)) D.n) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq51.stage) (@Transfer.tr_std _ _ _)) (Rep.reidx qq90 qq51)) :); have qq119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq107 _ (fun i => Stamp.m (actSlot q) (qq9
          (qq27.run (qq41.run (qq45.run (qq51.run i)))))) (@Transfer.Prog.models_empty qq51.stage) qq118 :); have qq120 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast qq107) _ qq119 :);
          have qq121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq108 _ (fun i => Nat.cast (R := ℝ) (Stamp.m (actSlot q) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))))) qq117 qq120 :);
          have qq122 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq4 qq108) _ qq121 :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ qq109 _ (fun i => slack D * Nat.cast (R := ℝ) (Stamp.m
          (actSlot q) (qq9 (qq27.run (qq41.run (qq45.run (qq51.run i))))))) qq116 qq122 :); have qq124 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq106 qq109) _ qq123 :);
          have qq125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq2 _ (qq106 + qq109) _ (fun i => Nat.cast (R := ℝ) (qq52 i).val - Nat.cast (R := ℝ) (qq46 (qq51.run i)).val + slack D * Nat.cast (R := ℝ) (Stamp.m (actSlot q) (qq9 (qq27.run
          (qq41.run (qq45.run (qq51.run i))))))) qq105 qq124 :); have qq126 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq125 :); (Transfer.tr_arrow _ _ _ _ qq61 qq126 :) :); (@Transfer.tr_all qq45.stage qq44 (fun i => Fin
          (qq29 (qq41.run (qq45.run i)))) (fun {j'} => hval qq43 ≤ hval j' → hnatCast (α := ℝ) (ieval qq84 j') - qq88 ≤ hnatCast (α := ℝ) (hval j') - hnatCast (α := ℝ) (hval qq43) + qq109) (fun i {j'} => (qq46 i).val ≤ j'.val → Nat.cast
          (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run i))) (qq9 (qq27.run (qq41.run (qq45.run i)))) j') - Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run (qq45.run i))) (qq9 (qq27.run (qq41.run (qq45.run i)))) (qq46 i)) ≤ Nat.cast
          (R := ℝ) j'.val - Nat.cast (R := ℝ) (qq46 i).val + slack D * Nat.cast (R := ℝ) (Stamp.m (actSlot q) (qq9 (qq27.run (qq41.run (qq45.run i)))))) qq49 qq127 :) :); have qq130 := (Transfer.tr_all qq44 _ (fun {j} =>
          ∀ {j' : Obj.El qq44}, hval j ≤ hval j' → hnatCast (α := ℝ) (ieval qq84 j') - hnatCast (α := ℝ) (ieval qq84 j) ≤ hnatCast (α := ℝ) (hval j') - hnatCast (α := ℝ) (hval j) + qq109) (fun i {j} => ∀ {j' : Fin (qq29
          (qq41.run i))}, j.val ≤ j'.val → Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run i)) (qq9 (qq27.run (qq41.run i))) j') - Nat.cast (R := ℝ) (col u q p.N x (qq29 (qq41.run i)) (qq9 (qq27.run (qq41.run i))) j) ≤ Nat.cast
          (R := ℝ) j'.val - Nat.cast (R := ℝ) j.val + slack D * Nat.cast (R := ℝ) (Stamp.m (actSlot q) (qq9 (qq27.run (qq41.run i))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq31 _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ qq29 qq30 qq41))) qq129 :); have qq133 := (fun (qq131 : ShelfModel.Sample) => have qq132 := (@qqq0 (qq8 (qq27.run (qq41.run qq131))) _ (qq28 (qq41.run qq131)) _ (qq42 qq131) :);
          (@qq132 :) :); (Transfer.doneBase qq41.stage _ (@Transfer.finish _ _ _ qq130 qq133) :) :); (Transfer.dischargeProof _ _ _ hJ _ qq40 qq135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq27.stage Type ℕ) qq136 :) :);
          (Transfer.dischargeProof _ _ _ hn' _ qq26 qq138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq7.stage Type ℕ) qq139 :) :); (Transfer.dischargeProof _ _ _ hα _ qq6 qq141 :)
        exact @Transfer.doneClose _ _ qq142); clear hα hn' hJ; intro hα capture hn' capture hJ)
    exact fun {i j} h ↦ col_ramp _ _ _ _ _ _ hα p.fine hJ hn' i j h

lemma ratio_bounds : 0 ≤ sts ((p.g.J : ℝˢ) / (D.n : ℝˢ)) ∧
    sts ((p.g.J : ℝˢ) / (D.n : ℝˢ)) ≤ 2 * (scale q * u.L ^ 2) := by
  have hn : (0 : ℝˢ) < D.n := by (set_option backward.isDefEq.respectTransparency false in
                                  let qq2 : (Hy ℝ) := hnatCast D.n
                                  have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                  have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Tropic.Step.two qq4) qq2 (Tropic.Step.one qq4)) (@Iff.refl _) (@large D)
                                  have qq8 := fun (qq5 : Tropic.Good qq4 true true qq2) => have qq6 := (Tropic.Step.sign_zero qq4 qq2 (trop_hnatCast D.n) qq5 :); (Tropic.Step.cmp_z _ _ _ _ qq7 qq6 :)
                                  have qq9 := @Iff.mpr (0 < qq2) (¬Tropic.Good qq4 true true qq2) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq2) qq8
                                  exact Classical.byContradiction (fun (qq1 : ¬0 < qq2) => qq1 qq9))
  have h₁ : (0 : ℝˢ) ≤ (p.g.J : ℝˢ) / (D.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                        have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        have qq3 := Tropic.Op.divRow ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (hnatCast p.g.J) (hnatCast D.n)
                                                        have qq4 := Tropic.Step.inv_good ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (hnatCast D.n)
                                                          (Tropic.Op.inv { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (hnatCast D.n)) rfl true false
                                                        have qq5 := Tropic.Step.prod_sign ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (hnatCast p.g.J)
                                                          (Tropic.Op.inv { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (hnatCast D.n)) (hnatCast p.g.J / hnatCast D.n) qq3 false false
                                                          (trop_hnatCast p.g.J) (Iff.mpr qq4 (trop_hnatCast D.n))
                                                        have qq6 := fun (qq1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 0 (hnatCast p.g.J / hnatCast D.n))) => qq1 qq5
                                                        exact Classical.byContradiction qq6)
  have h₂ : (p.g.J : ℝˢ) / (D.n : ℝˢ) ≤ std (2 * (scale q * u.L ^ 2)) := by
    rw [div_le_iff₀ hn, mul_comm]
    exact p.hi
  have h := has_sts (show (p.g.J : ℝˢ) / (D.n : ℝˢ) ≼ 1 by (set_option backward.isDefEq.respectTransparency false in
                                                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let qq3 : (Hy ℝ) := hnatCast p.g.J / hnatCast D.n
                                                            have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                            let qq7 := Tropic.Step.one qq6
                                                            have qq9 := fun (qq4 : Tropic.Good qq6 false false qq7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq4)
                                                            let qq11 := 2 * (scale q * L u ^ 2)
                                                            let qq12 := std qq11
                                                            let qq13 := Tropic.Op.sub qq6 qq3 qq12
                                                            let qq14 : (Tropic.Basis qq6) := { base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq7) fun h => qq3) (Tropic.fork qq6 2 (fun h => qq12) fun h => qq13) }
                                                            have qq16 := @Iff.mp _ (Tropic.Good qq6 true true qq13) (Tropic.Op.leSub qq6 qq3 qq12) h₂
                                                            have qq17 := Tropic.Lin.ofGood _ _ _ qq3 _ _ _ (Tropic.spot_intro qq6 qq14 3 qq13 7 rfl rfl) qq16
                                                            have qq21 := Tropic.Op.divRow qq6 (hnatCast p.g.J) (hnatCast D.n)
                                                            let qq22 := Tropic.Op.inv qq6 (hnatCast D.n)
                                                            have qq23 := Tropic.Step.inv_good qq6 (hnatCast D.n) qq22 rfl true false
                                                            have qq24 := Tropic.Step.prod_sign qq6 (hnatCast p.g.J) qq22 qq3 qq21 false false (trop_hnatCast p.g.J) (Iff.mpr qq23 (trop_hnatCast D.n))
                                                            let qq25 := Tropic.Step.two qq6
                                                            have qq32 := @And.left (Grow 2 qq12 1) (qq12 = 0 ∨ Grow 2 1 qq12) (trop_std qq11)
                                                            have qq35 := Tropic.checked qq6 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                            have qq37 := fun (qq1 : ¬Grow 2 qq3 1) => have qq27 := (fun (qq20 : Tropic.Good qq6 true true qq3) => Tropic.Step.cmp_z qq6 qq25 qq3 qq7 qq1
                                                              (Tropic.Step.sign_zero _ _ qq24 qq20) :); have qq29 := (fun (qq10 : ¬Tropic.Promo qq6 true qq3 qq12) => have qq15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                              (Tropic.spot_intro qq6 qq14 2 qq12 7 rfl rfl) qq10 :); have qq18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) qq15 (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 7 3))) qq17 :); have qq19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 _ _ qq3 _ (@Tropic.Lin.radd qq6 _ _ _
                                                              (@Tropic.spot_intro qq6 _ 3 _ 7 rfl rfl) qq12 _ (@Tropic.spot_intro qq6 _ 2 qq12 7 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 _ 1 qq3 7 rfl rfl)
                                                              (@Tropic.Op.subRow qq6 qq3 qq12))) _ qq18 :); (Tropic.Lin.finish qq6 qq14 true qq3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro qq6 _ 1 qq3 7 rfl rfl)
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) qq19 0
                                                              (@Tropic.checked qq6 qq14 _ 7 rfl rfl) qq27 :) :); have qq30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq29) :);
                                                              have qq31 := (Tropic.Step.cmp_link _ qq25 _ _ qq30 (Tropic.Step.cmp_z qq6 qq25 qq3 qq7 qq1) :); have qq33 := (Tropic.Mag.weak _ _ _ qq25 _ _
                                                              (Tropic.spot_intro qq6 qq14 2 qq12 7 rfl rfl) _ _ (Tropic.spot_intro qq6 qq14 0 qq7 7 rfl rfl) qq32 qq31 (Tropic.Mag.rootMark qq6 qq25) :);
                                                              have qq34 := (Tropic.Mag.weak _ _ _ qq25 _ _ (Tropic.spot_intro qq6 qq14 1 qq3 7 rfl rfl) _ _ (Tropic.spot_intro qq6 qq14 2 qq12 7 rfl rfl) qq30
                                                              (Tropic.Step.cmp_z qq6 qq25 qq3 qq7 qq1) (Tropic.Mag.rootMark qq6 qq25) :); have qq36 := (Tropic.Mag.forceOut _ _ _ qq25 _ _ (Tropic.spot_intro qq6 qq14 0 qq7 7 rfl rfl) _ _
                                                              (Tropic.spot_intro qq6 qq14 1 qq3 7 rfl rfl) qq1 qq9 _ (Tropic.Mag.plus _ _ _ _ qq33 _ qq34) qq35 :); (Tropic.Mag.finish _ _ qq36 :)
                                                            exact Classical.byContradiction qq37))
  refine ⟨(HasSt.zero.le h).mpr ?_, (h.le (HasSt.of_std _)).mpr ?_⟩ <;> (first
                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            let qq3 : (Hy ℝ) := hnatCast p.g.J / hnatCast D.n
                                                                            have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                            let qq6 := 0 - qq3
                                                                            let qq7 := Tropic.Step.zero qq5
                                                                            let qq8 := max qq6 0
                                                                            let qq9 := Tropic.Op.sub qq5 qq8 qq6
                                                                            let qq10 := Tropic.Op.sub qq5 qq8 qq7
                                                                            let qq11 : (Tropic.Basis qq5) := { base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq6) (Tropic.fork qq5 1 (fun h => qq3) fun h => qq7))
                                                                                                                 (Tropic.fork qq5 3 (fun h => qq9) (Tropic.fork qq5 4 (fun h => qq8) fun h => qq10)) }
                                                                            have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq11 3 qq9 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq11 0 qq6 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro qq5 qq11 4 qq8 13 rfl rfl) (Tropic.Op.subRow qq5 qq8 qq6)
                                                                            have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq11 5 qq10 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq11 2 qq7 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro qq5 qq11 4 qq8 13 rfl rfl) (Tropic.Op.subRow qq5 qq8 qq7)
                                                                            have qq14 := Tropic.Lin.rzPlus _ _ _ qq12 _ (Tropic.Lin.rzNeg _ _ _ qq13)
                                                                            have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq11 0 qq6 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq11 1 qq3 13 rfl rfl) _ _
                                                                              (Tropic.spot_intro qq5 qq11 2 qq7 13 rfl rfl) (Tropic.Op.subRow qq5 qq7 qq3)
                                                                            have qq16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq15) _ qq14
                                                                            have qq17 := Tropic.Op.divRow qq5 (hnatCast p.g.J) (hnatCast D.n)
                                                                            let qq18 := Tropic.Op.inv qq5 (hnatCast D.n)
                                                                            have qq19 := Tropic.Step.inv_good qq5 (hnatCast D.n) qq18 rfl true false
                                                                            have qq20 := Tropic.Step.prod_sign qq5 (hnatCast p.g.J) qq18 qq3 qq17 false false (trop_hnatCast p.g.J) (Iff.mpr qq19 (trop_hnatCast D.n))
                                                                            have qq21 := Tropic.Lin.ofGood qq5 qq11 true qq10 false qq3 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq5 qq11 1 qq3 13 rfl rfl) qq20
                                                                            let qq24 := Tropic.Step.two qq5
                                                                            have qq28 := Tropic.Lin.ofGood _ _ false qq8 false _ _ (Tropic.spot_intro qq5 qq11 2 qq7 13 rfl rfl) rfl
                                                                            have qq32 := Tropic.checked qq5 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                              (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                                              (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 4)) 1))) 13 rfl rfl
                                                                            have qq46 := fun (qq1 : ¬AlmostLE 2 0 qq3) => have qq26 := (fun (qq25 : ¬Tropic.Cmp qq5 qq24 (Tropic.Step.one qq5) qq8) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq25) :);
                                                                              have qq27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq26) (@Tropic.Step.cmp_z qq5 qq24 _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have qq34 := (fun
                                                                              (qq23 : ¬Tropic.Cmp qq5 qq24 qq8 qq10) => have qq29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq11 5 qq10 13 rfl rfl) qq23 :);
                                                                              have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 2)) qq28 (Tropic.Pack.spot (Nat.pow 13 5)) qq29 :); have qq31 := (Tropic.Lin.plus _ _ _ _ _
                                                                              (@Tropic.Lin.ofZero qq5 qq11 _ qq8 _ (Tropic.Lin.rzNeg _ _ _ qq13)) _ qq30 :); (Tropic.Lin.finish qq5 qq11 false qq8 false (Tropic.Pack.spot (Nat.pow 13 4))
                                                                              (Tropic.spot_intro qq5 qq11 4 qq8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                              (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                                              (Nat.pow 13 5)))) qq31 0 qq32 qq27 :) :); have qq36 := (fun (qq22 : ¬Tropic.Good qq5 false false qq9) => Tropic.Step.cmp_link _ _ _ _
                                                                              (Classical.byContradiction qq34) qq27 (Tropic.Op.maxComp qq5 qq6 qq7 qq22) :); have qq37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq36) :);
                                                                              have qq38 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq5 qq11 3 qq9 13 rfl rfl) qq37 :); have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                              (Nat.pow 13 1)) qq21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) qq38 :); have qq40 := (Tropic.Lin.plus _ _ _ _ _
                                                                              (Tropic.Lin.ofZero _ _ true qq10 _ qq16) _ qq39 :); have qq44 := (fun (qq41 : Tropic.Good qq5 true true qq10) => have qq42 := (Tropic.Step.sign_zero _ qq10
                                                                              (Tropic.Op.maxY qq5 qq6 qq7) qq41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq34) qq27 qq42 :) :);
                                                                              (Tropic.Lin.finish qq5 qq11 true qq10 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 13 3))))) qq40 0 (@Tropic.checked qq5 qq11 _ 13 rfl rfl) qq44 :)
                                                                            exact Classical.byContradiction qq46)
                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            let qq3 := std (2 * (scale q * L u ^ 2))
                                                                            have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                            let qq6 := hnatCast p.g.J / hnatCast D.n - qq3
                                                                            let qq7 := max qq6 0
                                                                            let qq8 := Tropic.Op.sub qq5 qq7 (Tropic.Step.zero qq5)
                                                                            let qq9 : (Tropic.Basis qq5) := { base := 11, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Op.sub qq5 qq7 qq6) fun h => qq6) (Tropic.fork qq5 2
                                                                              (fun h => qq7) (Tropic.fork qq5 3 (fun h => qq8) fun h => Tropic.Step.zero qq5)) }
                                                                            have qq10 := Tropic.spot_intro qq5 qq9 0 (Tropic.Op.sub qq5 qq7 qq6) 11 rfl rfl
                                                                            have qq11 := Tropic.Lin.radd _ _ _ _ qq10 _ _ (Tropic.spot_intro qq5 qq9 1 qq6 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq9 2 qq7 11 rfl rfl)
                                                                              (Tropic.Op.subRow qq5 qq7 qq6)
                                                                            have qq12 := Tropic.spot_intro qq5 qq9 4 (Tropic.Step.zero qq5) 11 rfl rfl
                                                                            have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq9 3 qq8 11 rfl rfl) _ _ qq12 _ _ (Tropic.spot_intro qq5 qq9 2 qq7 11 rfl rfl)
                                                                              (Tropic.Op.subRow qq5 qq7 (Tropic.Step.zero qq5))
                                                                            have qq14 := Tropic.Lin.rzPlus _ _ _ qq11 _ (Tropic.Lin.rzNeg _ _ _ qq13)
                                                                            have qq15 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq5))
                                                                            have qq16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq8 _ qq14) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq12 qq15)
                                                                            have qq17 := @Iff.mp _ (Tropic.Good qq5 true true qq6) (@Tropic.Op.leSub qq5 _ qq3) h₂
                                                                            have qq18 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq5 qq9 1 qq6 11 rfl rfl) qq17
                                                                            let qq21 := Tropic.Step.two qq5
                                                                            have qq25 := Tropic.Lin.ofGood _ _ false qq7 false _ _ qq12 rfl
                                                                            have qq29 := Tropic.checked qq5 qq9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                              (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                                                              (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                                            have qq42 := fun (qq1 : ¬AlmostLE 2 (hnatCast p.g.J / hnatCast D.n) qq3) => have qq23 := (fun (qq22 : ¬Tropic.Cmp qq5 qq21 (Tropic.Step.one qq5) qq7) => qq1
                                                                              (@Iff.mpr _ _ (@Iff.refl _) qq22) :); have qq24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq5 qq21 _ _ (@Iff.mp _ _
                                                                              (@Iff.refl _) h)) :); have qq31 := (fun (qq20 : ¬Tropic.Cmp qq5 qq21 qq7 qq8) => have qq26 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                              (Tropic.spot_intro qq5 qq9 3 qq8 11 rfl rfl) qq20 :); have qq27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) qq25 (Tropic.Pack.spot
                                                                              (Nat.pow 11 3)) qq26 :); have qq28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq9 _ qq7 _ (Tropic.Lin.rzNeg _ _ _ qq13)) _ qq27 :);
                                                                              (Tropic.Lin.finish qq5 qq9 false qq7 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro qq5 qq9 2 qq7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) qq28 0 qq29 qq24 :) :); have qq34 := (fun
                                                                              (qq19 : ¬Tropic.Good qq5 false false (Tropic.Op.sub qq5 qq7 qq6)) => have qq32 := (Tropic.Op.maxComp qq5 qq6 (Tropic.Step.zero qq5) qq19 :);
                                                                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq31) qq24 qq32 :) :); have qq35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq34) :);
                                                                              have qq36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) qq18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                              (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq10 qq35) :); have qq40 := (fun (qq37 : Tropic.Good qq5 true true qq8) => have qq38 := (Tropic.Step.sign_zero _ qq8
                                                                              (Tropic.Op.maxY qq5 qq6 (Tropic.Step.zero qq5)) qq37 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq31) qq24 qq38 :) :);
                                                                              (Tropic.Lin.finish qq5 qq9 true qq8 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq36) 0 (@Tropic.checked qq5 qq9 _ 11 rfl rfl) qq40 :)
                                                                            exact Classical.byContradiction qq42))

open MeasureTheory


set_option maxHeartbeats 4000000 in
lemma opening {C : ℝ} {f : Fee D → ℝ}
    (hC : 1e30 * C ≤ u.L) (ho : Opening C D f) : p.bill f ≤ 1 := by
  have hC' : C ≤ u.L / 1e30 := by linarith
  rw [bill, div_le_one (by (set_option backward.isDefEq.respectTransparency false in
                            let qq2 := scale q
                            let qq3 := Real.log (Nat.cast (r u))
                            let qq4 := HeckeWeil.Money.NormLemma.qp 99 0 * qq3
                            let qq5 := HeckeWeil.Money.scale 1 qq4
                            let qq6 : ℝ := Nat.cast u.t
                            let qq7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq6
                            let qq8 := HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ qq6))
                            let qq9 := HeckeWeil.Money.scale (nat_lit 100) qq7 + qq8
                            let qq10 := HeckeWeil.Money.scale 0 qq3 + qq5 + qq9
                            let qq11 := HeckeWeil.Money.scale 100 qq3 + qq5
                            have qq12 := HeckeWeil.Money.payScale 1 100 qq10 (qq11 + qq9) qq3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                            let qq13 := HeckeWeil.Money.scale 0 qq3 + HeckeWeil.Money.scale 2 qq4
                            have qq14 := HeckeWeil.Money.payScale 1 1 qq10 (qq13 + qq9) qq4 (@HeckeWeil.Money.payLeft 1 _ _ qq9 qq4 (@HeckeWeil.Money.payRight 1 qq5 _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)))
                            have qq15 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 qq3)
                            have qq16 := HeckeWeil.Money.NormLemma.ticomm qq6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                            have qq17 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                            have qq18 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq16 qq17)
                            have qq19 := HeckeWeil.Money.payLeft _ _ _ qq8 _ (HeckeWeil.Money.payLeaf 0 100 qq7)
                            have qq20 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ qq6))
                            let qq21 := HeckeWeil.Money.scale 0 qq7
                            have qq22 := HeckeWeil.Money.payRight _ _ _ qq13 _ (HeckeWeil.Money.payRight _ _ _ qq21 _ qq20)
                            have qq23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq13 _ qq19) qq22 qq18
                            have qq24 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq12 qq14 qq15) qq23
                            have qq25 := HeckeWeil.Money.DB.rpPos _ qq6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                            have qq26 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq6)
                            have qq27 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq26
                            have qq28 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq27
                            have qq29 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq28
                            have qq30 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq29 (r_eq u))
                            have qq31 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq22 (@HeckeWeil.Money.payLeft 100 qq13 _ _ qq3 (@HeckeWeil.Money.payLeft 100 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 0 100 qq3)))
                              (HeckeWeil.Money.DB.logPosLe _ _ qq25 qq30)
                            let qq33 := qq4 ^ 3
                            have qq37 := fun (qq32 : qq33 ≤ 0) => have qq36 := (fun (qq34 : 0 < qq4) => have qq35 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq4 1) qq34 :); (HeckeWeil.Money.absurdLt _ _ qq35 qq32 :) :);
                              (HeckeWeil.Money.refuteLt _ _ qq36 :)
                            have qq43 := fun (qq38 : qq33 * qq2 ≤ 0) (qq39 : 0 < qq2) => have qq42 := (fun (qq40 : 0 < qq33) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq40 qq39) qq38 :);
                              (HeckeWeil.Money.refuteLt _ _ qq42 :)
                            have qq44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                            have qq45 := HeckeWeil.Money.NormLemma.ticomm qq3 (HeckeWeil.Money.NormLemma.qp 99 0)
                            have qq46 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq44 qq45) (HeckeWeil.Money.NormLemma.qp_nat 2)
                            have qq47 := HeckeWeil.Money.NormLemma.tr _ _ _ qq46 (HeckeWeil.Money.NormLemma.rpnat qq4 2)
                            have qq48 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) qq47
                            have qq49 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq48
                            have qq50 := HeckeWeil.Money.NormLemma.tr _ _ _ qq49 (HeckeWeil.Money.NormLemma.ticomm qq2 qq33)
                            have qq51 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq50
                            have qq54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq3) _ (HeckeWeil.Money.payLeaf 1 1 qq4)
                            let qq55 := qq21 + qq8
                            let qq56 := qq11 + qq55
                            have qq66 := fun (qq58 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq59 : HeckeWeil.Money.scale 10000 (Real.log
                              (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                              (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq58 :);
                              have qq62 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                              (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq59 :); have qq65 := (fun (qq60 : Real.log
                              (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq63 := (HeckeWeil.Money.stepTL _ _ _ qq62 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                              (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq60) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq61 qq63) :) :); (HeckeWeil.Money.refuteLe _ _ qq65 :)
                            have qq67 := HeckeWeil.Money.protectCut _ qq66 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                            have qq68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                            have qq69 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                              (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                              (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                            have qq70 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq69
                            have qq71 := HeckeWeil.Money.NormLemma.tr _ _ _ qq70 (@HeckeWeil.Money.NormLemma.ti1' _)
                            have qq72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq71
                            have qq73 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq72) (HeckeWeil.Money.NormLemma.rr qq6)
                            have qq74 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ qq73 (t_big u))
                            have qq75 := HeckeWeil.Money.payLt 99 qq56 qq56 (qq11 + qq9) 0 qq7 (HeckeWeil.Money.payZero 100 qq56) (HeckeWeil.Money.payRight _ _ _ qq11 _ qq19) (HeckeWeil.Money.DB.mulPP _ _ qq67 qq74)
                            have qq78 := fun (qq1 : ¬0 < qq2 * L u ^ 3) => have qq52 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq51 qq1) :); have qq53 := (HeckeWeil.Money.protectCut _ qq43 qq52 (scale_pos q) :);
                              have qq57 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq55 _ qq54) (HeckeWeil.Money.payZero 1 qq56) (HeckeWeil.Money.protectCut _ qq37 qq53) :);
                              have qq76 := (HeckeWeil.Money.stepLT _ _ _ qq31 (HeckeWeil.Money.stepLT _ _ _ qq57 qq75) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq24 qq76) :)
                            exact Classical.byContradiction qq78))]
  have ht : p.ticket f ≤ ∫ _ : ℝ in band, C * sts ((p.g.J : ℝˢ) / D.n) := by
    refine setIntegral_mono_on (p.integrable _) (integrable_const _) measurableSet_Ioc ?_
    exact fun _ hx ↦ ho.ramp _ _ _ (p.eligible hx.1)
  rw [setIntegral_const, smul_eq_mul] at ht
  have hv : volume.real band = 6*C0 := by rw [Real.volume_real_Ioc]; norm_num [C0]
  rw [hv] at ht
  refine le_trans (add_le_add (ho.ordinary (core_actSlot q)) ht) ?_
  rw [actSlot_t]
  refine le_trans (b := u.L/1e30 * scale q +
    6*C0 * ((u.L/1e30) * (2 * (scale q * u.L ^ 2)))) ?_ ?_
  · rcases p.ratio_bounds with ⟨h₁, h₂⟩
    gcongr <;> (first
                | (set_option backward.isDefEq.respectTransparency false in
                   have qq3 := fun (qq1 : ¬0 ≤ scale q) => have qq2 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.refuteLe _ _ qq1) :); (HeckeWeil.Money.badPair _ _ (scale_pos q) qq2 :)
                   exact Classical.byContradiction qq3)
                | (set_option backward.isDefEq.respectTransparency false in
                   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   have qq4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                   have qq5 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                   have qq6 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                   have qq7 := HeckeWeil.Money.NormLemma.tr _ _ _ qq4 (HeckeWeil.Money.NormLemma.tr _ _ _ qq5 qq6)
                   have qq8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq7
                   have qq9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq8
                   have qq10 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                   have qq11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq9 qq10)
                   have qq12 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 5) qq11
                   have qq13 := HeckeWeil.Money.NormLemma.qp_mul 5 0 99999999999999999999 0 599999999999999999999 0 rfl
                   have qq14 := HeckeWeil.Money.Translate.r_le _ (6 * C0) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ qq12 qq13)
                   have qq16 := HeckeWeil.Money.NormLemma.qp_pos 599999999999999999999 0
                   have qq18 := fun (qq1 : ¬0 ≤ 6 * C0) => have qq15 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq14 qq1) :); (HeckeWeil.Money.badPair _ _ qq15 (HeckeWeil.Money.relax _ _ qq16) :)
                   exact Classical.byContradiction qq18)
                | (set_option backward.isDefEq.respectTransparency false in
                   let qq2 := Real.log (Nat.cast (r u))
                   let qq3 := HeckeWeil.Money.scale 0 qq2
                   let qq4 := HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999 * qq2
                   let qq5 := HeckeWeil.Money.scale 10000000000000000000000000000 qq4
                   let qq6 := qq5 + HeckeWeil.Money.scale 1 (Real.log 1)
                   let qq7 := HeckeWeil.Money.scale 20000000000000000000000000000 qq4
                   let qq8 := qq7 + HeckeWeil.Money.scale 1 (Real.log 1)
                   let qq9 := qq3 + qq8
                   have qq10 := HeckeWeil.Money.payScale 1 10000000000000000000000000000 (qq3 + qq6) qq9 qq4 (@HeckeWeil.Money.payRight 10000000000000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeft 10000000000000000000000000000 _ _ _ _
                     (@HeckeWeil.Money.payLeaf 10000000000000000000000000000 10000000000000000000000000000 _)))
                   have qq11 := HeckeWeil.Money.DB.mulScale 0 9999999999999999999999999999 qq2
                   have qq12 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 1 _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _))) qq10 (HeckeWeil.Money.flipEq _ _ qq11)
                   have qq13 := HeckeWeil.Money.payRight _ _ _ qq7 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                   let qq14 := qq7 + HeckeWeil.Money.scale 2 (Real.log 1)
                   have qq15 := HeckeWeil.Money.payRight 1 qq8 qq14 qq3 (Real.log 1) qq13
                   have qq16 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 qq9) qq15 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                   have qq17 := HeckeWeil.Money.Translate.rdiv (L u) (OfScientific.ofScientific 1 false 30)
                   have qq18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                   have qq19 := HeckeWeil.Money.NormLemma.ticomm qq2 (HeckeWeil.Money.NormLemma.qp 99 0)
                   have qq20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   have qq21 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 29)
                   have qq22 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 29
                   have qq23 := HeckeWeil.Money.NormLemma.qp_pow 9 0 30 999999999999999999999999999999 0 rfl
                   have qq24 := HeckeWeil.Money.NormLemma.tr _ _ _ qq21 (HeckeWeil.Money.NormLemma.tr _ _ _ qq22 qq23)
                   have qq25 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 30) qq24
                   have qq26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq25
                   have qq27 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)
                   have qq28 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 30) (HeckeWeil.Money.NormLemma.tr _ _ _ qq26 qq27)
                   have qq29 := HeckeWeil.Money.NormLemma.qp_inv 999999999999999999999999999999 0
                   have qq30 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq28) qq29
                   have qq31 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq18 qq19) qq30
                   have qq32 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) qq2 (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999)
                   have qq33 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq2 _)) (@HeckeWeil.Money.NormLemma.tr _ _ qq4
                     (@HeckeWeil.Money.NormLemma.tiass' _ _ qq2) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq2 qq2 (@HeckeWeil.Money.NormLemma.qp_mul 99 0 0 999999999999999999999999999999 0 9999999999999999999999999999 rfl)
                     (HeckeWeil.Money.NormLemma.rr qq2)))
                   have qq34 := HeckeWeil.Money.NormLemma.tr _ _ _ qq31 (HeckeWeil.Money.NormLemma.tr _ _ _ qq32 qq33)
                   have qq35 := HeckeWeil.Money.NormLemma.tr _ (qq2 * 100 * (OfScientific.ofScientific 1 false 30)⁻¹) _ qq17 qq34
                   have qq36 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq35
                   have qq38 := HeckeWeil.Money.payLeaf 10000000000000000000000000000 10000000000000000000000000000 qq4
                   have qq39 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ qq38
                   let qq40 := qq5 + HeckeWeil.Money.scale 2 (Real.log 1)
                   have qq41 := HeckeWeil.Money.payRight 10000000000000000000000000000 qq40 qq14 qq3 qq4 qq39
                   have qq42 := HeckeWeil.Money.payZero 10000000000000000000000000000 (qq3 + qq40)
                   have qq43 := HeckeWeil.Money.payRight _ _ _ qq5 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                   have qq44 := HeckeWeil.Money.payRight 1 qq6 qq40 qq3 (Real.log 1) qq43
                   have qq45 := HeckeWeil.Money.payLeft _ _ _ qq6 _ (HeckeWeil.Money.payLeaf 0 1 qq2)
                   have qq46 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u)))
                   have qq52 := fun (qq47 : qq2 < 0) (qq48 : @LE.le ℝ _ 0 (Nat.cast (r u))) => have qq51 := (fun (qq49 : @LE.le ℝ _ (Nat.cast (r u)) 0) => have qq50 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.logZero _ qq48 qq49) :);
                     (HeckeWeil.Money.badPair _ _ qq47 qq50 :) :); (HeckeWeil.Money.refuteLe _ _ qq51 :)
                   have qq55 := HeckeWeil.Money.DB.scaleSame 0 9999999999999999999999999999 qq2
                   have qq58 := fun (qq53 : qq4 < 0) => have qq57 := (fun (qq54 : 0 ≤ qq2) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.nn qq55 qq54) qq53 :); (HeckeWeil.Money.refuteLe _ _ qq57 :)
                   have qq59 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u)))
                   have qq65 := fun (qq1 : ¬0 ≤ L u / OfScientific.ofScientific 1 false 30) => have qq37 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq36 qq1) :); have qq60 := (HeckeWeil.Money.protectCut _ qq52
                     (HeckeWeil.Money.protectCut _ qq58 qq37) qq59 :); have qq61 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast (r u))) HeckeWeil.Money.DB.onePos
                     (HeckeWeil.Money.Translate.unitP _ qq46 qq60) :); have qq62 := (HeckeWeil.Money.payLe 1 (qq3 + qq40) (qq3 + qq6) (HeckeWeil.Money.scale 1 qq2 + qq6) (Real.log 1) qq2 qq44 qq45 qq61 :);
                     have qq63 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ qq41 qq42 qq37) qq62 :); have qq64 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq12 qq16) qq63 :);
                     (HeckeWeil.Money.crash _ qq64 :)
                   exact Classical.byContradiction qq65))
  · (set_option backward.isDefEq.respectTransparency false in
     let qq2 := scale q
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq5 := L u / OfScientific.ofScientific 1 false 30 * qq2 + 6 * C0 * (L u / OfScientific.ofScientific 1 false 30 * (2 * (qq2 * L u ^ 2)))
     let qq7 : ℝ := Nat.cast u.t
     let qq8 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq7
     let qq9 := Real.log (Nat.cast (r u))
     let qq10 := qq2 * qq9
     let qq11 := HeckeWeil.Money.NormLemma.qp 99 0 * qq9
     let qq12 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7)
     let qq13 := Real.log qq7
     let qq14 := qq11 ^ 3
     let qq15 := qq14 * qq2
     let qq16 := HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999 * qq10
     let qq17 := qq11 ^ 2
     let qq18 := qq17 * qq10
     let qq19 := HeckeWeil.Money.NormLemma.qp 2 24999999 * qq18
     let qq20 := qq16 + qq19
     let qq21 := Real.log qq17
     let qq22 := Real.log qq11
     let qq23 := HeckeWeil.Money.scale 2 qq22
     let qq24 := Real.log qq14
     let qq25 := HeckeWeil.Money.scale 3 qq22
     have qq62 := fun (qq57 : qq18 ≤ 0) (qq58 : 0 < qq10) => have qq61 := (fun (qq59 : 0 < qq17) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq59 qq58) qq57 :); (HeckeWeil.Money.refuteLt _ _ qq61 :)
     have qq67 := fun (qq63 : 0 ≤ qq11) => have qq66 := (fun (qq64 : qq9 < 0) => have qq65 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 99 0 qq9) qq64 :); (HeckeWeil.Money.absurdLt _ _ qq65 qq63 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq66 :)
     have qq72 := fun (qq6 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → qq8 ≤ qq9 → 0 ≤ qq10 → 0 ≤ qq11 → qq9 ≤ qq12 → qq12 = qq8 → 0 ≤ qq2 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq13 → HeckeWeil.Money.scale 19021 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0) = HeckeWeil.Money.scale 28 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0) = HeckeWeil.Money.scale 14
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0) → Real.log (HeckeWeil.Money.NormLemma.qp 390624 0) = HeckeWeil.Money.scale 4 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 24999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0) → Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999) = Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0) + -Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999) = Real.log 1 + -Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → 0 < qq2 → qq15 < qq20 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → qq20 = qq20 → qq21 = qq23 → 0 ≤ qq17 → qq24 = qq25 → qq18 ≤ 0)
       (qq26 : 0 < qq17) (qq27 : 0 < qq10) (qq28 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq29 : qq8 ≤ qq9) (qq30 : qq9 ≤ qq12)
       (qq31 : qq12 = qq8) (qq32 : 0 ≤ qq2) (qq33 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq13)
       (qq34 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq35 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq36 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq37 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq38 : Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0) = HeckeWeil.Money.scale 28 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq39 : Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0) = HeckeWeil.Money.scale 14 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) (qq40 : Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq41 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq42 : Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
       (qq43 : Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999) = Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + -Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) (qq44 : Real.log
       (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0)) (qq45 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq46 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq47 : Real.log 1 = 0) (qq48 : 0 < qq2)
       (qq49 : qq15 < qq20) (qq50 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq51 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq52 : qq20 = qq20) (qq53 : qq21 = qq23) (qq54 : 0 ≤ qq17) (qq55 : qq24 = qq25) => have qq71 := (fun (qq56 : 0 ≤ qq11) => have qq68 := (HeckeWeil.Money.DB.mulNN _ _ qq32 (HeckeWeil.Money.protectCut _ qq67 qq56) :);
       have qq69 := (qq6 qq28 qq29 qq68 qq56 qq30 qq31 qq32 qq33 qq34 qq35 qq36 qq37 qq38 qq39 qq40 qq41 qq42 qq43 qq44 qq45 qq46 qq47 qq48 qq49 qq50 qq51 qq52 qq53 qq54 qq55 :); (HeckeWeil.Money.badPair _ _ qq26
       (HeckeWeil.Money.protectCut _ qq62 qq69 qq27) :) :); (HeckeWeil.Money.refuteLe _ _ qq71 :)
     let qq75 := Real.log qq15
     let qq76 := Real.log qq2
     let qq77 := Real.log qq9
     let qq78 := Real.log qq19
     let qq79 := Real.log qq18
     let qq80 := Real.log qq10
     let qq81 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq78
     let qq83 := HeckeWeil.Money.scale 2 qq19
     let qq84 := HeckeWeil.Money.scale 2 qq16
     have qq116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 122880000 qq22)
     let qq117 := HeckeWeil.Money.scale 40960000 qq24
     let qq118 := HeckeWeil.Money.scale 40960000 qq75
     let qq119 := qq118 + HeckeWeil.Money.scale 40960000 qq76
     let qq120 := qq117 + qq119
     let qq121 := HeckeWeil.Money.scale 122880000 qq77
     let qq122 := HeckeWeil.Money.scale 245760000 (Real.log 1) + qq121
     let qq123 := HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649418920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq122
     let qq124 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq123
     have qq125 := HeckeWeil.Money.payRight _ _ _ qq124 _ (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq116)
     let qq126 := HeckeWeil.Money.scale 40960000 qq80
     let qq127 := Real.log qq16
     let qq128 := HeckeWeil.Money.scale 40960000 qq127
     let qq129 := qq126 + qq128
     let qq130 := Real.log qq8
     let qq131 := HeckeWeil.Money.scale 81920000 qq130
     let qq132 := HeckeWeil.Money.scale 81920000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq131
     let qq133 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999)) + qq132
     let qq134 := qq129 + qq133
     let qq135 := HeckeWeil.Money.scale 81920000 qq13
     let qq136 := qq135 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0))) + (HeckeWeil.Money.scale 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq137 := qq134 + qq136
     let qq138 := HeckeWeil.Money.scale 0 qq22
     let qq139 := qq138 + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq140 := HeckeWeil.Money.scale 122880000 qq22 + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq141 := qq140 + qq120
     let qq142 := qq124 + qq141
     have qq143 := HeckeWeil.Money.payScale 40960000 3 (qq124 + (qq139 + qq120) + qq137) (qq142 + qq137) qq22 (HeckeWeil.Money.payLeft _ _ _ qq137 _ qq125)
     have qq144 := HeckeWeil.Money.payRight _ _ _ qq124 _ (@HeckeWeil.Money.payRight 40960000 qq120 _ qq139 qq24 (@HeckeWeil.Money.payLeft 40960000 qq117 _ qq119 qq24 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq24)))
     have qq146 := HeckeWeil.Money.payLeaf 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq147 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq146
     let qq148 := HeckeWeil.Money.scale 81920000 qq24
     let qq149 := qq148 + qq119
     let qq150 := qq139 + qq149
     have qq151 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (HeckeWeil.Money.payLeft _ _ _ qq123 _ qq147)
     let qq152 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq123 + qq150
     let qq153 := qq152 + qq137
     have qq154 := HeckeWeil.Money.payScale 81920000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq153 (qq124 + qq150 + qq137) 1 (HeckeWeil.Money.payLeft _ _ _ qq137 _ qq151)
     have qq155 := HeckeWeil.Money.payLeaf 81920000 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1) _ qq155
     have qq157 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (HeckeWeil.Money.payLeft _ _ _ qq123 _ qq156)
     have qq158 := HeckeWeil.Money.payScale 81920000 1 qq153 (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 163840000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq123 + qq150 + qq137)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq137 _ qq157)
     have qq160 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0))) _ qq160
     have qq162 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq135 _ qq161)
     have qq163 := HeckeWeil.Money.payRight _ _ _ qq152 _ (HeckeWeil.Money.payRight _ _ _ qq134 _ qq162)
     have qq165 := HeckeWeil.Money.payLeaf 245760000 204800000 (Real.log 1)
     have qq166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649418920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq165)
     have qq167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq166
     let qq168 := qq135 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0)))
     let qq169 := qq168 + (HeckeWeil.Money.scale 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq170 := HeckeWeil.Money.payLeft _ _ _ (qq134 + qq169) _ (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq167)
     have qq172 := HeckeWeil.Money.payLeft _ _ _ qq169 _ (@HeckeWeil.Money.payRight 40960000 _ qq133 qq129 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq132 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
     let qq173 := HeckeWeil.Money.scale 450560000 (Real.log 1) + qq121
     let qq174 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649418920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq173) + qq150
     have qq175 := HeckeWeil.Money.payLeaf 450560000 40960000 (Real.log 1)
     have qq176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649418920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq175)
     have qq177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq176
     let qq178 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999)) + qq132
     let qq179 := qq129 + qq178
     have qq180 := HeckeWeil.Money.payLeft _ _ _ (qq179 + qq169) _ (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq177)
     have qq181 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0))
     have qq182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq181
     have qq183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq135 _ qq182)
     let qq184 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649418920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 491520000 (Real.log 1) + qq121)) + qq150
     have qq185 := HeckeWeil.Money.payRight _ _ _ qq184 _ (HeckeWeil.Money.payRight _ _ _ qq179 _ qq183)
     have qq186 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq180 (HeckeWeil.Money.payNeg _ _ _ _ qq185)
     have qq190 := HeckeWeil.Money.payLeaf 122880000 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq191 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq190
     let qq192 := qq135 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0)))
     have qq193 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq192 _ qq191)
     have qq194 := HeckeWeil.Money.payScale 40960000 14 (qq184 + (qq179 + (qq192 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq184 + (qq179 + (qq192 + (HeckeWeil.Money.scale 696320000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq184 _ qq193)
     have qq195 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))
     have qq196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq195
     have qq197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq196
     have qq198 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq192 _ qq197)
     have qq199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq194 (HeckeWeil.Money.payRight _ _ _ qq184 _ qq198)
     have qq201 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648272040000 1146880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq201)
     let qq203 := qq179 + (qq168 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq204 := HeckeWeil.Money.payLeft _ _ _ qq203 _ (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq202)
     let qq205 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648272040000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq173)
     let qq206 := qq205 + qq150
     have qq207 := HeckeWeil.Money.payScale 40960000 28 (qq206 + qq203) (qq174 + qq203) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq204
     have qq208 := HeckeWeil.Money.payLeft _ _ _ qq203 _ (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq177)
     have qq209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq196
     have qq210 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq168 _ qq209)
     have qq212 := HeckeWeil.Money.payLeaf 0 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq212
     have qq214 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq168 _ qq213)
     let qq215 := qq179 + (qq168 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq216 := HeckeWeil.Money.payScale 122880000 1 (qq206 + qq215) (qq206 + (qq179 + (qq168 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq206 _ qq214)
     have qq217 := HeckeWeil.Money.payLeaf 0 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ qq217
     have qq219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq218
     have qq220 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq168 _ qq219)
     have qq221 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq216 (HeckeWeil.Money.payRight _ _ _ qq206 _ qq220)
     have qq222 := HeckeWeil.Money.payRight _ _ _ qq205 _ (@HeckeWeil.Money.payLeft 122880000 qq139 _ qq149 _ (@HeckeWeil.Money.payRight 122880000 _ _ qq138 _ (@HeckeWeil.Money.payLeaf 122880000 122880000 _)))
     have qq224 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648026280000 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq225 := HeckeWeil.Money.scale 327680000 (Real.log 1) + qq121
     have qq226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq225 _ qq224)
     let qq227 := qq138 + HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq228 := qq227 + qq149
     have qq229 := HeckeWeil.Money.payLeft _ _ _ qq215 _ (HeckeWeil.Money.payLeft _ _ _ qq228 _ qq226)
     let qq230 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648026280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq225)
     let qq231 := qq230 + qq228
     have qq232 := HeckeWeil.Money.payScale 122880000 2 (qq231 + qq215)
       (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648272040000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq225) + qq228 + qq215) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq229
     have qq233 := HeckeWeil.Money.payLeaf 327680000 122880000 (Real.log 1)
     have qq234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648272040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq233)
     have qq235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq234
     have qq236 := HeckeWeil.Money.payLeft _ _ _ qq215 _ (HeckeWeil.Money.payLeft _ _ _ qq228 _ qq235)
     have qq237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq218
     have qq238 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq168 _ qq237)
     let qq240 := qq168 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq241 := HeckeWeil.Money.payLeft _ _ _ qq240 _ (@HeckeWeil.Money.payLeft 40960000 _ qq129 qq178 qq80 (@HeckeWeil.Money.payLeft 40960000 _ qq126 qq128 qq80 (@HeckeWeil.Money.payLeaf 0 40960000 qq80)))
     have qq242 := HeckeWeil.Money.payRight _ _ _ qq227 _ (@HeckeWeil.Money.payRight 40960000 qq119 _ qq148 qq76 (@HeckeWeil.Money.payRight 40960000 _ _ qq118 qq76 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq76)))
     let qq243 := HeckeWeil.Money.scale 0 qq80
     let qq244 := qq243 + qq128 + qq178 + qq240
     have qq245 := HeckeWeil.Money.payLeft _ _ _ qq244 _ (HeckeWeil.Money.payRight _ _ _ qq230 _ qq242)
     have qq246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 327680000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 122880000 40960000 qq77)
     have qq247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648026280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq246
     have qq248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq247
     let qq249 := qq148 + (qq118 + HeckeWeil.Money.scale 81920000 qq76)
     let qq250 := qq227 + qq249
     have qq251 := HeckeWeil.Money.payLeft _ _ _ qq244 _ (HeckeWeil.Money.payLeft _ _ _ qq250 _ qq248)
     have qq257 := fun (qq252 : 0 < qq18) (qq253 : 0 ≤ qq17) => have qq256 := (fun (qq254 : qq10 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq253 qq254) qq252 :); (HeckeWeil.Money.refuteLe _ _ qq256 :)
     have qq262 := HeckeWeil.Money.payRight _ _ _ qq243 _ (HeckeWeil.Money.payLeaf 0 40960000 qq127)
     have qq263 := HeckeWeil.Money.payLeft _ _ _ qq240 _ (HeckeWeil.Money.payLeft _ _ _ qq178 _ qq262)
     let qq264 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648026280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 327680000 (Real.log 1) + HeckeWeil.Money.scale 163840000 qq77)) + qq250
     have qq265 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999))
     let qq266 := HeckeWeil.Money.scale 0 qq127
     have qq267 := HeckeWeil.Money.payRight _ _ _ (qq243 + qq266) _ (HeckeWeil.Money.payLeft _ _ _ qq132 _ qq265)
     have qq268 := HeckeWeil.Money.payRight _ _ _ qq264 _ (HeckeWeil.Money.payLeft _ _ _ qq240 _ qq267)
     have qq269 := HeckeWeil.Money.payLeft _ _ _ qq266 _ (HeckeWeil.Money.payLeaf 0 40960000 qq80)
     let qq270 := qq126 + qq266
     have qq271 := HeckeWeil.Money.payLeft 40960000 (qq243 + qq266) qq270 qq133 qq80 qq269
     have qq272 := HeckeWeil.Money.payRight _ _ _ qq264 _ (HeckeWeil.Money.payLeft _ _ _ qq240 _ qq271)
     have qq273 := HeckeWeil.Money.DB.scaleSame 0 9999999999999999999999999999 qq10
     have qq277 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq278 := HeckeWeil.Money.payLeft _ _ _ qq249 _ (HeckeWeil.Money.payRight _ _ _ qq138 _ qq277)
     let qq279 := HeckeWeil.Money.scale 327680000 (Real.log 1) + HeckeWeil.Money.scale 40960000 qq77
     let qq280 := HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648026280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq279
     let qq281 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq280
     have qq282 := HeckeWeil.Money.payRight 122880000 (qq139 + qq249) qq250 qq281 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) qq278
     let qq283 := qq270 + qq133
     let qq284 := qq283 + qq240
     have qq285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 327680000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000 122880000 qq77)
     have qq286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648026280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq285
     have qq287 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq286
     have qq288 := HeckeWeil.Money.payLeft _ _ _ qq284 _ (HeckeWeil.Money.payLeft _ _ _ qq250 _ qq287)
     have qq289 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq284 _ qq282) qq288
     have qq295 := fun (qq290 : 0 < qq17) (qq291 : 0 ≤ qq11) => have qq294 := (fun (qq292 : qq11 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 qq291 qq292) qq290 :); (HeckeWeil.Money.refuteLe _ _ qq294 :)
     have qq301 := fun (qq296 : 0 < qq18) (qq297 : 0 ≤ qq10) => have qq300 := (fun (qq298 : qq17 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq298 qq297) qq296 :); (HeckeWeil.Money.refuteLe _ _ qq300 :)
     have qq305 := HeckeWeil.Money.payLeft _ _ _ qq119 _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq24)
     have qq306 := HeckeWeil.Money.payRight _ _ _ qq281 _ (HeckeWeil.Money.payRight _ _ _ qq140 _ qq305)
     have qq307 := HeckeWeil.Money.payRight _ _ _ qq140 _ (@HeckeWeil.Money.payRight 40960000 qq119 _ qq148 qq76 (@HeckeWeil.Money.payRight 40960000 _ _ qq118 qq76 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq76)))
     have qq308 := HeckeWeil.Money.payLeft _ _ _ qq284 _ (HeckeWeil.Money.payRight _ _ _ qq281 _ qq307)
     have qq309 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq284 _ qq306) qq308
     have qq310 := HeckeWeil.Money.payRight _ _ _ qq140 _ (@HeckeWeil.Money.payRight 40960000 qq119 _ qq117 qq75 (@HeckeWeil.Money.payLeft 40960000 qq118 _ _ qq75 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq75)))
     have qq311 := HeckeWeil.Money.payLeft _ _ _ qq284 _ (HeckeWeil.Money.payRight _ _ _ qq281 _ qq310)
     have qq315 := HeckeWeil.Money.payLeaf 0 81920000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999))) _ (HeckeWeil.Money.payLeft _ _ _ qq131 _ qq315)
     let qq317 := HeckeWeil.Money.scale 0 qq13 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0)))
     let qq318 := qq317 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq319 := HeckeWeil.Money.payLeft _ _ _ qq318 _ (HeckeWeil.Money.payRight _ _ _ qq270 _ qq316)
     let qq320 := qq140 + (qq117 + (HeckeWeil.Money.scale 81920000 qq75 + HeckeWeil.Money.scale 40960000 qq76))
     let qq321 := qq281 + qq320
     have qq322 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 81920000 qq13)
     have qq323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq322
     have qq324 := HeckeWeil.Money.payRight _ _ _ qq321 _ (HeckeWeil.Money.payRight _ _ _ qq283 _ qq323)
     have qq325 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq321 _ qq319) qq324
     have qq326 := HeckeWeil.Money.payRight 81920000 qq131 (HeckeWeil.Money.scale 163840000 qq130) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq130 (HeckeWeil.Money.payLeaf 81920000 81920000 qq130)
     have qq327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999))) _ qq326
     have qq328 := HeckeWeil.Money.payLeft _ _ _ qq318 _ (HeckeWeil.Money.payRight _ _ _ qq270 _ qq327)
     have qq334 := fun (qq329 : 0 < qq10) (qq330 : 0 ≤ qq2) => have qq333 := (fun (qq331 : qq9 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq330 qq331) qq329 :); (HeckeWeil.Money.refuteLe _ _ qq333 :)
     have qq338 := HeckeWeil.Money.payLeaf 0 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1
     have qq339 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq338
     have qq340 := HeckeWeil.Money.payLeft _ _ _ qq320 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq339)
     let qq341 := qq270 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 163840000 qq130))
     let qq342 := qq341 + qq318
     let qq343 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq280 + qq320 + qq342
     have qq344 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003064921412 6931 qq343 (qq321 + qq342) 1 (HeckeWeil.Money.payLeft _ _ _ qq342 _ qq340)
     have qq345 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030648026280000 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649214120000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq279 _ qq345)
     have qq347 := HeckeWeil.Money.payLeft _ _ _ qq342 _ (HeckeWeil.Money.payLeft _ _ _ qq320 _ qq346)
     let qq348 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061297240400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq279) + qq320 + qq342
     have qq349 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003064921412 10000 qq343 qq348 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq347
     have qq353 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030652447690000 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030644792710000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq279 _ qq353)
     have qq355 := HeckeWeil.Money.payLeft _ _ _ qq342 _ (HeckeWeil.Money.payLeft _ _ _ qq320 _ qq354)
     let qq356 := HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030652447690000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq279
     let qq357 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq356 + qq320 + qq342
     have qq358 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003064479271 10000 qq357 qq348 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq355
     have qq359 := HeckeWeil.Money.payLeaf 0 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1
     have qq360 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq359
     have qq361 := HeckeWeil.Money.payLeft _ _ _ qq320 _ (HeckeWeil.Money.payLeft _ _ _ qq356 _ qq360)
     let qq362 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq356 + qq320 + qq342
     have qq363 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003064479271 6932 qq357 qq362 1 (HeckeWeil.Money.payLeft _ _ _ qq342 _ qq361)
     have qq365 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649214120000 3233570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq279 _ qq365)
     have qq367 := HeckeWeil.Money.payLeft _ _ _ qq342 _ (HeckeWeil.Money.payLeft _ _ _ qq320 _ qq366)
     let qq368 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649214120000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq279)
     let qq369 := qq368 + qq320
     let qq370 := qq369 + qq342
     have qq371 := HeckeWeil.Money.payScale 170000 19021 qq370 qq362 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq367
     have qq372 := HeckeWeil.Money.payLeaf 0 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq372
     have qq374 := HeckeWeil.Money.payRight _ _ _ qq341 _ (HeckeWeil.Money.payRight _ _ _ qq317 _ qq373)
     have qq375 := HeckeWeil.Money.payScale 170000 4096 qq370 (qq369 + (qq341 + (qq317 + (HeckeWeil.Money.scale 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq369 _ qq374)
     have qq377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq13) _ qq161
     have qq378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq377
     have qq379 := HeckeWeil.Money.payRight _ _ _ qq369 _ (HeckeWeil.Money.payRight _ _ _ qq341 _ qq378)
     have qq380 := HeckeWeil.Money.payRight _ _ _ qq369 _ (@HeckeWeil.Money.payRight 81920000 _ qq136 qq341 qq13 (@HeckeWeil.Money.payLeft 81920000 _ _ _ qq13 (@HeckeWeil.Money.payLeft 81920000 _ qq135 _ qq13
       (HeckeWeil.Money.payLeaf 0 81920000 qq13))))
     have qq383 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649214120000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq384 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq279 _ qq383)
     let qq385 := qq341 + qq136
     have qq386 := HeckeWeil.Money.payLeft _ _ _ qq385 _ (HeckeWeil.Money.payLeft _ _ _ qq141 _ qq384)
     let qq387 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649255080000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq279) + qq141
     have qq388 := HeckeWeil.Money.payScale 40960000 1 (qq368 + qq141 + qq385) (qq387 + qq385) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq386
     have qq389 := HeckeWeil.Money.payRight _ _ _ qq387 _ (@HeckeWeil.Money.payLeft 40960000 qq341 _ qq136 qq127 (@HeckeWeil.Money.payLeft 40960000 qq270 qq129 _ qq127 (@HeckeWeil.Money.payRight 40960000 qq266 qq128 qq126 qq127
       (HeckeWeil.Money.payLeaf 0 40960000 qq127))))
     have qq395 := fun (qq390 : qq81 < qq75) (qq391 : 0 < qq15) => have qq394 := (fun (qq392 : qq15 ≤ qq83) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq15 qq75 (HeckeWeil.Money.Bridge.right qq15) _ qq83 qq81
       (@HeckeWeil.Money.Bridge.dyadic _ qq19 qq78 (@HeckeWeil.Money.Bridge.right qq19) 1) qq391 qq392) qq390 :); (HeckeWeil.Money.refuteLe _ _ qq394 :)
     have qq401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 327680000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000 81920000 qq77)
     have qq402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649255080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq401
     have qq403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq402
     let qq404 := qq129 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq131)) + qq136
     have qq405 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payLeft _ _ _ qq141 _ qq403)
     have qq407 := HeckeWeil.Money.payLeaf 245760000 81920000 (Real.log 1)
     have qq408 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649255080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq407)
     have qq409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq408
     have qq410 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payLeft _ _ _ qq141 _ qq409)
     have qq411 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649255080000 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq412 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq122 _ qq411)
     have qq413 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payLeft _ _ _ qq141 _ qq412)
     have qq414 := HeckeWeil.Money.payScale 81920000 2 (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021242970306572 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030649255080000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq122) + qq141 + qq404) (qq142 + qq404) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq413
     have qq415 := HeckeWeil.Money.payRight _ _ _ qq142 _ (@HeckeWeil.Money.payLeft 81920000 _ qq134 qq136 _ (@HeckeWeil.Money.payRight 81920000 _ qq133 qq129 _ qq316))
     have qq421 := fun (qq73 : qq12 = qq8 → 0 < qq9 → qq9 ≤ qq12 → 0 < qq8) (qq74 : qq75 = qq24 + qq76 → qq22 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq77 → qq78 = Real.log
       (HeckeWeil.Money.NormLemma.qp 2 24999999) + qq79 → qq80 = qq76 + qq77 → qq79 = qq21 + qq80 → HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 390624 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0) → Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999) = Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + -Real.log
       (HeckeWeil.Money.NormLemma.qp 24999999 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → qq21 = qq23 → qq24 = qq25 → qq81 < qq75) (qq82 : qq20 = qq20 → qq15 < qq20 → qq83 < qq15 → qq15 < qq84) (qq85 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq86 : qq8 ≤ qq9) (qq87 : 0 ≤ qq10) (qq88 : 0 ≤ qq11) (qq89 : qq9 ≤ qq12) (qq90 : qq12 = qq8) (qq91 : 0 ≤ qq2) (qq92 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq13) (qq93 : HeckeWeil.Money.scale 19021 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq94 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq95 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq96 : Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq97 : Real.log
       (HeckeWeil.Money.NormLemma.qp 268435455 0) = HeckeWeil.Money.scale 28 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq98 : Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0) = HeckeWeil.Money.scale 14 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0)) (qq99 : Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq100 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq101 : Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) (qq102 : Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999) = Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + -Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) (qq103 : Real.log
       (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999 0)) (qq104 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq105 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq106 : Real.log 1 = 0) (qq107 : 0 < qq2)
       (qq108 : qq15 < qq20) (qq109 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq110 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq111 : qq20 = qq20) (qq112 : qq21 = qq23) (qq113 : 0 ≤ qq17) (qq114 : qq24 = qq25) => have qq145 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq143 (HeckeWeil.Money.payLeft _ _ _ qq137 _ qq144) (HeckeWeil.Money.flipEq _ _ qq114) :);
       have qq159 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq154 qq158 (@HeckeWeil.Money.flipEq _ _ qq110) :); have qq164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq137 _ qq157) qq163
       (@HeckeWeil.Money.flipEq _ _ qq109) :); have qq171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 204800000 _) qq170 (HeckeWeil.Money.flipEq _ _ qq106) :); have qq187 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq174 _ qq172) qq186 (@HeckeWeil.Money.weakenEq _ _ qq103) :); have qq188 := (HeckeWeil.Money.stepLL _ _ _ qq164 (HeckeWeil.Money.stepLL _ _ _ qq171 qq187) :);
       have qq189 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq145 qq159) qq188 :); have qq200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq199 (@HeckeWeil.Money.payRight 40960000 _ _ qq184 _
       (@HeckeWeil.Money.payRight 40960000 _ _ qq179 _ (@HeckeWeil.Money.payLeft 40960000 qq192 qq168 _ _ (HeckeWeil.Money.payRight _ _ _ qq135 _ qq182)))) (@HeckeWeil.Money.flipEq _ _ qq98) :);
       have qq211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq207 qq208) (HeckeWeil.Money.payRight _ _ _ qq206 _ qq210) (@HeckeWeil.Money.flipEq _ _ qq97) :);
       have qq223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq221 (HeckeWeil.Money.payLeft _ _ _ qq215 _ qq222) (@HeckeWeil.Money.flipEq _ _ qq96) :); have qq239 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq232 qq236) (HeckeWeil.Money.payRight _ _ _ qq231 _ qq238) (@HeckeWeil.Money.flipEq _ _ qq95) :); have qq350 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq344 qq349 qq105 :);
       have qq364 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq358 qq363 qq104 :); have qq376 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq371 qq375 qq93 :); have qq381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq379 qq380 qq92 :);
       have qq382 := (HeckeWeil.Money.stepTL _ _ _ qq364 (HeckeWeil.Money.stepLL _ _ _ qq376 qq381) :); have qq416 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq410 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq414 qq415) qq85 :); have qq420 := (fun
       (qq115 : 0 < qq18) => have qq258 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq257 qq115 qq113) :); have qq259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq231 _ qq241)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq245 qq251) (HeckeWeil.Money.weakenEq _ _ qq258) :); have qq260 := (HeckeWeil.Money.stepLL _ _ _ qq223 (HeckeWeil.Money.stepLL _ _ _ qq239 qq259) :); have qq261 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq200 qq211) qq260 :); have qq274 := (HeckeWeil.Money.DB.Same.pos qq273 (HeckeWeil.Money.protectCut _ qq257 qq115 qq113) :); have qq275 := (HeckeWeil.Money.weakenEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ qq274) :); have qq276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq264 _ qq263) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq268 qq272) qq275 :);
       have qq302 := (HeckeWeil.Money.protectCut _ qq295 (HeckeWeil.Money.protectCut _ qq301 qq115 qq87) qq88 :); have qq303 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq302) :);
       have qq304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq289 (@HeckeWeil.Money.payLeft 122880000 _ _ qq284 qq22 (@HeckeWeil.Money.payRight 122880000 _ _ qq281 qq22
       (@HeckeWeil.Money.payLeft 122880000 qq139 qq140 qq249 qq22 qq116))) qq303 :); have qq312 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq11 1) qq302 :); have qq313 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.DB.mulPP _ _ qq312 qq107) :); have qq314 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq309 qq311 (HeckeWeil.Money.flipEq _ _ qq313) :); have qq335 := (HeckeWeil.Money.protectCut _ qq334
       (HeckeWeil.Money.protectCut _ qq257 qq115 qq113) qq91 :); have qq336 := (HeckeWeil.Money.DB.mulLogP _ _ (qq73 qq90 qq335 qq89) :); have qq337 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq325 (HeckeWeil.Money.payRight _ _ _ qq321 _ qq328)
       (HeckeWeil.Money.flipEq _ _ qq336) :); have qq351 := (HeckeWeil.Money.stepLT _ _ _ qq314 (HeckeWeil.Money.stepLT _ _ _ qq337 qq350) :); have qq352 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq276 qq304) qq351 :);
       have qq396 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 2 24999999 qq18) qq115 :); have qq397 := (qq74 qq313 (HeckeWeil.Money.DB.mulLogP _ _ qq302) (HeckeWeil.Money.DB.mulLogP _ _ qq396) qq258
       (HeckeWeil.Money.DB.mulLogP _ _ qq115) qq93 qq94 qq95 qq96 qq99 qq100 qq101 qq102 qq104 qq105 qq106 qq112 qq114 :); have qq398 := (HeckeWeil.Money.protectCut _ qq395 qq397 (HeckeWeil.Money.DB.mulPP _ _ qq312 qq107) :);
       have qq399 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq15) _ qq84 _ (@HeckeWeil.Money.Bridge.dyadic _ qq16 qq127 (@HeckeWeil.Money.Bridge.right qq16) 1) (HeckeWeil.Money.DB.mulPP _ _ qq312 qq107)
       (qq82 qq111 qq108 qq398) :); have qq400 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ qq369 _ qq75 (@HeckeWeil.Money.payRight 40960000 qq141 qq320 qq368 qq75 qq310))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq388 qq389) qq399 :); have qq406 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 81920000 _ _ qq387 qq130 (@HeckeWeil.Money.payLeft 81920000 _ _ qq136 qq130
       (@HeckeWeil.Money.payRight 81920000 _ _ qq129 qq130 qq327))) qq405 (@HeckeWeil.Money.Bridge.cmpLe _ qq8 qq130 (@HeckeWeil.Money.Bridge.right qq8) _ qq9 qq77 (@HeckeWeil.Money.Bridge.right qq9) (qq73 qq90 qq335 qq89) qq86) :);
       have qq417 := (HeckeWeil.Money.stepTL _ _ _ qq400 (HeckeWeil.Money.stepLL _ _ _ qq406 qq416) :); have qq418 := (HeckeWeil.Money.stepTT _ _ _ qq352 (HeckeWeil.Money.stepTT _ _ _ qq382 qq417) :);
       have qq419 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq189 qq261) qq418 :); (HeckeWeil.Money.crash _ qq419 :) :); (HeckeWeil.Money.refuteLt _ _ qq420 :)
     have qq426 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq8) _ (HeckeWeil.Money.payLeaf 0 1 qq12)
     let qq427 := HeckeWeil.Money.scale 1 qq9
     have qq428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq12) _ (HeckeWeil.Money.payLeaf 1 1 qq8)
     have qq434 := fun (qq422 : qq12 = qq8) (qq423 : 0 < qq9) (qq424 : qq9 ≤ qq12) => have qq429 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq427 _ qq426) (HeckeWeil.Money.payRight _ _ _ qq427 _ qq428)
       (HeckeWeil.Money.weakenEq _ _ qq422) :); have qq430 := (HeckeWeil.Money.stepLT _ _ _ qq429 (@HeckeWeil.Money.payLt 0 _ _ _ _ qq9 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 qq427 _ _ qq9
       (@HeckeWeil.Money.payLeaf 1 1 qq9)) qq423) :); have qq433 := (fun (qq425 : qq8 ≤ 0) => have qq431 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq8 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq8 qq428)
       (@HeckeWeil.Money.payZero 1 _) qq425) (@HeckeWeil.Money.payLe 1 _ _ _ qq9 qq12 (@HeckeWeil.Money.payLeft 1 qq427 _ _ qq9 (@HeckeWeil.Money.payLeaf 1 1 qq9)) (HeckeWeil.Money.payRight _ _ _ qq427 _ qq426) qq424) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq430 qq431) :) :); (HeckeWeil.Money.refuteLe _ _ qq433 :)
     let qq454 := HeckeWeil.Money.scale 10240000 qq77
     have qq455 := HeckeWeil.Money.payRight _ _ _ qq454 _ (HeckeWeil.Money.payLeaf 0 30720000 qq22)
     have qq456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30720000 (Real.log 1)) _ qq455
     have qq457 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq456
     let qq458 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 10240000 qq24
     let qq459 := HeckeWeil.Money.scale 10240000 qq75
     let qq460 := HeckeWeil.Money.scale 10240000 qq80
     let qq461 := HeckeWeil.Money.scale 10240000 qq76 + qq460
     let qq462 := qq459 + qq461
     let qq463 := qq458 + qq462
     let qq464 := HeckeWeil.Money.scale 10240000 qq21
     let qq465 := HeckeWeil.Money.scale 10240000 qq79
     let qq466 := qq464 + qq465
     let qq467 := HeckeWeil.Money.scale 10240000 qq78
     let qq468 := qq467 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let qq469 := qq466 + qq468 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq470 := HeckeWeil.Money.payLeft _ _ _ qq469 _ (HeckeWeil.Money.payLeft _ _ _ qq463 _ qq457)
     let qq471 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 30720000 (Real.log 1) + (qq454 + qq138))
     let qq472 := HeckeWeil.Money.scale 30720000 (Real.log 1) + (qq454 + HeckeWeil.Money.scale 30720000 qq22)
     let qq473 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472 + qq463 + qq469
     have qq474 := HeckeWeil.Money.payScale 10240000 3 (qq471 + qq463 + qq469) qq473 qq22 qq470
     have qq475 := HeckeWeil.Money.payRight _ _ _ qq471 _ (@HeckeWeil.Money.payLeft 10240000 qq458 _ qq462 qq24 (@HeckeWeil.Money.payRight 10240000 _ _ _ qq24 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq24)))
     have qq477 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 10240000 _ qq466 qq468 qq21 (@HeckeWeil.Money.payLeft 10240000 _ qq464 qq465 qq21
       (@HeckeWeil.Money.payLeaf 0 10240000 qq21)))
     let qq478 := HeckeWeil.Money.scale 20480000 qq24
     let qq479 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq478
     let qq480 := qq479 + qq462
     let qq481 := qq471 + qq480
     have qq482 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30720000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 20480000 qq138 _ qq454 qq22 (@HeckeWeil.Money.payLeaf 0 20480000 qq22))
     have qq483 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq482
     let qq484 := HeckeWeil.Money.scale 0 qq21 + qq465
     let qq485 := qq484 + qq468 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq486 := HeckeWeil.Money.payLeft _ _ _ qq485 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq483)
     let qq487 := HeckeWeil.Money.scale 20480000 qq22
     let qq488 := qq454 + qq487
     let qq489 := HeckeWeil.Money.scale 30720000 (Real.log 1) + qq488
     have qq490 := HeckeWeil.Money.payScale 10240000 2 (qq481 + qq485) (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq489 + qq480 + qq485) qq22 qq486
     have qq492 := HeckeWeil.Money.payLeaf 30720000 30720000 (Real.log 1)
     have qq493 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq488 _ qq492)
     have qq494 := HeckeWeil.Money.payLeft _ _ _ qq485 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq493)
     have qq496 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999))
     have qq497 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq496
     have qq498 := HeckeWeil.Money.payRight _ _ _ qq484 _ (HeckeWeil.Money.payRight _ _ _ qq467 _ qq497)
     have qq499 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq498
     let qq500 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 61440000 (Real.log 1) + qq488) + qq480
     have qq501 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq502 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999))) _ qq501
     have qq503 := HeckeWeil.Money.payRight _ _ _ qq484 _ (HeckeWeil.Money.payRight _ _ _ qq467 _ qq502)
     have qq504 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq503
     have qq505 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0))
     have qq506 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq505
     have qq507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq506
     let qq508 := qq467 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let qq509 := qq484 + qq508
     have qq510 := HeckeWeil.Money.payRight _ _ _ qq500 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq507)
     have qq511 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq500 _ qq504) (HeckeWeil.Money.payNeg _ _ _ _ qq510)
     have qq514 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))
     have qq515 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0))) _ qq514
     have qq516 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq515
     have qq517 := HeckeWeil.Money.payRight _ _ _ qq500 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq516)
     have qq518 := HeckeWeil.Money.payScale 10240000 1 (qq500 + (qq509 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq500 + (qq509 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) qq517
     have qq519 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
     have qq520 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq519
     have qq521 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq520
     have qq522 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq521
     have qq523 := HeckeWeil.Money.payRight _ _ _ qq500 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq522)
     have qq524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq505
     have qq525 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq524
     have qq526 := HeckeWeil.Money.payRight _ _ _ qq500 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq525)
     have qq528 := HeckeWeil.Money.payLeaf 2032496752500 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1) _ qq528
     let qq530 := HeckeWeil.Money.scale 51200000 (Real.log 1) + qq488
     have qq531 := HeckeWeil.Money.payLeft _ _ _ qq480 _ (HeckeWeil.Money.payLeft _ _ _ qq530 _ qq529)
     let qq532 := qq509 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq533 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032496752500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq530 + qq480
     have qq534 := HeckeWeil.Money.payScale 10240000 6 (qq533 + qq532) (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq530 + qq480 + qq532) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq532 _ qq531)
     have qq535 := HeckeWeil.Money.payLeaf 51200000 10240000 (Real.log 1)
     have qq536 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032558192500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq488 _ qq535)
     have qq537 := HeckeWeil.Money.payLeft _ _ _ qq532 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq536)
     have qq539 := HeckeWeil.Money.payLeaf 10240000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq540 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq539
     have qq541 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq540
     let qq542 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032496752500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 40960000 (Real.log 1) + qq488)
     let qq543 := qq542 + qq480
     have qq544 := HeckeWeil.Money.payRight _ _ _ qq543 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq541)
     let qq545 := qq509 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq546 := HeckeWeil.Money.payScale 10240000 4 (qq543 + (qq509 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq543 + qq545) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq544
     have qq547 := HeckeWeil.Money.payLeaf 40960000 10240000 (Real.log 1)
     have qq548 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032496752500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq488 _ qq547)
     have qq549 := HeckeWeil.Money.payLeft _ _ _ qq545 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq548)
     have qq550 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0))) _ qq514
     have qq551 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq550
     have qq552 := HeckeWeil.Money.payRight _ _ _ qq543 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq551)
     have qq554 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq555 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq554
     have qq556 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq555
     have qq557 := HeckeWeil.Money.payRight _ _ _ qq543 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq556)
     let qq558 := qq509 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq559 := HeckeWeil.Money.payScale 10240000 1 (qq543 + qq558) (qq543 + (qq509 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq557
     have qq560 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq561 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq560
     have qq562 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq561
     have qq563 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq562
     have qq564 := HeckeWeil.Money.payRight _ _ _ qq543 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq563)
     have qq565 := HeckeWeil.Money.payRight _ _ _ qq542 _ (@HeckeWeil.Money.payLeft 10240000 qq479 _ qq462 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq478 _ (@HeckeWeil.Money.payLeaf 10240000 10240000 _)))
     have qq567 := HeckeWeil.Money.payLeaf 2032476272500 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq568 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1) _ qq567
     let qq569 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq478
     let qq570 := qq569 + qq462
     have qq571 := HeckeWeil.Money.payLeft _ _ _ qq570 _ (HeckeWeil.Money.payLeft _ _ _ qq489 _ qq568)
     let qq572 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032476272500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq489
     let qq573 := qq572 + qq570
     have qq574 := HeckeWeil.Money.payScale 10240000 2 (qq573 + qq558) (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032496752500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq489 + qq570 + qq558) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq558 _ qq571)
     have qq575 := HeckeWeil.Money.payLeaf 30720000 10240000 (Real.log 1)
     have qq576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032496752500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq488 _ qq575)
     have qq577 := HeckeWeil.Money.payLeft _ _ _ qq558 _ (HeckeWeil.Money.payLeft _ _ _ qq570 _ qq576)
     have qq578 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq561
     have qq579 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq578
     have qq580 := HeckeWeil.Money.payRight _ _ _ qq573 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq579)
     have qq584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 10240000 _ qq484 qq508 qq79 (@HeckeWeil.Money.payRight 10240000 _ qq465 _ qq79 (@HeckeWeil.Money.payLeaf 0 10240000 qq79)))
     let qq585 := HeckeWeil.Money.scale 0 qq79
     have qq586 := HeckeWeil.Money.payLeft _ _ _ qq585 _ (HeckeWeil.Money.payLeaf 0 10240000 qq21)
     have qq587 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq508 _ qq586)
     have qq588 := HeckeWeil.Money.payRight _ _ _ qq569 _ (@HeckeWeil.Money.payRight 10240000 qq461 _ qq459 qq80 (@HeckeWeil.Money.payRight 10240000 qq460 _ _ qq80 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq80)))
     let qq589 := qq464 + qq585
     let qq590 := qq589 + qq508 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq591 := HeckeWeil.Money.payLeft _ _ _ qq590 _ (HeckeWeil.Money.payRight _ _ _ qq572 _ qq588)
     have qq592 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq573 _ qq587) qq591
     have qq594 := HeckeWeil.Money.payRight _ _ _ qq569 _ (@HeckeWeil.Money.payRight 10240000 qq461 _ qq459 qq76 (@HeckeWeil.Money.payLeft 10240000 _ _ qq460 qq76 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq76)))
     have qq595 := HeckeWeil.Money.payLeft _ _ _ qq590 _ (HeckeWeil.Money.payRight _ _ _ qq572 _ qq594)
     have qq596 := HeckeWeil.Money.payLeft _ _ _ qq487 _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq77)
     have qq597 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30720000 (Real.log 1)) _ qq596
     have qq598 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032476272500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq597
     let qq599 := qq459 + (HeckeWeil.Money.scale 20480000 qq76 + qq460)
     let qq600 := qq569 + qq599
     have qq601 := HeckeWeil.Money.payLeft _ _ _ qq590 _ (HeckeWeil.Money.payLeft _ _ _ qq600 _ qq598)
     have qq603 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 10240000 _ qq508 qq589 qq78 (@HeckeWeil.Money.payLeft 10240000 _ qq467 _ qq78 (@HeckeWeil.Money.payLeaf 0 10240000 qq78)))
     let qq604 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032476272500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 30720000
       (Real.log 1) + (HeckeWeil.Money.scale 20480000 qq77 + qq487)) + qq600
     have qq605 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq496
     let qq606 := HeckeWeil.Money.scale 0 qq78
     have qq607 := HeckeWeil.Money.payRight _ _ _ qq589 _ (HeckeWeil.Money.payRight _ _ _ qq606 _ qq605)
     have qq608 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq607
     have qq609 := HeckeWeil.Money.payRight _ _ _ qq464 _ (HeckeWeil.Money.payLeaf 0 10240000 qq79)
     let qq610 := qq606 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     have qq611 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq610 _ qq609)
     have qq612 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq604 _ qq608) (HeckeWeil.Money.payRight _ _ _ qq604 _ qq611)
     have qq614 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq615 := HeckeWeil.Money.payLeft _ _ _ qq599 _ (HeckeWeil.Money.payLeft _ _ _ qq478 _ qq614)
     let qq616 := qq466 + qq610
     let qq617 := qq616 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq618 := HeckeWeil.Money.payLeft _ _ _ qq617 _ (HeckeWeil.Money.payRight _ _ _ qq572 _ qq615)
     have qq619 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq618 (@HeckeWeil.Money.payLeft 10240000 _ qq604 qq617 qq77 (HeckeWeil.Money.payLeft _ _ _ qq600 _ qq598))
     have qq620 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30720000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 10240000 qq487 _ qq454 qq22 (@HeckeWeil.Money.payLeaf 20480000 10240000 qq22))
     have qq621 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032476272500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq620
     have qq622 := HeckeWeil.Money.payLeft _ _ _ (qq479 + qq599) _ qq621
     have qq624 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq24)
     let qq625 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032476272500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472
     have qq626 := HeckeWeil.Money.payRight _ _ _ qq625 _ (HeckeWeil.Money.payLeft _ _ _ qq462 _ qq624)
     have qq627 := HeckeWeil.Money.payRight _ _ _ qq479 _ (@HeckeWeil.Money.payRight 10240000 qq461 _ qq459 qq76 (@HeckeWeil.Money.payLeft 10240000 _ _ qq460 qq76 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq76)))
     have qq628 := HeckeWeil.Money.payLeft _ _ _ qq617 _ (HeckeWeil.Money.payRight _ _ _ qq625 _ qq627)
     have qq629 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq626) qq628
     have qq630 := HeckeWeil.Money.payRight _ _ _ qq625 _ (@HeckeWeil.Money.payRight 10240000 qq462 _ qq458 qq75 (@HeckeWeil.Money.payLeft 10240000 qq459 _ qq461 qq75 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq75)))
     have qq634 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2032476272500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1408747735132 1)
     let qq635 := qq458 + (HeckeWeil.Money.scale 20480000 qq75 + qq461)
     have qq636 := HeckeWeil.Money.payLeft _ _ _ qq635 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq634)
     let qq637 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2032476272500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472 + qq635 + qq617
     have qq638 := HeckeWeil.Money.payScale 203253172 6931 qq637 (qq625 + qq635 + qq617) 1 (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq636)
     have qq639 := HeckeWeil.Money.payLeaf 2032476272500 2032531720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq640 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq639
     have qq641 := HeckeWeil.Money.payLeft _ _ _ qq635 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq640)
     let qq642 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4065007992500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472 + qq635 + qq617
     have qq643 := HeckeWeil.Money.payScale 203253172 10000 qq637 qq642 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq641)
     have qq645 := HeckeWeil.Money.payLeaf 2032769482500 2032238510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq645
     have qq647 := HeckeWeil.Money.payLeft _ _ _ qq635 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq646)
     let qq648 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2032769482500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472 + qq635 + qq617
     have qq649 := HeckeWeil.Money.payScale 203223851 10000 qq648 qq642 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq647)
     have qq650 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2032769482500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1408747735132 1)
     have qq651 := HeckeWeil.Money.payLeft _ _ _ qq635 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq650)
     let qq652 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032769482500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472 + qq635 + qq617
     have qq653 := HeckeWeil.Money.payScale 203223851 6932 qq648 qq652 1 (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq651)
     have qq655 := HeckeWeil.Money.payLeaf 2032531720000 237762500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq656 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1) _ qq655
     have qq657 := HeckeWeil.Money.payLeft _ _ _ qq635 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq656)
     let qq658 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032531720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472
     let qq659 := qq658 + qq635
     let qq660 := qq659 + qq617
     have qq661 := HeckeWeil.Money.payScale 12500 19021 qq660 qq652 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq657)
     have qq662 := HeckeWeil.Money.payLeaf 0 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq663 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq662
     have qq664 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ qq663
     have qq665 := HeckeWeil.Money.payRight _ _ _ qq659 _ (HeckeWeil.Money.payRight _ _ _ qq616 _ qq664)
     let qq666 := qq616 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq667 := HeckeWeil.Money.payScale 12500 4096 qq660 (qq659 + qq666) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq665
     have qq669 := HeckeWeil.Money.payRight _ _ _ qq658 _ (@HeckeWeil.Money.payRight 10240000 qq462 _ qq458 qq75 (@HeckeWeil.Money.payLeft 10240000 qq459 _ qq461 qq75 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq75)))
     have qq670 := HeckeWeil.Money.payLeaf 2032531720000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq671 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1) _ qq670
     have qq672 := HeckeWeil.Money.payLeft _ _ _ qq463 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq671)
     let qq673 := HeckeWeil.Money.scale 1408747735132 1 + HeckeWeil.Money.scale 2032541960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq472 + qq463
     have qq674 := HeckeWeil.Money.payScale 10240000 1 (qq658 + qq463 + qq666) (qq673 + qq666) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq666 _ qq672)
     have qq675 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _
       (HeckeWeil.Money.payLeaf 0 10240000 qq78)
     have qq676 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq466 _ qq675)
     have qq677 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq674 (HeckeWeil.Money.payRight _ _ _ qq673 _ qq676)
     have qq679 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 10240000 qq468 _ qq466 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq467 _
       (@HeckeWeil.Money.payRight 10240000 _ _ _ _ qq501)))
     let qq680 := qq673 + qq469
     have qq681 := HeckeWeil.Money.payScale 2500 4096 qq680 (qq673 + (qq466 + (qq467 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999)) + HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)))) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0)) + HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + (HeckeWeil.Money.scale 51200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ qq673 _ qq679)
     have qq682 := HeckeWeil.Money.payLeaf 2032541960000 16232500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq683 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1408747735132 1) _ qq682
     have qq684 := HeckeWeil.Money.payLeft _ _ _ qq463 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq683)
     have qq685 := HeckeWeil.Money.payScale 2500 6493 qq680 qq473 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq469 _ qq684)
     have qq691 := fun (qq435 : qq75 = qq24 + qq76) (qq436 : qq22 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq77) (qq437 : qq78 = Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999) + qq79) (qq438 : qq80 = qq76 + qq77)
       (qq439 : qq79 = qq21 + qq80) (qq440 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq441 : HeckeWeil.Money.scale 4096
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq442 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq443 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq444 : Real.log (HeckeWeil.Money.NormLemma.qp 390624 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq445 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq446 : Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) (qq447 : Real.log (HeckeWeil.Money.NormLemma.qp 2 24999999) = Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + -Real.log (HeckeWeil.Money.NormLemma.qp 24999999 0))
       (qq448 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq449 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (qq450 : Real.log 1 = 0) (qq451 : qq21 = qq23) (qq452 : qq24 = qq25) => have qq476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq474 (HeckeWeil.Money.payLeft _ _ _ qq469 _ qq475) (HeckeWeil.Money.flipEq _ _ qq452) :);
       have qq491 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq481 _ qq477) qq490 (HeckeWeil.Money.weakenEq _ _ qq451) :); have qq495 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 30720000 _) qq494 (HeckeWeil.Money.flipEq _ _ qq450) :); have qq512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq500 _ qq499) qq511 (@HeckeWeil.Money.weakenEq _ _ qq447) :);
       have qq513 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq476 qq491) (HeckeWeil.Money.stepLL _ _ _ qq495 qq512) :); have qq527 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq518 qq523) qq526 (@HeckeWeil.Money.flipEq _ _ qq446) :); have qq538 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq534 qq537)
       (@HeckeWeil.Money.payRight 10240000 qq532 _ qq533 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq509 _ (@HeckeWeil.Money.payRight 10240000 _ _ _ _ qq521))) (@HeckeWeil.Money.flipEq _ _ qq445) :);
       have qq553 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq546 qq549) qq552 (@HeckeWeil.Money.flipEq _ _ qq444) :); have qq566 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq559 qq564) (HeckeWeil.Money.payLeft _ _ _ qq558 _ qq565) (@HeckeWeil.Money.flipEq _ _ qq443) :); have qq581 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq574 qq577) qq580 (@HeckeWeil.Money.flipEq _ _ qq442) :); have qq582 := (HeckeWeil.Money.stepLL _ _ _ qq553 (HeckeWeil.Money.stepLL _ _ _ qq566 qq581) :);
       have qq583 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq527 qq538) qq582 :); have qq593 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq573 _ qq584) qq592
       (@HeckeWeil.Money.weakenEq qq79 _ qq439) :); have qq602 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq591 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq595 qq601) (@HeckeWeil.Money.weakenEq qq80 _ qq438) :);
       have qq613 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq604 _ qq603) qq612 (@HeckeWeil.Money.weakenEq qq78 _ qq437) :); have qq623 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq619
       (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq622) (@HeckeWeil.Money.flipEq qq22 _ qq436) :); have qq631 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq629 (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq630) (@HeckeWeil.Money.flipEq qq75 _ qq435) :);
       have qq632 := (HeckeWeil.Money.stepLL _ _ _ qq613 (HeckeWeil.Money.stepLL _ _ _ qq623 qq631) :); have qq633 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq593 qq602) qq632 :);
       have qq644 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq638 qq643 qq449 :); have qq654 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq649 qq653 qq448 :); have qq668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq661 qq667 qq440 :);
       have qq686 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq681 qq685 qq441 :); have qq690 := (fun (qq453 : qq75 ≤ qq81) => have qq678 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq666 _ qq669) qq677 qq453 :);
       have qq687 := (HeckeWeil.Money.stepLL _ _ _ qq668 (HeckeWeil.Money.stepLL _ _ _ qq678 qq686) :); have qq688 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq644 qq654) qq687 :);
       have qq689 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq513 qq583) (HeckeWeil.Money.stepLT _ _ _ qq633 qq688) :); (HeckeWeil.Money.crash _ qq689 :) :); (HeckeWeil.Money.refuteLe _ _ qq690 :)
     let qq696 := HeckeWeil.Money.scale 0 qq20
     let qq697 := qq696 + HeckeWeil.Money.scale 2 qq15
     have qq698 := HeckeWeil.Money.payLeft _ _ _ qq697 _ (@HeckeWeil.Money.payLeft 2 qq84 _ qq83 qq16 (@HeckeWeil.Money.payLeaf 2 2 qq16))
     let qq699 := HeckeWeil.Money.scale 4 qq16
     have qq700 := HeckeWeil.Money.payRight _ _ _ qq699 _ (HeckeWeil.Money.payLeaf 2 2 qq19)
     have qq701 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq698 (HeckeWeil.Money.payLeft _ _ _ qq697 _ qq700)
     have qq703 := HeckeWeil.Money.payRight _ _ _ qq696 _ (HeckeWeil.Money.payLeaf 0 2 qq15)
     let qq704 := qq699 + HeckeWeil.Money.scale 4 qq19
     let qq705 := HeckeWeil.Money.scale 0 qq15
     have qq706 := HeckeWeil.Money.payLeft _ _ _ qq705 _ (HeckeWeil.Money.payLeaf 0 2 qq20)
     let qq708 := qq699 + qq83
     let qq709 := HeckeWeil.Money.scale 2 qq20
     let qq710 := qq709 + qq705
     have qq711 := HeckeWeil.Money.payScale 1 2 (qq708 + qq710) (qq704 + qq710) qq19 (@HeckeWeil.Money.payLeft 2 _ qq704 _ qq19 qq700)
     have qq712 := HeckeWeil.Money.payRight _ _ _ qq708 _ (@HeckeWeil.Money.payRight 1 qq705 _ qq709 qq15 (@HeckeWeil.Money.payLeaf 0 1 qq15))
     let qq714 := qq709 + HeckeWeil.Money.scale 1 qq15
     have qq715 := HeckeWeil.Money.payScale 1 2 (qq84 + qq83 + qq714) (qq708 + qq714) qq16 (@HeckeWeil.Money.payLeft 2 _ qq708 _ qq16 (@HeckeWeil.Money.payLeft 2 qq84 qq699 qq83 qq16 (@HeckeWeil.Money.payLeaf 2 2 qq16)))
     have qq719 := fun (qq692 : qq20 = qq20) (qq693 : qq15 < qq20) (qq694 : qq83 < qq15) => have qq702 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq20 (@HeckeWeil.Money.payLeft 2 _ _ _ qq20
       (@HeckeWeil.Money.payLeaf 0 2 qq20))) qq701 (HeckeWeil.Money.weakenEq _ _ qq692) :); have qq707 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq704 _ qq703)
       (HeckeWeil.Money.payRight _ _ _ qq704 _ qq706) qq693 :); have qq713 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq711 qq712 qq694 :); have qq718 := (fun (qq695 : qq84 ≤ qq15) => have qq716 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq715
       (@HeckeWeil.Money.payRight 1 qq714 _ _ qq15 (@HeckeWeil.Money.payRight 1 _ _ qq709 qq15 (@HeckeWeil.Money.payLeaf 1 1 qq15))) qq695 :); have qq717 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq702 qq707)
       (HeckeWeil.Money.stepTL _ _ _ qq713 qq716) :); (HeckeWeil.Money.crash _ qq717 :) :); (HeckeWeil.Money.refuteLe _ _ qq718 :)
     have qq720 := HeckeWeil.Money.protectCut _ qq421 (HeckeWeil.Money.protectCut _ qq434) (HeckeWeil.Money.protectCut _ qq691) (HeckeWeil.Money.protectCut _ qq719)
     have qq721 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq727 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq731 := fun (qq722 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq723 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq725 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq722 :);
       have qq726 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq723 :); have qq730 := (fun (qq724 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq728 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq727 qq724 :);
       have qq729 := (HeckeWeil.Money.stepTT _ _ _ qq725 (HeckeWeil.Money.stepTT _ _ _ qq726 qq728) :); (HeckeWeil.Money.crash _ qq729 :) :); (HeckeWeil.Money.refuteLt _ _ qq730 :)
     have qq732 := HeckeWeil.Money.protectCut _ qq731 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq733 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq721 2) HeckeWeil.Money.DB.onePos qq732
     have qq734 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq735 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq736 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq735
     have qq737 := HeckeWeil.Money.NormLemma.tr _ _ _ qq736 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq738 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq737
     have qq739 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq738) (HeckeWeil.Money.NormLemma.rr qq7)
     have qq740 := HeckeWeil.Money.Translate.yes _ _ qq739 (t_big u)
     have qq741 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq740
     have qq745 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq12) _ (HeckeWeil.Money.payLeaf 0 1 qq8)
     have qq746 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq8) _ (HeckeWeil.Money.payLeaf 1 1 qq12)
     have qq751 := fun (qq742 : qq12 = qq8) (qq743 : qq12 ≤ qq9) => have qq747 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq427 _ qq745) (HeckeWeil.Money.payRight _ _ _ qq427 _ qq746)
       (HeckeWeil.Money.flipEq _ _ qq742) :); have qq750 := (fun (qq744 : qq9 < qq8) => have qq748 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq12 qq9 (HeckeWeil.Money.payRight _ _ _ qq427 _ qq746)
       (@HeckeWeil.Money.payLeft 1 qq427 _ _ qq9 (@HeckeWeil.Money.payLeaf 1 1 qq9)) qq743) (@HeckeWeil.Money.payLt 0 _ _ _ qq9 qq8 (@HeckeWeil.Money.payLeft 1 qq427 _ _ qq9 (@HeckeWeil.Money.payLeaf 1 1 qq9))
       (HeckeWeil.Money.payRight _ _ _ qq427 _ qq745) qq744) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq747 qq748) :) :); (HeckeWeil.Money.refuteLt _ _ qq750 :)
     have qq752 := HeckeWeil.Money.NormLemma.ticomm qq7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq753 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq754 := HeckeWeil.Money.DB.rpPos _ qq7 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq755 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq7)
     have qq756 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq755
     have qq757 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq756
     have qq758 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq757
     have qq759 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq758 (r_eq u))
     have qq760 := HeckeWeil.Money.protectCut _ qq751 (HeckeWeil.Money.DB.rpLog _ _ _ qq752 qq753) (HeckeWeil.Money.DB.logPosLe _ _ qq754 qq759)
     have qq761 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq8) _ _ _ (HeckeWeil.Money.Bridge.right qq9) (HeckeWeil.Money.DB.mulPP _ _ qq733 qq741) qq760
     have qq762 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq9) qq761
     have qq763 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq758 (r_eq u))
     have qq764 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ qq754 qq759) qq763
     have qq765 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have qq766 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
     have qq767 := HeckeWeil.Money.LogConst.splitLog 268435455 1 28 0 rfl
     have qq768 := HeckeWeil.Money.LogConst.splitLog 9999999999999999999999999999 24 14 268435455 rfl
     have qq769 := HeckeWeil.Money.LogConst.splitLog 390624 24 4 0 rfl
     have qq770 := HeckeWeil.Money.LogConst.splitLog 24999999 390624 1 63 rfl
     have qq771 := HeckeWeil.Money.LogConst.ratLog 0 9999999999999999999999999999
     have qq772 := HeckeWeil.Money.Translate.rdiv (L u) (OfScientific.ofScientific 1 false 30)
     have qq773 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq9) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have qq774 := HeckeWeil.Money.NormLemma.ticomm qq9 (HeckeWeil.Money.NormLemma.qp 99 0)
     have qq775 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 29)
     have qq776 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 29
     have qq777 := HeckeWeil.Money.NormLemma.qp_pow 9 0 30 999999999999999999999999999999 0 rfl
     have qq778 := HeckeWeil.Money.NormLemma.tr _ _ _ qq775 (HeckeWeil.Money.NormLemma.tr _ _ _ qq776 qq777)
     have qq779 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 30) qq778
     have qq780 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq779
     have qq781 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)
     have qq782 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 30) (HeckeWeil.Money.NormLemma.tr _ _ _ qq780 qq781)
     have qq783 := HeckeWeil.Money.NormLemma.qp_inv 999999999999999999999999999999 0
     have qq784 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq782) qq783
     have qq785 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq773 qq774) qq784
     have qq786 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) qq9 (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999)
     have qq787 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq9 _)) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.tiass' _ _ qq9) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq9 qq9 (@HeckeWeil.Money.NormLemma.qp_mul 99 0 0 999999999999999999999999999999 0 9999999999999999999999999999 rfl)
       (HeckeWeil.Money.NormLemma.rr qq9)))
     have qq788 := HeckeWeil.Money.NormLemma.tr _ _ _ qq785 (HeckeWeil.Money.NormLemma.tr _ _ _ qq786 qq787)
     let qq789 := qq9 * 100
     have qq790 := HeckeWeil.Money.NormLemma.tr _ (qq789 * (OfScientific.ofScientific 1 false 30)⁻¹) _ qq772 qq788
     have qq791 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq790 (HeckeWeil.Money.NormLemma.rr qq2)
     have qq792 := HeckeWeil.Money.NormLemma.tr _ _ _ qq791 (@HeckeWeil.Money.NormLemma.tr _ _ qq16 (@HeckeWeil.Money.NormLemma.tiass _ qq9 qq2) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq10 (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm qq9 qq2)))
     have qq793 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have qq794 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
     have qq795 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
     have qq796 := HeckeWeil.Money.NormLemma.tr _ _ _ qq793 (HeckeWeil.Money.NormLemma.tr _ _ _ qq794 qq795)
     have qq797 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq796
     have qq798 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq797
     have qq799 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
     have qq800 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq798 qq799)
     have qq801 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 5) qq800
     have qq802 := HeckeWeil.Money.NormLemma.qp_mul 5 0 99999999999999999999 0 599999999999999999999 0 rfl
     have qq803 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq789 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) (@HeckeWeil.Money.NormLemma.tr _ _ qq17
       (@HeckeWeil.Money.NormLemma.co₂ _ qq789 qq11 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq773 qq774) (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat qq11 1))
     have qq804 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq803
     have qq805 := HeckeWeil.Money.NormLemma.tr _ _ _ qq804 (HeckeWeil.Money.NormLemma.ticomm qq2 qq17)
     have qq806 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq805
     have qq807 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq790 qq806
     have qq808 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 0 9999999999999999999999999999)
     let qq809 := qq17 * qq2
     have qq810 := HeckeWeil.Money.NormLemma.ticomm qq9 (HeckeWeil.Money.NormLemma.qp 1 0 * qq809)
     have qq811 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 1 0) qq809 qq9
     have qq812 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 1 0)
     have qq813 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq812 (HeckeWeil.Money.NormLemma.tiass qq17 qq2 qq9)
     have qq814 := HeckeWeil.Money.NormLemma.tr _ _ _ qq810 (HeckeWeil.Money.NormLemma.tr _ _ _ qq811 qq813)
     have qq815 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq808 qq814
     have qq816 := HeckeWeil.Money.NormLemma.tr _ _ _ qq815 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ qq18) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq18 qq18
       (@HeckeWeil.Money.NormLemma.qp_mul 0 9999999999999999999999999999 1 0 0 4999999999999999999999999999 rfl) (@HeckeWeil.Money.NormLemma.rr qq18)))
     have qq817 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq9 _) qq816
     have qq818 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq801 qq802) (HeckeWeil.Money.NormLemma.tr _ _ _ qq807 qq817)
     have qq819 := HeckeWeil.Money.NormLemma.tr _ _ _ qq818 (@HeckeWeil.Money.NormLemma.tr _ _ qq19 (@HeckeWeil.Money.NormLemma.tiass' _ _ qq18) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq18 qq18
       (@HeckeWeil.Money.NormLemma.qp_mul 599999999999999999999 0 0 4999999999999999999999999999 2 24999999 rfl) (@HeckeWeil.Money.NormLemma.rr qq18)))
     have qq820 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq792 qq819
     have qq821 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq789 (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) (@HeckeWeil.Money.NormLemma.tr _ _ qq14
       (@HeckeWeil.Money.NormLemma.co₂ _ qq789 qq11 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq773 qq774) (@HeckeWeil.Money.NormLemma.qp_nat 2)) (@HeckeWeil.Money.NormLemma.rpnat qq11 2))
     have qq822 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq821
     have qq823 := HeckeWeil.Money.NormLemma.tr _ _ _ qq822 (HeckeWeil.Money.NormLemma.ticomm qq2 qq14)
     have qq824 := HeckeWeil.Money.Translate.r_le qq5 _ _ _ qq820 qq823
     have qq826 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq829 := fun (qq1 : ¬qq5 ≤ qq2 * L u ^ 3) => have qq825 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq824 qq1) :); have qq827 := (HeckeWeil.Money.protectCut _ qq72 qq720
       (HeckeWeil.Money.DB.evenPos _ 2 qq762) (HeckeWeil.Money.DB.mulPP _ _ (scale_pos q) qq761) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq721 2) HeckeWeil.Money.DB.onePos qq732) qq760 qq764 (HeckeWeil.Money.DB.rpLog _ _ _ qq752 qq753) (HeckeWeil.Money.relax _ _ (scale_pos q)) (@HeckeWeil.Money.DB.logPosLe _ qq7
       (@Real.exp_pos _) qq740) qq765 qq766 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) qq767 qq768 qq769 (HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl) qq770
       (HeckeWeil.Money.LogConst.ratLog 2 24999999) qq771 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (scale_pos q) qq825 (@Real.log_exp _) qq826 (HeckeWeil.Money.NormLemma.rr qq20)
       (HeckeWeil.Money.DB.powLog qq11 2) (HeckeWeil.Money.DB.evenNN qq11 1) (HeckeWeil.Money.DB.powLog qq11 3) :); (HeckeWeil.Money.badPair _ _ qq827 (HeckeWeil.Money.relax _ _ qq762) :)
     exact Classical.byContradiction qq829)
lemma mesh_large : u.P ^ (100 * A) ≤ p.N :=
  p.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

lemma mesh_small : 1 / (p.N : ℝ) ≤ 1 / u.P ^ (100 * A) :=
  one_div_le_one_div_of_le (pow_pos u.P_pos _) p.mesh_large

end Plan
end Budget
end OAI.NumberTheory.ShaFiniteness
