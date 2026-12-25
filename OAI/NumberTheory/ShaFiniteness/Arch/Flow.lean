-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.TestOp
public import OAI.NumberTheory.ShaFiniteness.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Formal-test motion on coarse probe blocks

The probe offset tilt also gives bounds on the test in a
tilted-height system. This will be used for the taper and in
activation descent.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets Op

namespace Arch

variable {D : Script} {ι : Type} [LinearOrder ι]

structure Flow (b : D.S ⟶ᵢ fixed ι) (a : ι → ℝ) (δ : ℝ) (A : D.R) : Prop where
  good : A.Good D.n
  zero {i j} : j < i → block b i * A * block b j = 0
  cost {i j} : i ≤ j → (block b i * A * block b j).cost D.n ≤ a i - a j + δ

private lemma flow_of_coeff {b : D.S ⟶ᵢ fixed ι} {a : ι → ℝ} {δ : ℝ} {A : D.R}
    (ha : Antitone a) (hδ : 0 ≤ δ) (hA : A.Good D.n)
    (h : ∀ i j x y g, b x = std i → b y = std j → A.coeff x y g ≠ 0 →
        i ≤ j ∧ Op.archBdd (A.coeff x y g) (D.n * std (a i - a j + δ))) :
    Flow b a δ A where
  good := hA
  zero hij := block_zero _ _ _ _ fun x y g hx hy =>
    of_not_not fun he => hij.not_ge (h _ _ x y g hx hy he).1

  cost {i j} hij := by
    have hg : (block b i * A * block b j).Good D.n :=
      ((good_block ..).mul hA).mul (good_block ..)
    have hb : (block b i * A * block b j).Bdd (D.n * std (a i - a j + δ)) := by
      have hz (r : ℝˢ) : Op.archBdd (0 : Hy D.K) r := by
        (suffices q0 : ∀ (r : ℝ) (v : Arch D.K), ‖DFunLike.coe v 0‖ ≤ Real.exp r from (by
            set_option backward.isDefEq.respectTransparency false in
            have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 D.K 0) :); have q9 := (fun
              (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 r q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
              ∀ (v : Arch D.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q5 :); have q8 := (Transfer.finish (@archBdd D.K _ 0 r) _ q6 (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :)
            exact Transfer.doneClose _ _ q11); clear r; intro r); simp [Real.exp_nonneg]
      rw [Op.bdd_iff]
      intro x y g
      rw [coeff_mul_block, coeff_block_mul]
      split_ifs with hy hx
      · by_cases he : A.coeff x y g = 0
        · rw [he]; exact hz _
        exact (h _ _ x y g hx hy he).2
      · exact hz _
      · exact hz _
    refine (hb.good hg.supp hg.integral ?_ (add_nonneg (sub_nonneg.mpr (ha hij)) hδ)).2
    rw [mul_comm, mul_div_cancel_right₀ _ (cast_pos D.fits.large).ne']
    exact HasSt.of_std _

def fund (u : Param) (s : ℝ) := s * u.L ^ 4

def depth (u : Param) (s : ℝ) (i : Fin (rows u)) := fund u s * tilt _ i

variable {u : Param} {s : ℝ}

lemma fund_pos (u : Param) (hs : 0 < s) : 0 < fund u s := by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := Real.log (Nat.cast (Param.r u))
                                                              let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                                              let q4 := HeckeWeil.Money.scale 1 q3
                                                              let q5 : ℝ := Nat.cast u.t
                                                              let q6 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5
                                                              let q7 := HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ q5))
                                                              let q8 := HeckeWeil.Money.scale (nat_lit 100) q6 + q7
                                                              let q9 := HeckeWeil.Money.scale 0 q2 + q4 + q8
                                                              let q10 := HeckeWeil.Money.scale 100 q2 + q4
                                                              have q11 := HeckeWeil.Money.payScale 1 100 q9 (q10 + q8) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                              let q12 := HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3
                                                              have q13 := HeckeWeil.Money.payScale 1 1 q9 (q12 + q8) q3 (@HeckeWeil.Money.payLeft 1 _ _ q8 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)))
                                                              have q14 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                                                              have q15 := HeckeWeil.Money.NormLemma.ticomm q5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                              have q16 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                              have q17 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q15 q16)
                                                              have q18 := HeckeWeil.Money.payLeft _ _ _ q7 _ (HeckeWeil.Money.payLeaf 0 100 q6)
                                                              have q19 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ q5))
                                                              let q20 := HeckeWeil.Money.scale 0 q6
                                                              have q21 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payRight _ _ _ q20 _ q19)
                                                              have q22 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q12 _ q18) q21 q17
                                                              have q23 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q11 q13 q14) q22
                                                              have q24 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                              have q25 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                                              have q26 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q5)
                                                              have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q26
                                                              have q28 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q27
                                                              have q29 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q25 q28) (Param.r_eq u)
                                                              have q30 := HeckeWeil.Money.DB.logPosLe _ _ q24 (HeckeWeil.Money.flipEq _ _ q29)
                                                              have q31 := HeckeWeil.Money.payLe _ _ _ _ _ _ q21 (@HeckeWeil.Money.payLeft 100 q12 _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q30
                                                              let q33 := q3 ^ 4
                                                              have q37 := fun (q32 : q33 ≤ 0) => have q36 := (fun (q34 : 0 < q3) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 4 q34) q32 :);
                                                                (HeckeWeil.Money.refuteLt _ _ q36 :)
                                                              have q43 := fun (q38 : q33 * s ≤ 0) (q39 : 0 < s) => have q42 := (fun (q40 : 0 < q33) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q40 q39) q38 :);
                                                                (HeckeWeil.Money.refuteLt _ _ q42 :)
                                                              have q44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                              have q45 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                              have q46 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q44 q45) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                              have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ q46 (HeckeWeil.Money.NormLemma.rpnat q3 3)
                                                              have q48 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                (Param.L u) 4) q47
                                                              have q49 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q48
                                                              have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ q49 (HeckeWeil.Money.NormLemma.ticomm s q33)
                                                              have q51 := HeckeWeil.Money.Translate.r_lt _ (fund u s) _ _ (HeckeWeil.Money.NormLemma.rr 0) q50
                                                              have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                                                              let q55 := q20 + q7
                                                              let q56 := q10 + q55
                                                              have q66 := fun (q58 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q59 : HeckeWeil.Money.scale 10000 (Real.log
                                                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                                (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                                (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q58 :); have q62 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                                (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
                                                                (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q59 :); have q65 := (fun (q60 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                have q63 := (HeckeWeil.Money.stepTL _ _ _ q62 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                                (@HeckeWeil.Money.payZero 10000 _) q60) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q61 q63) :) :); (HeckeWeil.Money.refuteLe _ _ q65 :)
                                                              have q67 := HeckeWeil.Money.protectCut _ q66 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                              have q68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                              have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                              have q70 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q69
                                                              have q71 := HeckeWeil.Money.NormLemma.tr _ _ _ q70 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                              have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q71
                                                              have q73 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q72) (HeckeWeil.Money.NormLemma.rr q5)
                                                              have q74 := HeckeWeil.Money.Translate.yes _ _ q73 (Param.t_big u)
                                                              have q75 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q74
                                                              have q76 := HeckeWeil.Money.payLt 99 q56 q56 (q10 + q8) 0 q6 (HeckeWeil.Money.payZero 100 q56) (HeckeWeil.Money.payRight _ _ _ q10 _ q18) (HeckeWeil.Money.DB.mulPP _ _ q67 q75)
                                                              have q79 := fun (q1 : ¬0 < fund u s) => have q52 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q51 q1) :); have q53 := (HeckeWeil.Money.protectCut _ q37
                                                                (HeckeWeil.Money.protectCut _ q43 q52 hs) :); have q57 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q54) (HeckeWeil.Money.payZero 1 q56) q53 :);
                                                                have q77 := (HeckeWeil.Money.stepLT _ _ _ q31 (HeckeWeil.Money.stepLT _ _ _ q57 q76) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q23 q77) :)
                                                              exact Classical.byContradiction q79)

lemma depth_anti (hs : 0 < s) : Antitone (depth u s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (tilt_strictAnti.antitone h) (fund_pos _ hs).le

open Param

set_option maxHeartbeats 4000000 in
private lemma price {i : Fin u.cap} (hs : 0 < s) {n j k : ℕ} (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * u.jScale s (some i)))
    (hk : (k : ℝ) ≤ 2 * (n * (s * u.L ^ 2)))
    {x y : Fin k} (h : x ≤ y) :
    (j + (y.val : ℝ) - x.val) * u.L^2 ≤
      n * (depth u s (bucketStd (rows u) k x) - depth u s (bucketStd (rows u) k y) +
        fund u s * blur u) := by
  let R (z : Fin k) := tilt _ (bucketStd (rows u) k z)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Fin.pos x
  have hdiff : r0 * ((y.val : ℝ) - x.val) / k ≤ R x - R y + r0 / rows u := by
    rw [mul_sub, sub_div]
    linear_combination
        (bucketStd_tilt_bounds (rows u) x).1 + (bucketStd_tilt_bounds (rows u) y).2
  have hr : 0 ≤ R x - R y :=
    sub_nonneg.mpr (tilt_strictAnti.antitone (bucketStd_mono h))
  rw [depth,depth,← mul_sub]
  change _ ≤ (n : ℝ) * (fund u s * (R x - R y) + _)
  rw [add_sub_assoc]
  generalize (y.val : ℝ) - x.val = Y at *
  generalize R x - R y = Δ at *
  simp only [jScale] at hj
  (suffices q0 : Nat.cast j * L u ^ 2 ≤ Nat.cast n * fund u s * blur u / 2 → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fund u s * Δ + fund u s * blur u) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q3 : ℝ := Nat.cast u.t
      let q4 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3
      let q5 : ℝ := Nat.cast (r u)
      let q6 := Real.log q5
      have q7 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
      have q17 := fun (q8 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q9 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q8 :); have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 30715692 _))) q9 :); have q16 := (fun (q10 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q14 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q10 :); have q15 := (HeckeWeil.Money.stepTT _ _ _ q11 (HeckeWeil.Money.stepTT _ _ _ q12 q14) :);
        (HeckeWeil.Money.crash _ q15 :) :); (HeckeWeil.Money.refuteLt _ _ q16 :)
      have q18 := HeckeWeil.Money.protectCut _ q17 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
      have q19 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 2) HeckeWeil.Money.DB.onePos q18
      have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q22 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q21
      have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q23
      have q25 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q24) (HeckeWeil.Money.NormLemma.rr q3)
      have q26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q25 (t_big u))
      let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3)
      have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q28) _ (HeckeWeil.Money.payLeaf 0 1 q4)
      have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q31
      have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4) _ (HeckeWeil.Money.payLeaf 1 1 q28)
      have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q33
      have q39 := fun (q27 : q28 = q4) (q29 : q28 ≤ q6) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q27) :); have q38 := (fun (q30 : q6 < q4) => have q36 := (HeckeWeil.Money.stepLT _ _ _
        (@HeckeWeil.Money.payLe 1 _ _ _ q28 q6 q34 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q6 q4 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
        (@HeckeWeil.Money.payLeaf 1 1 q6)) q32 q30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :); (HeckeWeil.Money.refuteLt _ _ q38 :)
      have q40 := HeckeWeil.Money.NormLemma.ticomm q3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q42 := HeckeWeil.Money.DB.rpPos _ q3 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q3)
      have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q43
      have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q44
      have q46 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q45
      have q47 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q46 (r_eq u))
      have q48 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) (HeckeWeil.Money.DB.logPosLe _ _ q42 q47)
      have q49 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q4) _ _ _ (HeckeWeil.Money.Bridge.right q6) (HeckeWeil.Money.DB.mulPP _ _ q19 q26) q48
      let q51 := HeckeWeil.Money.NormLemma.qp 99 0 * q6
      have q55 := fun (q50 : q51 ≤ 0) => have q54 := (fun (q52 : 0 < q6) => have q53 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q6) q52 :); (HeckeWeil.Money.absurdLt _ _ q53 q50 :) :);
        (HeckeWeil.Money.refuteLt _ _ q54 :)
      let q57 := HeckeWeil.Money.scale 1 q51
      let q58 := HeckeWeil.Money.scale 100 q6
      let q62 : ℝ := Nat.cast (D u)
      let q63 := q62 ^ 2
      let q64 := q5 ^ 100
      let q65 := q64 ^ 20000000
      let q66 := s * Nat.cast n
      let q67 := q65 * q66
      let q68 := q63⁻¹ * q67
      let q69 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * q68)
      let q70 := Real.log q68
      let q72 := Real.log (Nat.cast j)
      let q74 := Real.log q63⁻¹
      let q75 := Real.log q67
      let q77 := q51 ^ 2
      let q78 := q77 * Nat.cast j
      let q79 := Real.log q78
      let q80 := Real.log q77
      let q82 := Real.log q65
      let q83 := Real.log q66
      let q85 := q64 ^ 88000
      let q86 := q85⁻¹
      let q88 := Real.log (q5 ^ 20000000000)
      let q89 := Real.log q62
      let q94 := Real.log q3
      let q103 := q51 ^ 4
      let q104 := q103 * q66
      let q105 := q86 * q104
      let q106 := HeckeWeil.Money.NormLemma.qp 0 1 * q105
      let q111 := Real.log q64
      let q113 := Real.log q63
      let q116 := Real.log q51
      let q118 := Real.log q103
      let q121 := Real.log q86
      let q122 := Real.log q85
      let q126 := HeckeWeil.Money.scale 819200 q122
      have q127 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeaf 0 16456089600000 q111)
      have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q127
      let q129 := HeckeWeil.Money.scale 32768000000000000 q6
      let q130 := HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + q129
      let q131 := HeckeWeil.Money.scale 311223910400000 q51 + HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      let q132 := q130 + q131
      let q133 := HeckeWeil.Money.scale 819200 q121
      let q134 := Real.log q6
      let q135 := HeckeWeil.Money.scale 1638400 q134
      let q136 := HeckeWeil.Money.scale 3276800 q116 + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q137 := HeckeWeil.Money.scale 819200 q118 + HeckeWeil.Money.scale 819200 q83
      let q138 := HeckeWeil.Money.scale 819200 (Real.log q104)
      let q139 := Real.log q105
      let q140 := HeckeWeil.Money.scale 819200 q139
      let q141 := Real.log q106
      let q142 := HeckeWeil.Money.scale 819200 q141
      let q143 := q138 + (q140 + q142)
      let q144 := q137 + q143
      let q145 := q133 + q135 + q136 + q144
      have q146 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q128)
      let q147 := HeckeWeil.Money.scale 819200 q80
      let q148 := HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q147
      let q149 := HeckeWeil.Money.scale 819200 q72
      let q150 := HeckeWeil.Money.scale 819200 q79 + q149
      let q151 := HeckeWeil.Money.scale 819200 q113
      let q152 := HeckeWeil.Money.scale 819200 q82
      let q153 := HeckeWeil.Money.scale 819200 q75
      let q154 := q152 + q153
      let q155 := HeckeWeil.Money.scale 819200 q74 + q154
      let q156 := q151 + HeckeWeil.Money.scale 1638400 q89 + q155
      let q157 := q148 + q150 + q156
      let q158 := HeckeWeil.Money.scale 819200 q70
      let q159 := HeckeWeil.Money.scale 819200 q69
      let q160 := q158 + q159
      let q161 := Real.log q4
      let q162 := HeckeWeil.Money.scale 1638400 q161
      let q163 := HeckeWeil.Money.scale 1638400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162
      let q164 := q160 + q163
      let q165 := HeckeWeil.Money.scale 1638400 q94
      let q166 := q165 + HeckeWeil.Money.scale 1638400 q88 + (HeckeWeil.Money.scale 1638400 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q167 := q164 + q166
      let q168 := q157 + q167
      let q169 := HeckeWeil.Money.scale 0 q111
      let q170 := HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000
        (Real.log 1) + (q169 + q126)
      have q171 := HeckeWeil.Money.payLeft _ _ _ q170 _ (@HeckeWeil.Money.payLeft 1645608960000000 q130 _ q131 q6 (@HeckeWeil.Money.payRight 1645608960000000 q129 _ _ q6 (@HeckeWeil.Money.payLeaf 32768000000000000 1645608960000000 q6)))
      have q172 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q171)
      let q173 := HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + HeckeWeil.Money.scale 34413608960000000 q6
      let q174 := q173 + q131
      have q175 := HeckeWeil.Money.payScale 16456089600000 100 (q132 + q170 + q145 + q168) (q174 + q170 + q145 + q168) q6 q172
      have q177 := HeckeWeil.Money.payRight _ _ _ q169 _ (HeckeWeil.Money.payLeaf 0 819200 q122)
      have q178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q177
      have q179 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q178)
      let q180 := HeckeWeil.Money.scale 0 q122
      have q181 := HeckeWeil.Money.payLeft _ _ _ q180 _ (HeckeWeil.Money.payLeaf 0 72089600000 q111)
      have q182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q181
      have q183 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q182)
      let q184 := HeckeWeil.Money.scale 72089600000 q111
      have q185 := HeckeWeil.Money.payScale 819200 88000 (q174 + (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1) + (q169 + q180)) + q145 + q168)
        (q174 + (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000
        (Real.log 1) + (q184 + q180)) + q145 + q168) q111 (HeckeWeil.Money.payLeft _ _ _ q168 _ q183)
      have q187 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payLeaf 0 819200 q122)
      have q188 := HeckeWeil.Money.payRight 819200 (q184 + q180) (q184 + q126) (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) q122 q187
      have q189 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q188)
      have q190 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q168 _ q189)
      have q191 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeaf 819200 819200 q121)
      have q192 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q191)
      let q193 := HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000
        (Real.log 1) + (q184 + q126)
      let q194 := q174 + q193
      have q195 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q194 _ q192)
      have q197 := HeckeWeil.Money.payLeft _ _ _ q193 _ (@HeckeWeil.Money.payRight 311223910400000 _ q131 q173 q51 (@HeckeWeil.Money.payLeft 311223910400000 _ _ _ q51 (@HeckeWeil.Money.payLeaf 0 311223910400000 q51)))
      let q198 := HeckeWeil.Money.scale 1638400 q121
      let q199 := q198 + q135
      let q200 := q199 + q136 + q144
      have q201 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q197)
      let q202 := HeckeWeil.Money.scale 0 q51
      let q203 := q202 + HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      let q204 := q173 + q203 + q193 + q200 + q168
      have q205 := HeckeWeil.Money.payScale 311223910400000 1 q204 (q194 + q200 + q168) q51 q201
      have q206 := HeckeWeil.Money.payLeft _ _ _ q193 _ (@HeckeWeil.Money.payLeft 31122391040000000 q173 _ q203 q6 (@HeckeWeil.Money.payRight 31122391040000000 _ _ _ q6 (@HeckeWeil.Money.payLeaf 34413608960000000 31122391040000000 q6)))
      have q207 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q206)
      let q208 := HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + HeckeWeil.Money.scale 65536000000000000 q6 + q203
      let q209 := q208 + q193
      let q210 := q209 + q200 + q168
      have q211 := HeckeWeil.Money.payScale 311223910400000 100 q204 q210 q6 q207
      have q214 := HeckeWeil.Money.payLeft _ _ _ q144 _ (@HeckeWeil.Money.payRight 3276800 _ q136 q199 q116 (@HeckeWeil.Money.payLeft 3276800 _ _ _ q116 (@HeckeWeil.Money.payLeaf 0 3276800 q116)))
      have q215 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q209 _ q214)
      let q216 := q199 + (HeckeWeil.Money.scale 0 q116 + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
      have q217 := HeckeWeil.Money.payScale 819200 4 (q209 + (q216 + q144) + q168) q210 q116 q215
      have q218 := HeckeWeil.Money.payRight _ _ _ q216 _ (@HeckeWeil.Money.payLeft 819200 q137 _ q143 q118 (@HeckeWeil.Money.payLeft 819200 _ _ _ q118 (@HeckeWeil.Money.payLeaf 819200 819200 q118)))
      have q219 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q209 _ q218)
      have q221 := HeckeWeil.Money.payLeft _ _ _ q156 _ (@HeckeWeil.Money.payLeft 819200 _ q148 q150 q80 (@HeckeWeil.Money.payRight 819200 _ q147 _ q80 (@HeckeWeil.Money.payLeaf 0 819200 q80)))
      let q222 := HeckeWeil.Money.scale 1638400 q118
      let q223 := q222 + HeckeWeil.Money.scale 819200 q83 + q143
      let q224 := q209 + (q216 + q223)
      have q225 := HeckeWeil.Money.payRight _ _ _ q224 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q221)
      have q226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1638400 q116)
      have q227 := HeckeWeil.Money.payLeft _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q226)
      let q228 := HeckeWeil.Money.scale 0 q80
      let q229 := HeckeWeil.Money.scale 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q228 + q150
      let q230 := q229 + q156 + q167
      have q231 := HeckeWeil.Money.payLeft _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q209 _ q227)
      let q232 := HeckeWeil.Money.scale 1638400 q116
      let q233 := q199 + (q232 + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) + q223
      let q234 := q209 + q233
      let q235 := q234 + q230
      have q236 := HeckeWeil.Money.payScale 819200 2 (q224 + q230) q235 q116 q231
      have q238 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payLeaf 0 1638400 q89)
      have q239 := HeckeWeil.Money.payRight _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q238)
      have q240 := HeckeWeil.Money.payRight _ _ _ q234 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q239)
      let q241 := HeckeWeil.Money.scale 0 q89
      let q242 := q151 + q241
      let q243 := q242 + q155
      have q244 := HeckeWeil.Money.payScale 819200 2 (q234 + (q229 + q243 + q167)) q235 q89 q240
      have q245 := HeckeWeil.Money.payRight _ _ _ q229 _ (@HeckeWeil.Money.payLeft 819200 q242 _ q155 q113 (@HeckeWeil.Money.payLeft 819200 q151 _ q241 q113 (@HeckeWeil.Money.payLeaf 819200 819200 q113)))
      have q246 := HeckeWeil.Money.payRight _ _ _ q234 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q245)
      have q248 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeaf 0 819200 q74)
      have q249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 q113 + q241) _ q248
      have q250 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q249)
      have q251 := HeckeWeil.Money.payLeft _ _ _ q241 _ (HeckeWeil.Money.payLeaf 819200 819200 q113)
      let q252 := HeckeWeil.Money.scale 0 q74
      have q253 := HeckeWeil.Money.payLeft _ _ _ (q252 + q154) _ q251
      have q254 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q253)
      have q255 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q234 _ q254)
      have q258 := HeckeWeil.Money.payRight _ _ _ q252 _ (@HeckeWeil.Money.payLeft 819200 _ q152 q153 q82 (@HeckeWeil.Money.payLeaf 0 819200 q82))
      have q259 := HeckeWeil.Money.payRight _ _ _ q229 _ (HeckeWeil.Money.payRight _ _ _ q242 _ q258)
      have q260 := HeckeWeil.Money.payRight _ _ _ q234 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q259)
      have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 16384000000000 q184 _ q126 q111 (@HeckeWeil.Money.payLeaf 72089600000 16384000000000 q111))
      have q262 := HeckeWeil.Money.payLeft _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q208 _ q261)
      let q263 := HeckeWeil.Money.scale 0 q82
      let q264 := q242 + (q252 + (q263 + q153))
      let q265 := q229 + q264
      let q266 := q265 + q167
      let q267 := HeckeWeil.Money.scale 16456089600000 q111 + q126
      let q268 := HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000
        (Real.log 1) + q267
      let q269 := q208 + q268 + q233 + q266
      have q270 := HeckeWeil.Money.payScale 819200 20000000 (q234 + q266) q269 q111 (HeckeWeil.Money.payLeft _ _ _ q266 _ q262)
      have q272 := HeckeWeil.Money.payLeft _ _ _ q268 _ (@HeckeWeil.Money.payLeft 32768000000000000 q130 _ q203 q6 (@HeckeWeil.Money.payRight 32768000000000000 q129 _ _ q6 (@HeckeWeil.Money.payLeaf 32768000000000000 32768000000000000 q6)))
      have q273 := HeckeWeil.Money.payLeft _ _ _ q266 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q272)
      let q274 := q130 + q203
      let q275 := q274 + q268 + q233
      have q276 := HeckeWeil.Money.payScale 1638400 20000000000 (q275 + q266) q269 q6 q273
      have q277 := HeckeWeil.Money.payRight _ _ _ q165 _ (HeckeWeil.Money.payLeaf 1638400 1638400 q88)
      have q278 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q277
      have q279 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q278)
      have q281 := HeckeWeil.Money.payLeft _ _ _ q268 _ (@HeckeWeil.Money.payLeft 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q130 q203 _
        (@HeckeWeil.Money.payLeft 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q129 _
        (@HeckeWeil.Money.payLeaf 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
      let q282 := HeckeWeil.Money.scale 3276800 q88
      let q283 := q165 + q282
      let q284 := q265 + (q164 + (q283 + (HeckeWeil.Money.scale 1638400 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
      have q285 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q281)
      let q286 := HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + q129
      let q287 := q286 + q203
      let q288 := q287 + q268 + q233
      let q289 := q288 + q284
      have q290 := HeckeWeil.Money.payScale 1638400 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q289 (q275 + q284) 1 q285
      have q291 := HeckeWeil.Money.payLeft _ _ _ q268 _ (@HeckeWeil.Money.payRight 1638400 q203 _ q286 _ (@HeckeWeil.Money.payRight 1638400 _ _ q202 _ (@HeckeWeil.Money.payLeaf 1638400 1638400 _)))
      have q292 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q291)
      have q293 := HeckeWeil.Money.payScale 1638400 1 q289 (q286 + (q202 + HeckeWeil.Money.scale 3276800
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q268 + q233 + q284)
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q292
      have q295 := HeckeWeil.Money.payLeaf 1638400 1638400 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q295
      have q297 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q283 _ q296)
      have q298 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payRight _ _ _ q265 _ q297)
      have q301 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log 1)
      have q302 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q301
      have q303 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q302)
      let q304 := q164 + (q283 + (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
      let q305 := q265 + q304
      have q306 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q303)
      have q308 := HeckeWeil.Money.payLeaf 7372800 819200 (Real.log 1)
      have q309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041389774400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q308
      have q310 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q309)
      have q311 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q310)
      have q312 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log 1)) _ q312
      have q314 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q313)
      have q315 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q314)
      have q316 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q311 (HeckeWeil.Money.payNeg _ _ _ _ q315)
      have q317 := HeckeWeil.Money.payLeaf 819200 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      have q318 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q317)
      have q319 := HeckeWeil.Money.payLeft _ _ _ q304 _ (HeckeWeil.Money.payLeft _ _ _ q264 _ q318)
      let q320 := q287 + (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041389774400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7372800
        (Real.log 1) + q267)
      let q321 := q320 + q233
      have q323 := HeckeWeil.Money.payLeaf 0 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have q324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q323
      have q325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q324
      have q326 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q283 _ q325)
      let q327 := HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q228
      let q328 := q327 + q150
      let q329 := q328 + q264
      have q330 := HeckeWeil.Money.payRight _ _ _ q321 _ (HeckeWeil.Money.payRight _ _ _ q329 _ q326)
      let q331 := q329 + (q164 + (q283 + (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
      have q332 := HeckeWeil.Money.payScale 1638400 1 (q321 + q331) (q321 + (q329 + (q164 + (q283 + (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q330
      have q333 := HeckeWeil.Money.payLeaf 0 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
      have q334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q333
      have q335 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q334
      have q336 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q283 _ q335)
      have q337 := HeckeWeil.Money.payRight _ _ _ q321 _ (HeckeWeil.Money.payRight _ _ _ q329 _ q336)
      have q338 := HeckeWeil.Money.payLeaf 1638400 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      have q339 := HeckeWeil.Money.payRight _ _ _ q199 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q338)
      have q340 := HeckeWeil.Money.payRight _ _ _ q320 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q339)
      have q342 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041386497600 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q343 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5734400 (Real.log 1)) _ q342
      have q344 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q343)
      let q345 := q232 + HeckeWeil.Money.scale 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q346 := q199 + q345
      let q347 := q346 + q223
      have q348 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q344)
      let q349 := q287 + (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041386497600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 5734400
        (Real.log 1) + q267)
      let q350 := q349 + q347
      have q351 := HeckeWeil.Money.payScale 1638400 2 (q350 + q331) (q287 + (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041389774400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 5734400 (Real.log 1) + q267) + q347 + q331) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q348
      have q352 := HeckeWeil.Money.payLeaf 5734400 1638400 (Real.log 1)
      have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041389774400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q352
      have q354 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q353)
      have q355 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q354)
      have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q333
      have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q356
      have q358 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q283 _ q357)
      have q359 := HeckeWeil.Money.payRight _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q329 _ q358)
      have q361 := HeckeWeil.Money.payRight _ _ _ q263 _ (HeckeWeil.Money.payLeaf 0 819200 q75)
      have q362 := HeckeWeil.Money.payRight _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q252 _ q361)
      let q363 := q283 + (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q364 := q164 + q363
      have q365 := HeckeWeil.Money.payLeft _ _ _ q364 _ (HeckeWeil.Money.payRight _ _ _ q328 _ q362)
      let q366 := HeckeWeil.Money.scale 0 q75
      have q367 := HeckeWeil.Money.payLeft _ _ _ q366 _ (HeckeWeil.Money.payLeaf 0 819200 q82)
      have q368 := HeckeWeil.Money.payRight _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q252 _ q367)
      have q369 := HeckeWeil.Money.payLeft _ _ _ q364 _ (HeckeWeil.Money.payRight _ _ _ q328 _ q368)
      have q370 := HeckeWeil.Money.payRight _ _ _ q346 _ (@HeckeWeil.Money.payLeft 819200 _ _ q143 q83 (@HeckeWeil.Money.payRight 819200 _ _ q222 q83 (@HeckeWeil.Money.payLeaf 819200 819200 q83)))
      let q371 := q242 + (q252 + (q152 + q366))
      have q372 := HeckeWeil.Money.payLeft _ _ _ (q328 + q371 + q364) _ (HeckeWeil.Money.payRight _ _ _ q349 _ q370)
      have q373 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q350 _ q369) q372
      have q378 := HeckeWeil.Money.payLeft _ _ _ q149 _ (HeckeWeil.Money.payLeaf 0 819200 q79)
      have q379 := HeckeWeil.Money.payLeft _ _ _ q371 _ (HeckeWeil.Money.payRight _ _ _ q327 _ q378)
      let q380 := q222 + HeckeWeil.Money.scale 1638400 q83 + q143
      let q381 := q346 + q380
      let q382 := q349 + q381
      have q383 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q379)
      have q384 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 819200 q80)
      let q385 := HeckeWeil.Money.scale 0 q79
      let q386 := q385 + q149
      have q387 := HeckeWeil.Money.payLeft _ _ _ q371 _ (HeckeWeil.Money.payLeft _ _ _ q386 _ q384)
      have q388 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q387)
      have q389 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payLeaf 819200 819200 q72)
      let q390 := HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q147
      have q391 := HeckeWeil.Money.payLeft _ _ _ q371 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q389)
      have q392 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q391)
      have q394 := HeckeWeil.Money.payLeft _ _ _ q363 _ (@HeckeWeil.Money.payLeft 819200 _ q160 q163 q70 (@HeckeWeil.Money.payLeft 819200 _ q158 q159 q70 (@HeckeWeil.Money.payLeaf 0 819200 q70)))
      let q395 := q385 + HeckeWeil.Money.scale 1638400 q72
      let q396 := q390 + q395
      have q397 := HeckeWeil.Money.payRight _ _ _ (q396 + q371) _ q394
      let q398 := HeckeWeil.Money.scale 0 q70
      let q399 := q398 + q159 + q163 + q363
      have q400 := HeckeWeil.Money.payLeft _ _ _ q399 _ (@HeckeWeil.Money.payRight 819200 q371 _ q396 q74 (@HeckeWeil.Money.payRight 819200 _ _ q242 q74 (@HeckeWeil.Money.payLeft 819200 q252 _ _ q74 (HeckeWeil.Money.payLeaf 0 819200 q74))))
      have q401 := HeckeWeil.Money.payRight _ _ _ q396 _ (@HeckeWeil.Money.payRight 819200 _ q155 q242 q75 (@HeckeWeil.Money.payRight 819200 _ q154 _ q75 (@HeckeWeil.Money.payRight 819200 q366 q153 q152 q75
        (HeckeWeil.Money.payLeaf 0 819200 q75))))
      have q402 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q399 _ q401)
      have q403 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q382 _ q400) q402
      have q405 := HeckeWeil.Money.payLeft _ _ _ q363 _ (@HeckeWeil.Money.payLeft 819200 _ _ q163 q69 (@HeckeWeil.Money.payRight 819200 _ q159 q398 q69 (@HeckeWeil.Money.payLeaf 0 819200 q69)))
      let q406 := q396 + q243
      have q407 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q406 _ q405)
      have q408 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041386497600 819200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5734400 (Real.log 1)) _ q408
      have q410 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q409)
      let q411 := HeckeWeil.Money.scale 0 q69
      have q412 := HeckeWeil.Money.payLeft _ _ _ (q406 + (q398 + q411 + q163 + q363)) _ (HeckeWeil.Money.payLeft _ _ _ q381 _ q410)
      have q413 := HeckeWeil.Money.payLeft _ _ _ q363 _ (@HeckeWeil.Money.payLeft 819200 _ _ q163 q70 (@HeckeWeil.Money.payLeft 819200 q398 q158 q411 q70 (@HeckeWeil.Money.payLeaf 0 819200 q70)))
      let q414 := HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 5734400
        (Real.log 1) + q267
      let q415 := q287 + q414
      have q416 := HeckeWeil.Money.payRight _ _ _ (q415 + q381) _ (HeckeWeil.Money.payRight _ _ _ q406 _ q413)
      let q418 := q198 + HeckeWeil.Money.scale 0 q134
      have q419 := HeckeWeil.Money.payRight _ _ _ q418 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q338)
      have q420 := HeckeWeil.Money.payRight _ _ _ q415 _ (HeckeWeil.Money.payLeft _ _ _ q380 _ q419)
      let q421 := q158 + q411
      let q422 := q421 + q163
      let q423 := q422 + q363
      let q424 := q406 + q423
      have q425 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payLeaf 0 1638400 q134)
      have q426 := HeckeWeil.Money.payLeft 1638400 (q418 + q345) q346 q380 q134 (HeckeWeil.Money.payLeft _ _ _ q345 _ q425)
      have q427 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q415 _ q426)
      have q428 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q424 _ q420) q427
      have q429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 1638400 1638400 q116)
      have q430 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q429)
      have q431 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q415 _ q430)
      let q434 := q418 + q136
      have q435 := HeckeWeil.Money.payRight _ _ _ q434 _ (@HeckeWeil.Money.payLeft 819200 q137 _ q143 q118 (@HeckeWeil.Money.payLeft 819200 _ q222 _ q118 (@HeckeWeil.Money.payLeaf 819200 819200 q118)))
      have q436 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q415 _ q435)
      have q437 := HeckeWeil.Money.payRight _ _ _ q434 _ (@HeckeWeil.Money.payLeft 819200 _ _ q143 q83 (@HeckeWeil.Money.payRight 819200 _ _ q222 q83 (@HeckeWeil.Money.payLeaf 819200 819200 q83)))
      have q438 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q415 _ q437)
      have q439 := HeckeWeil.Money.payRight _ _ _ q434 _ (@HeckeWeil.Money.payRight 819200 q143 _ q137 _ (@HeckeWeil.Money.payLeft 819200 q138 _ _ _ (@HeckeWeil.Money.payLeaf 819200 819200 _)))
      have q440 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q415 _ q439)
      have q444 := HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payLeft 819200 _ q434 q144 q121 (@HeckeWeil.Money.payLeft 819200 _ q418 q136 q121 (@HeckeWeil.Money.payLeft 819200 q133 q198 _ q121
        (HeckeWeil.Money.payLeaf 819200 819200 q121))))
      have q445 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q424 _ q444) q440
      have q446 := HeckeWeil.Money.payLeft 819200 q140 (HeckeWeil.Money.scale 1638400 q139) q142 q139 (HeckeWeil.Money.payLeaf 819200 819200 q139)
      have q447 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q446)
      let q448 := q133 + HeckeWeil.Money.scale 0 q134 + q136
      have q449 := HeckeWeil.Money.payRight _ _ _ q415 _ (HeckeWeil.Money.payRight _ _ _ q448 _ q447)
      have q451 := HeckeWeil.Money.payLeft _ _ _ q423 _ (@HeckeWeil.Money.payLeft 819200 _ q396 q243 _ (@HeckeWeil.Money.payLeft 819200 q148 q390 q395 _ (@HeckeWeil.Money.payLeft 819200 _ _ q147 _ q317)))
      let q452 := q448 + q144
      have q453 := HeckeWeil.Money.payRight _ _ _ (q415 + q452) _ q451
      have q454 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q453 (HeckeWeil.Money.payLeft _ _ _ q424 _ q449)
      have q455 := HeckeWeil.Money.payRight _ _ _ q137 _ (@HeckeWeil.Money.payRight 819200 _ _ q138 q141 (@HeckeWeil.Money.payRight 819200 q142 _ q140 q141 (@HeckeWeil.Money.payLeaf 819200 819200 q141)))
      have q456 := HeckeWeil.Money.payRight _ _ _ q415 _ (HeckeWeil.Money.payRight _ _ _ q448 _ q455)
      let q457 := q148 + q395
      let q458 := q457 + q243
      have q459 := HeckeWeil.Money.payLeft _ _ _ (q458 + q423) _ q456
      let q462 := HeckeWeil.Money.scale 0 q94 + q282
      let q463 := q462 + (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
      have q464 := HeckeWeil.Money.payLeft _ _ _ q463 _ (@HeckeWeil.Money.payRight 1638400 _ q163 q421 _ (@HeckeWeil.Money.payLeft 1638400 _ _ q162 _ (@HeckeWeil.Money.payLeaf 0 1638400 _)))
      let q465 := q448 + (q137 + (q138 + (q140 + HeckeWeil.Money.scale 1638400 q141)))
      let q466 := q415 + q465
      have q467 := HeckeWeil.Money.payRight _ _ _ q466 _ (HeckeWeil.Money.payRight _ _ _ q458 _ q464)
      have q468 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeaf 0 1638400 q94)
      have q469 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q468
      have q470 := HeckeWeil.Money.payRight _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q469)
      have q471 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q467 (HeckeWeil.Money.payRight _ _ _ q466 _ q470)
      have q472 := HeckeWeil.Money.payRight 1638400 q162 (HeckeWeil.Money.scale 3276800 q161) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q161 (HeckeWeil.Money.payLeaf 1638400 1638400 q161)
      have q473 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q472)
      have q474 := HeckeWeil.Money.payRight _ _ _ q466 _ (HeckeWeil.Money.payRight _ _ _ q458 _ q473)
      have q477 := HeckeWeil.Money.payLeft _ _ _ q414 _ (@HeckeWeil.Money.payLeft 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 _ q286 q203 _
        (@HeckeWeil.Money.payLeft 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 _ _ q129 _
        (@HeckeWeil.Money.payLeaf 0 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 _)))
      let q478 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 3276800 q161
      let q479 := q421 + q478
      let q480 := q458 + (q479 + q463)
      have q481 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q477)
      let q482 := HeckeWeil.Money.scale 0 1 + q129 + q203
      let q483 := q482 + q414 + q465 + q480
      have q484 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004138404 6931 q483 (q466 + q480) 1 q481
      have q485 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q486 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5734400 (Real.log 1)) _ q485
      have q487 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q486)
      have q488 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q487)
      let q489 := q482 + (HeckeWeil.Money.scale 327680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082771356800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 5734400
        (Real.log 1) + q267) + q465 + q480
      have q490 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004138404 10000 q483 q489 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q488
      have q494 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041393286800 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041378070000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q495 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5734400 (Real.log 1)) _ q494
      have q496 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q495)
      have q497 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q496)
      let q498 := HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041393286800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 5734400
        (Real.log 1) + q267
      let q499 := q482 + q498 + q465 + q480
      have q500 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004137807 10000 q499 q489 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q497
      have q501 := HeckeWeil.Money.payLeft _ _ _ q498 _ (@HeckeWeil.Money.payLeft 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 _ q130 q203 _
        (@HeckeWeil.Money.payLeft 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 _ _ q129 _
        (@HeckeWeil.Money.payLeaf 0 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 _)))
      have q502 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q501)
      let q503 := q274 + q498 + q465 + q480
      have q504 := HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004137807 6932 q499 q503 1 q502
      have q505 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 7608400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q506 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5734400 (Real.log 1)) _ q505
      have q507 := HeckeWeil.Money.payRight _ _ _ q274 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q506)
      have q508 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q507)
      let q509 := HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 5734400
        (Real.log 1) + q267
      let q510 := q274 + q509 + q465
      let q511 := q510 + q480
      have q512 := HeckeWeil.Money.payScale 400 19021 q511 q503 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q508
      have q513 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q323
      have q514 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q513
      have q515 := HeckeWeil.Money.payRight _ _ _ q479 _ (HeckeWeil.Money.payRight _ _ _ q462 _ q514)
      have q516 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payRight _ _ _ q458 _ q515)
      have q517 := HeckeWeil.Money.payScale 400 4096 q511 (q510 + (q458 + (q479 + (q462 + (HeckeWeil.Money.scale 3276800 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q516
      have q519 := HeckeWeil.Money.payRight _ _ _ q510 _ (@HeckeWeil.Money.payRight 1638400 _ _ q458 _ (@HeckeWeil.Money.payRight 1638400 _ _ q479 _ (@HeckeWeil.Money.payRight 1638400 _ _ q462 _ q296)))
      have q520 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q468
      have q521 := HeckeWeil.Money.payRight _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q479 _ q520)
      let q525 := q479 + q166
      have q526 := HeckeWeil.Money.payLeft _ _ _ q525 _ (@HeckeWeil.Money.payLeft 819200 _ q457 q156 q72 (@HeckeWeil.Money.payRight 819200 q386 q395 q148 q72 q389))
      have q527 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payLeaf 0 819200 q69)
      have q528 := HeckeWeil.Money.payLeft _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q527)
      let q529 := q148 + q386 + q156
      have q530 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payRight _ _ _ q529 _ q528)
      have q532 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
        (HeckeWeil.Money.payLeaf 0 311223910400000 q51)
      have q533 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q532)
      let q534 := q160 + q478 + q166
      have q535 := HeckeWeil.Money.payLeft _ _ _ (q529 + q534) _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q533)
      have q537 := HeckeWeil.Money.payLeft _ _ _ q534 _ (@HeckeWeil.Money.payLeft 819200 _ _ q156 q79 (@HeckeWeil.Money.payRight 819200 q386 q150 q148 q79 q378))
      let q538 := q132 + q509
      let q539 := q538 + q452
      have q541 := HeckeWeil.Money.payRight _ _ _ q539 _ (@HeckeWeil.Money.payRight 1638400 _ q534 q157 q161 (@HeckeWeil.Money.payLeft 1638400 _ _ q166 q161 (@HeckeWeil.Money.payRight 1638400 _ q478 q160 q161 q472)))
      have q542 := HeckeWeil.Money.payRight _ _ _ q538 _ (@HeckeWeil.Money.payLeft 1638400 q448 _ q144 q134 (@HeckeWeil.Money.payLeft 1638400 _ _ q136 q134 (@HeckeWeil.Money.payRight 1638400 _ q135 q133 q134
        (HeckeWeil.Money.payLeaf 0 1638400 q134))))
      let q543 := q157 + (q160 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162) + q166)
      have q545 := HeckeWeil.Money.payLeaf 4096000 1638400 (Real.log 1)
      have q546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q545
      have q547 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q546)
      have q548 := HeckeWeil.Money.payLeft _ _ _ q543 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q547)
      have q549 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 3276800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q550 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q549
      have q551 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q550)
      have q552 := HeckeWeil.Money.payLeft _ _ _ q543 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q551)
      let q553 := q132 + q268 + q145
      have q554 := HeckeWeil.Money.payScale 1638400 2 (q132 + (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1) + q267) + q145 + q543) (q553 + q543) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q552
      have q555 := HeckeWeil.Money.payLeft _ _ _ q166 _ (@HeckeWeil.Money.payRight 1638400 _ q163 q160 _ (@HeckeWeil.Money.payLeft 1638400 _ _ q162 _ (@HeckeWeil.Money.payLeaf 0 1638400 _)))
      have q556 := HeckeWeil.Money.payRight _ _ _ q553 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q555)
      have q563 := fun (q56 : q57 = q58 → q28 = q4 → 0 < q51 → q6 ≤ q28 → 0 < q4) (q59 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
        (q60 : q4 ≤ q6) (q61 : q69 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q70) (q71 : q72 ≤ q69) (q73 : q70 = q74 + q75) (q76 : q79 = q80 + q72) (q81 : q75 = q82 + q83) (q84 : 0 < q86) (q87 : q88 ≤ q89) (q90 : q6 ≤ q28)
        (q91 : q28 = q4) (q92 : 0 < q66) (q93 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q94)
        (q95 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q96 : Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q97 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q98 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q99 : HeckeWeil.Money.scale 10000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q100 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q101 : Real.log 1 = 0)
        (q102 : q106 < q78) (q107 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q108 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (q109 : q88 = HeckeWeil.Money.scale 20000000000 q6) (q110 : q82 = HeckeWeil.Money.scale 20000000 q111) (q112 : q74 = -q113) (q114 : q113 = HeckeWeil.Money.scale 2 q89) (q115 : q80 = HeckeWeil.Money.scale 2 q116)
        (q117 : q118 = HeckeWeil.Money.scale 4 q116) (q119 : q57 = q58) (q120 : q121 = -q122) (q123 : q122 = HeckeWeil.Money.scale 88000 q111) (q124 : q111 = q58) => have q176 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q168 _ q146) q175 (HeckeWeil.Money.weakenEq _ _ q124) :); have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q168 _ q179) q185 (@HeckeWeil.Money.weakenEq q122 _ q123) :);
        have q196 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q190 q195 (@HeckeWeil.Money.flipEq q121 _ q120) :); have q212 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q205 q211 (HeckeWeil.Money.weakenEq _ _ q119) :);
        have q213 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q176 q186) (HeckeWeil.Money.stepLL _ _ _ q196 q212) :); have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q217 q219 (@HeckeWeil.Money.flipEq q118 _ q117) :);
        have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q225 q236 (@HeckeWeil.Money.weakenEq q80 _ q115) :); have q247 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q246 (HeckeWeil.Money.flipEq _ _ q114) :);
        have q256 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q234 _ q250) q255 (HeckeWeil.Money.weakenEq _ _ q112) :); have q257 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q220 q237)
        (HeckeWeil.Money.stepLL _ _ _ q247 q256) :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q270 (@HeckeWeil.Money.weakenEq q82 _ q110) :); have q280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q276
        (HeckeWeil.Money.payRight _ _ _ q275 _ q279) (HeckeWeil.Money.flipEq _ _ q109) :); have q294 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q290 q293 (@HeckeWeil.Money.flipEq _ _ q108) :);
        have q299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q292 q298 (@HeckeWeil.Money.flipEq _ _ q107) :); have q300 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q271 q280) (HeckeWeil.Money.stepLL _ _ _ q294 q299) :);
        have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4096000 _) q306 (HeckeWeil.Money.flipEq _ _ q101) :); have q322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q316 (HeckeWeil.Money.payRight _ _ _ q321 _ q319)
        (@HeckeWeil.Money.flipEq _ _ q98) :); have q341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q332 q337) (HeckeWeil.Money.payLeft _ _ _ q331 _ q340) (@HeckeWeil.Money.flipEq _ _ q97) :);
        have q360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q351 q355) q359 (@HeckeWeil.Money.flipEq _ _ q96) :); have q374 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q350 _ q365) q373 (@HeckeWeil.Money.weakenEq q75 _ q81) :); have q375 := (HeckeWeil.Money.stepLL _ _ _ q341 (HeckeWeil.Money.stepLL _ _ _ q360 q374) :); have q376 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q307 q322) q375 :); have q377 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q213 q257) (HeckeWeil.Money.stepLL _ _ _ q300 q376) :); have q393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q383
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q388 q392) (@HeckeWeil.Money.weakenEq q79 _ q76) :); have q404 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q382 _ q397) q403 (@HeckeWeil.Money.weakenEq q70 _ q73) :);
        have q417 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q407 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q412 q416) (@HeckeWeil.Money.weakenEq q69 _ q61) :); have q518 := (HeckeWeil.Money.stepTL _ _ _
        (HeckeWeil.Money.payLt _ _ _ _ _ _ q500 q504 q99) (HeckeWeil.Money.payLe _ _ _ _ _ _ q512 q517 q95) :); have q522 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q519 (HeckeWeil.Money.payRight _ _ _ q510 _ q521) q93 :);
        have q523 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1638400 _ _ q510 q88 (@HeckeWeil.Money.payRight 1638400 _ _ q458 q88 (@HeckeWeil.Money.payRight 1638400 q166 _ q479 q88 q278)))
        (@HeckeWeil.Money.payRight 1638400 _ _ q510 q89 (@HeckeWeil.Money.payLeft 1638400 q458 _ _ q89 (@HeckeWeil.Money.payRight 1638400 q243 q156 q457 q89 (HeckeWeil.Money.payLeft _ _ _ q155 _ q238)))) q87 :);
        have q524 := (HeckeWeil.Money.stepTL _ _ _ q518 (HeckeWeil.Money.stepLL _ _ _ q522 q523) :); have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q510 _ q526) q530 q71 :);
        have q557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q548 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q554 q556) q59 :); have q562 := (fun (q125 : 0 < q51) => have q432 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q428 q431
        (@HeckeWeil.Money.flipEq q116 _ (@HeckeWeil.Money.DB.mulLogP _ q6 q125)) :); have q433 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q393 q404) (HeckeWeil.Money.stepLL _ _ _ q417 q432) :);
        have q441 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 4 q125) q92 :); have q442 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q441) :); have q443 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q436 q438) q440 q442 :); have q450 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q445 (HeckeWeil.Money.payLeft _ _ _ q424 _ q449) (@HeckeWeil.Money.flipEq q139 _ (@HeckeWeil.Money.DB.mulLogP q86 q104
        (@HeckeWeil.Money.DB.mulPP q86 q104 q84 q441))) :); have q460 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 1 q105) (HeckeWeil.Money.DB.mulPP _ _ q84 q441) :); have q461 := (HeckeWeil.Money.flipEq _ _
        (HeckeWeil.Money.DB.mulLogP _ _ q460) :); have q475 := (HeckeWeil.Money.DB.mulLogP _ _ (q56 q119 q91 q125 q90) :); have q476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q471 q474 (HeckeWeil.Money.flipEq _ _ q475) :);
        have q491 := (HeckeWeil.Money.stepLT _ _ _ q476 (HeckeWeil.Money.payLt _ _ _ _ _ _ q484 q490 q100) :); have q492 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q454 q459 q461) q491 :);
        have q493 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q443 q450) q492 :); have q536 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 311223910400000 _) q535 q125 :);
        have q540 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 819200 _ _ _ q141 (@HeckeWeil.Money.payRight 819200 q452 q465 _ q141 (HeckeWeil.Money.payRight _ _ _ q448 _ q455)))
        (HeckeWeil.Money.payRight _ _ _ q539 _ q537) (HeckeWeil.Money.DB.logPosLt _ _ q460 q102) :); have q544 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q541 (HeckeWeil.Money.payLeft _ _ _ q543 _ q542) (@HeckeWeil.Money.Bridge.cmpLe _ q4 q161
        (HeckeWeil.Money.Bridge.right q4) _ q6 q134 (HeckeWeil.Money.Bridge.right q6) (q56 q119 q91 q125 q90) q60) :); have q558 := (HeckeWeil.Money.stepTL _ _ _ q540 (HeckeWeil.Money.stepLL _ _ _ q544 q557) :);
        have q559 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q531 q536) q558 :); have q560 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q433 q493) (HeckeWeil.Money.stepTT _ _ _ q524 q559) :);
        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q377 q560) :) :); (HeckeWeil.Money.refuteLt _ _ q562 :)
      let q569 := HeckeWeil.Money.scale 100 q4
      let q570 := q569 + HeckeWeil.Money.scale 100 q28
      let q571 := q58 + q202 + q570
      have q572 := HeckeWeil.Money.payScale 1 1 q571 (q58 + q57 + q570) q51 (@HeckeWeil.Money.payLeft 1 _ _ _ q51 (@HeckeWeil.Money.payRight 1 q202 q57 q58 q51 (@HeckeWeil.Money.payLeaf 0 1 q51)))
      let q573 := HeckeWeil.Money.scale 200 q6 + q202
      have q574 := HeckeWeil.Money.payScale 1 100 q571 (q573 + q570) q6 (@HeckeWeil.Money.payLeft 100 _ _ q570 q6 (@HeckeWeil.Money.payLeft 100 q58 _ q202 q6 (@HeckeWeil.Money.payLeaf 100 100 q6)))
      have q576 := HeckeWeil.Money.payRight _ _ _ q569 _ (HeckeWeil.Money.payLeaf 0 100 q28)
      let q577 := HeckeWeil.Money.scale 0 q28
      have q578 := HeckeWeil.Money.payLeft _ _ _ q577 _ (HeckeWeil.Money.payLeaf 100 100 q4)
      let q580 := HeckeWeil.Money.scale 200 q4 + q577
      have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6) _ (HeckeWeil.Money.payLeaf 0 1 q51)
      have q587 := fun (q564 : q57 = q58) (q565 : q28 = q4) (q566 : 0 < q51) (q567 : q6 ≤ q28) => have q575 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q572 q574 (HeckeWeil.Money.weakenEq _ _ q564) :);
        have q579 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q573 _ q576) (HeckeWeil.Money.payRight _ _ _ q573 _ q578) (HeckeWeil.Money.weakenEq _ _ q565) :); have q582 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payZero 1 (q573 + q580)) (HeckeWeil.Money.payLeft _ _ _ q580 _ q581) q566 :); have q583 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q6 (@HeckeWeil.Money.payLeft 100 q58 _ q57 q6
        (@HeckeWeil.Money.payLeaf 100 100 q6))) (@HeckeWeil.Money.payRight 100 _ q570 _ q28 q576) q567 :); have q586 := (fun (q568 : q4 ≤ 0) => have q584 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q4 _
        (@HeckeWeil.Money.payRight 100 _ q580 _ q4 q578) (@HeckeWeil.Money.payZero 100 _) q568) q583 :); have q585 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q575 q579) (HeckeWeil.Money.stepTL _ _ _ q582 q584) :);
        (HeckeWeil.Money.crash _ q585 :) :); (HeckeWeil.Money.refuteLe _ _ q586 :)
      have q588 := HeckeWeil.Money.DB.evenPos _ 20000000000 (HeckeWeil.Money.stepTL _ _ _ q42 q47)
      have q589 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
      have q590 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q589
      have q591 := HeckeWeil.Money.NormLemma.tr _ _ _ q590 (HeckeWeil.Money.NormLemma.rpnat q5 19999999999)
      have q592 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100) * B))) _ (HeckeWeil.Money.Translate.rpowN (X u) (100 * B)) q591
      have q593 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q62) q592
      have q594 := HeckeWeil.Money.Translate.yes _ _ q593 (D_real u)
      have q595 := HeckeWeil.Money.stepTL _ _ _ q588 (HeckeWeil.Money.flipEq _ _ q594)
      have q596 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q63) (HeckeWeil.Money.DB.evenPos _ 2 q595)
      have q597 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q42 q47)
      have q598 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 20000000 q597) (HeckeWeil.Money.DB.mulPP _ _ hs hn)
      have q599 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q68) (HeckeWeil.Money.DB.mulPP _ _ q596 q598)
      have q605 := fun (q600 : 0 < q78) (q601 : 0 ≤ q77) => have q604 := (fun (q602 : @LE.le ℝ _ (Nat.cast j) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q601 q602) q600 :); (HeckeWeil.Money.refuteLe _ _ q604 :)
      have q606 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q85) (HeckeWeil.Money.DB.evenNN q64 44000)
      have q607 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n))
      have q608 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ hs) q607
      have q609 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q51 2) q608
      have q610 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 1 q105) (HeckeWeil.Money.DB.mulNN _ _ q606 q609)
      have q611 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 99)
      have q612 := HeckeWeil.Money.NormLemma.ticomm q6 (HeckeWeil.Money.NormLemma.qp 99 0)
      have q613 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q611 q612) (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q614 := HeckeWeil.Money.NormLemma.tr _ _ _ q613 (HeckeWeil.Money.NormLemma.rpnat q51 1)
      have q615 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q6 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) q614
      have q616 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q615
      have q617 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) q77
      have q618 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q6 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) (@HeckeWeil.Money.NormLemma.tr _ _ q103
        (@HeckeWeil.Money.NormLemma.co₂ _ _ q51 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q611 q612) (@HeckeWeil.Money.NormLemma.qp_nat 3)) (@HeckeWeil.Money.NormLemma.rpnat q51 3))
      have q619 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q618
      have q620 := HeckeWeil.Money.NormLemma.tr _ _ _ q619 (HeckeWeil.Money.NormLemma.ticomm s q103)
      have q621 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n)) q620
      have q622 := HeckeWeil.Money.NormLemma.tr _ _ _ q621 (@HeckeWeil.Money.NormLemma.tr _ _ q104 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass q103 s _))
      have q623 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
      have q624 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
      have q625 := HeckeWeil.Money.NormLemma.tr _ _ _ q624 (HeckeWeil.Money.NormLemma.rpnat q5 99)
      have q626 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) q625
      have q627 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q628 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
      have q629 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q627 q628)
      have q630 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q626 q629
      have q631 := HeckeWeil.Money.NormLemma.tr _ _ _ q630 (HeckeWeil.Money.NormLemma.rpnat q64 87999)
      have q632 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 44) * A))) _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q631
      have q633 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q632)
      have q634 := HeckeWeil.Money.NormLemma.tr _ _ _ q633 (HeckeWeil.Money.NormLemma.ti1' q86)
      have q635 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q622 (HeckeWeil.Money.NormLemma.tr _ _ _ q623 q634)
      have q636 := HeckeWeil.Money.NormLemma.tr _ _ _ q635 (HeckeWeil.Money.NormLemma.ticomm q104 q86)
      have q637 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q638 := HeckeWeil.Money.NormLemma.tr _ _ _ q637 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
      have q639 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q636 q638
      have q640 := HeckeWeil.Money.NormLemma.ticomm q105 (HeckeWeil.Money.NormLemma.qp 0 1)
      have q641 := HeckeWeil.Money.Translate.rdiv (Nat.cast n * fund u s * blur u) 2
      have q642 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast n * (s * L u ^ 4) * (1 / P u ^ (44 * A)) * 2⁻¹) _ q641 (HeckeWeil.Money.NormLemma.tr _ _ _ q639 q640)
      have q643 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q616 q617) q642
      have q646 := HeckeWeil.Money.Translate.rdiv (s * P u ^ C) (q62 ^ 2)
      have q647 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 20000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) C) (@HeckeWeil.Money.NormLemma.tr _ _ q65
        (@HeckeWeil.Money.NormLemma.co₂ _ _ q64 _ _ q626 (@HeckeWeil.Money.NormLemma.qp_nat 19999999)) (@HeckeWeil.Money.NormLemma.rpnat q64 19999999))
      have q648 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q647
      have q649 := HeckeWeil.Money.NormLemma.tr _ _ _ q648 (HeckeWeil.Money.NormLemma.ticomm s q65)
      have q650 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q62) (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q651 := HeckeWeil.Money.NormLemma.tr _ _ _ q650 (HeckeWeil.Money.NormLemma.rpnat q62 1)
      have q652 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q62 2) q651
      have q653 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q649 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q652)
      have q654 := HeckeWeil.Money.NormLemma.tr _ _ _ q653 (@HeckeWeil.Money.NormLemma.ticomm _ _)
      have q655 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n)) (HeckeWeil.Money.NormLemma.tr _ _ _ q646 q654)
      have q656 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ q68 (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q67
        (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass q65 s _)))
      have q657 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q655 q656)
      have q658 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q657
      have q660 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q596 q598)
      have q662 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q85) (HeckeWeil.Money.DB.evenPos _ 88000 q597)
      have q663 := HeckeWeil.Money.DB.logPosLe _ _ q588 (HeckeWeil.Money.flipEq _ _ q594)
      have q664 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ q46 (r_eq u))
      have q665 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q42 q47) q664
      have q666 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
      have q667 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have q670 := fun (q1 : ¬Nat.cast j * L u ^ 2 ≤ Nat.cast n * fund u s * blur u / 2) => have q644 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q643 q1) :); have q645 := (HeckeWeil.Money.protectCut _ q605
        (HeckeWeil.Money.stepLT _ _ _ q610 q644) (HeckeWeil.Money.DB.evenNN q51 1) :); have q659 := (HeckeWeil.Money.DB.logPosLe _ _ q645 (HeckeWeil.Money.Translate.yes _ _ q658 hj) :); have q661 := (HeckeWeil.Money.DB.mulLogP _ _
        (HeckeWeil.Money.stepLT _ _ _ q610 q644) :); have q668 := (HeckeWeil.Money.protectCut _ q563 (HeckeWeil.Money.protectCut _ q587) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
        (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 2) HeckeWeil.Money.DB.onePos q18) q48 (HeckeWeil.Money.DB.mulLogP _ _ q599) q659 q660 q661 (HeckeWeil.Money.DB.mulLogP _ _ q598) q662 q663 q665 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41)
        (HeckeWeil.Money.DB.mulPP _ _ hs hn) (@HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q25 (t_big u))) q666 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
        (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q644 (@Real.log_exp _) q667
        (HeckeWeil.Money.DB.powLog q5 20000000000) (HeckeWeil.Money.DB.powLog q64 20000000) (Real.log_inv q63) (HeckeWeil.Money.DB.powLog q62 2) (HeckeWeil.Money.DB.powLog q51 2) (HeckeWeil.Money.DB.powLog q51 4)
        (HeckeWeil.Money.DB.mulScale 99 0 q6) (Real.log_inv q85) (HeckeWeil.Money.DB.powLog q64 88000) (HeckeWeil.Money.DB.powLog q5 100) :); (HeckeWeil.Money.badPair _ _ q49 (HeckeWeil.Money.protectCut _ q55 q668) :)
      exact q0 (Classical.byContradiction q670)); intro hj')
  (suffices q0 : r0 / Nat.cast (rows u) ≤ blur u / 2 → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fund u s * Δ + fund u s * blur u) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 : ℝ := Nat.cast (rows u)
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q4 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
        (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) HeckeWeil.Money.LogConst.lower
      have q5 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
        (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) HeckeWeil.Money.LogConst.upper
      have q6 := HeckeWeil.Money.payLeaf 69320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q6
      let q9 : ℝ := Nat.cast u.t
      let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
      have q15 := fun (q8 : q10 ≤ 0) (q11 : 0 < q9) => have q14 := (fun (q12 : 0 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q12 q11) q8 :);
        (HeckeWeil.Money.refuteLt _ _ q14 :)
      let q17 : ℝ := Nat.cast (r u)
      let q18 := q17 ^ 100
      let q19 := Real.log q18
      let q20 := Real.log q17
      let q21 := q18 ^ 88000
      let q22 := Real.log q21
      let q23 := q21⁻¹
      let q24 := Real.log q23
      let q25 := q2⁻¹
      let q26 := Real.log q25
      let q27 := Real.log q2
      let q28 := Real.log (q18 ^ 90000)
      let q29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
      let q30 := Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0 * q25)
      let q31 := Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) + q26
      let q32 := Real.log (HeckeWeil.Money.NormLemma.qp 0 1 * q23)
      let q33 := Real.log (HeckeWeil.Money.NormLemma.qp 0 1) + q24
      let q34 := HeckeWeil.Money.scale 2048 q10
      let q42 := Real.log q9
      have q56 := HeckeWeil.Money.payLeaf 0 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q20
      let q57 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q22
      let q58 := HeckeWeil.Money.scale 1955250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001490917230000 q19
      have q59 := HeckeWeil.Money.payRight _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q56)
      let q60 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q24
      let q61 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q32
      let q62 := q61 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      let q63 := q60 + q62
      let q64 := HeckeWeil.Money.scale 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q10
      let q65 := q64 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log 1)
      let q66 := HeckeWeil.Money.scale 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001216581597 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q65
      let q67 := HeckeWeil.Money.scale 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q66
      have q68 := HeckeWeil.Money.payRight _ _ _ q67 _ (HeckeWeil.Money.payLeft _ _ _ q63 _ q59)
      let q69 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q26
      let q70 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q27
      let q71 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q30
      let q72 := q70 + q71
      let q73 := HeckeWeil.Money.scale 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q29
      let q74 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q28 + q73)
      let q75 := q69 + q72 + q74
      let q76 := Real.log q10
      let q77 := HeckeWeil.Money.scale 110598327 q76
      let q78 := HeckeWeil.Money.scale 110598327 q42
      let q79 := q77 + q78
      let q80 := HeckeWeil.Money.scale 110598327 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q79
      let q81 := q80 + (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0))))
      let q82 := q75 + q81
      let q83 := HeckeWeil.Money.scale 0 q20
      let q84 := q83 + q57
      let q85 := q58 + q84
      let q86 := q58 + (HeckeWeil.Money.scale 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q20 + q57)
      let q87 := q86 + q63
      let q88 := q67 + q87
      have q89 := HeckeWeil.Money.payScale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494000 100 (q67 + (q85 + q63) + q82) (q88 + q82) q20
        (HeckeWeil.Money.payLeft _ _ _ q82 _ q68)
      have q90 := HeckeWeil.Money.payRight _ _ _ q67 _ (@HeckeWeil.Money.payLeft 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494000 q85 _ q63 q19
        (@HeckeWeil.Money.payLeft 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494000 q58 _ q84 q19
        (@HeckeWeil.Money.payLeaf 1955250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001490917230000 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494000 q19)))
      let q92 := HeckeWeil.Money.scale 1998700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001524048724000 q19
      have q93 := HeckeWeil.Money.payRight _ _ _ q92 _ (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ q57 q83 q22
        (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q22))
      have q94 := HeckeWeil.Money.payRight _ _ _ q67 _ (HeckeWeil.Money.payLeft _ _ _ q63 _ q93)
      have q95 := HeckeWeil.Money.payLeaf 1998700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001524048724000 1911800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001457785736000 q19
      let q96 := q83 + HeckeWeil.Money.scale 0 q22
      have q97 := HeckeWeil.Money.payLeft _ _ _ q63 _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q95)
      have q98 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q97)
      let q99 := HeckeWeil.Money.scale 3910500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002981834460000 q19
      have q100 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 88000 (q67 + (q92 + q96 + q63) + q82) (q67 + (q99 + q96 + q63) + q82) q19 q98
      have q102 := HeckeWeil.Money.payRight _ _ _ q99 _ (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ q57 q83 q22
        (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q22))
      have q103 := HeckeWeil.Money.payRight _ _ _ q67 _ (HeckeWeil.Money.payLeft _ _ _ q63 _ q102)
      have q104 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q82 _ q103)
      let q105 := q99 + q84
      have q106 := HeckeWeil.Money.payRight _ _ _ q105 _ (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q60 _ q62 q24
        (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q24))
      have q107 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q106)
      have q109 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q26
      let q110 := HeckeWeil.Money.scale 0 q26
      have q111 := HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (q110 + q72) (q69 + q72) q74 q26 (HeckeWeil.Money.payLeft _ _ _ q72 _ q109)
      let q112 := HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494 q24
      let q113 := q112 + q62
      let q114 := q67 + (q105 + q113)
      have q115 := HeckeWeil.Money.payRight _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q81 _ q111)
      have q116 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q27
      have q117 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q116)
      have q118 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q117)
      have q119 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q114 _ q118)
      have q121 := HeckeWeil.Money.payLeaf 1955250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001490917230000 1955250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001490917230000 q19
      have q122 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q121)
      let q123 := HeckeWeil.Money.scale 0 q27
      let q124 := q110 + (q123 + q71)
      let q125 := q124 + q74 + q81
      have q126 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q122)
      let q127 := q85 + q113
      let q128 := q67 + q127
      have q129 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 90000 (q128 + q125) (q114 + q125) q19 q126
      have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _ (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ q73 q28
        (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q28))
      have q131 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payRight _ _ _ q124 _ q130)
      have q135 := HeckeWeil.Money.payLeaf 0 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q135
      have q137 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q136)
      let q138 := HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494 q28
      let q139 := q138 + q73
      let q140 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q139
      let q141 := q124 + q140
      let q142 := q141 + q81
      let q143 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q66 + q127
      let q144 := q143 + q142
      have q145 := HeckeWeil.Money.payScale 110598327 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q144 (q128 + q142) 1 (HeckeWeil.Money.payLeft _ _ _ q142 _ q137)
      have q146 := HeckeWeil.Money.payLeaf 110598327 110598327 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q146
      have q148 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q147)
      have q149 := HeckeWeil.Money.payScale 110598327 1 q144 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 221196654
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q66 + q127 + q142)
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q142 _ q148)
      have q151 := HeckeWeil.Money.payLeaf 110598327 110598327 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q151
      have q153 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q152)
      have q155 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log 1)
      have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1617200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001233147344 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
        (HeckeWeil.Money.payRight _ _ _ q64 _ q155)
      have q157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q156
      let q158 := q80 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0))))
      let q159 := q141 + q158
      have q160 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q157)
      have q161 := HeckeWeil.Money.payLeaf 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001216581597 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q161)
      have q163 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q162)
      have q164 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q160 (HeckeWeil.Money.payNeg _ _ _ _ q163)
      have q165 := HeckeWeil.Money.payRight _ _ _ q85 _ (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q62 _ q112 _
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ q61 _
        (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _)))
      let q166 := q64 + HeckeWeil.Money.scale 0 (Real.log 1)
      let q167 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1617200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001233147344
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q166)
      have q168 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q167 _ q165)
      have q171 := HeckeWeil.Money.payLeft _ _ _ q158 _ (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ q140 q124 _
        (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ q139 _
        (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _)))
      let q172 := q61 + HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      let q173 := q85 + (q112 + q172)
      let q174 := q167 + q173
      have q175 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
      have q176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q175
      have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q176
      let q178 := q124 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q139)
      have q179 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q177)
      let q180 := q80 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0))))
      let q181 := q178 + q180
      let q182 := q174 + q181
      have q183 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 1 (q174 + (q178 + q158)) q182 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
        (HeckeWeil.Money.payRight _ _ _ q174 _ q179)
      have q184 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))
      have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494 (Real.log
        (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q184
      have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q185
      have q187 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q186)
      have q188 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q183 (HeckeWeil.Money.payRight _ _ _ q174 _ q187)
      have q190 := HeckeWeil.Money.payLeaf 1617200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001233147344 564850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430709422
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q166 _ q190)
      have q192 := HeckeWeil.Money.payLeft _ _ _ q181 _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q191)
      have q193 := HeckeWeil.Money.payScale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 26 q182 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663856766
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q166) + q173 + q181) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q192
      have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663856766 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
        (HeckeWeil.Money.payRight _ _ _ q64 _ q155)
      have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q194
      have q196 := HeckeWeil.Money.payLeft _ _ _ q181 _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q195)
      have q198 := HeckeWeil.Money.payLeaf 0 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q10
      have q199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log 1)) _ q198
      have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663856766 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q199
      have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q200
      have q202 := HeckeWeil.Money.payLeft _ _ _ q181 _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q201)
      have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _
        (@HeckeWeil.Money.payRight 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q73 _ q138 q29
        (@HeckeWeil.Money.payLeaf 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q29))
      have q204 := HeckeWeil.Money.payLeft _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q124 _ q203)
      let q205 := HeckeWeil.Money.scale 0 q10
      let q206 := q205 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log 1)
      let q207 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2182050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663856766
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q206)
      let q208 := q207 + q173
      let q212 := q138 + HeckeWeil.Money.scale 8690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006626298800000 q29
      have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q212) _
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ q110 q30
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ q71 q123 q30
        (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q30)))
      have q214 := HeckeWeil.Money.payRight _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q213)
      have q215 := HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))
      let q216 := HeckeWeil.Money.scale 0 q30
      let q217 := q123 + q216
      have q218 := HeckeWeil.Money.payRight _ _ _ (q110 + q217) _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q215)
      have q219 := HeckeWeil.Money.payRight _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q218)
      let q220 := HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q212
      have q221 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q217 _ q109)
      have q222 := HeckeWeil.Money.payRight _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q221)
      have q224 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      have q225 := HeckeWeil.Money.payRight _ _ _ q60 _ (HeckeWeil.Money.payRight _ _ _ q61 _ q224)
      have q226 := HeckeWeil.Money.payRight _ _ _ q207 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q225)
      let q227 := q69 + q217
      let q228 := q227 + q220
      let q229 := q228 + q180
      have q230 := HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q24
      have q231 := HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (q60 + q172) (q112 + q172) q85 q24 (HeckeWeil.Money.payLeft _ _ _ q172 _ q230)
      have q232 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payRight _ _ _ q207 _ q231)
      have q233 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q226) q232
      have q234 := HeckeWeil.Money.payRight _ _ _ q85 _ (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q62 _ q60 q32
        (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q61 _ _ q32
        (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q32)))
      have q235 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payRight _ _ _ q207 _ q234)
      have q237 := HeckeWeil.Money.payLeaf 0 110598327 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q238 := HeckeWeil.Money.scale 0 q42
      have q239 := HeckeWeil.Money.payLeft _ _ _ (q77 + q238) _ q237
      have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))) _ q239
      let q241 := q60 + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494 q32 + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))
      let q242 := q85 + q241
      let q243 := q207 + q242
      have q244 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q228 _ q240)
      have q245 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payLeaf 0 110598327 q42)
      have q246 := HeckeWeil.Money.payRight 110598327 (q77 + q238) q79 (HeckeWeil.Money.scale 110598327 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q42 q245
      have q247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))) _ q246
      have q248 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q228 _ q247)
      let q249 := HeckeWeil.Money.scale 221196654 q76
      have q250 := HeckeWeil.Money.payLeft 110598327 q77 q249 q238 q76 (HeckeWeil.Money.payLeaf 110598327 110598327 q76)
      have q251 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q250
      have q252 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))) _ q251
      have q253 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q228 _ q252)
      have q255 := HeckeWeil.Money.payLeaf 586575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663856766 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q206 _ q255)
      let q257 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q249 + q238)
      let q258 := q228 + (q257 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 43450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033131494
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))))
      have q259 := HeckeWeil.Money.payLeft _ _ _ q258 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q256)
      let q260 := HeckeWeil.Money.scale 586575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663856766 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q206
      let q261 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110598327 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q260 + q242 + q258
      have q262 := HeckeWeil.Money.payScale 159547500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q261 (q243 + q258) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q259
      let q263 := HeckeWeil.Money.scale 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q260 + q242
      let q264 := q263 + q258
      have q265 := HeckeWeil.Money.payScale 159547500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q261 q264 1
        (@HeckeWeil.Money.payLeft 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q258 _
        (@HeckeWeil.Money.payLeft 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q242 _
        (@HeckeWeil.Money.payLeft 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q260 _ q136)))
      let q266 := q228 + (q257 + (HeckeWeil.Money.scale 221196654 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))))
      let q267 := q263 + q266
      have q268 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 869 q267 q264 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ q258 q263 _
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ q228 _
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ q257 _ q177)))
      have q269 := HeckeWeil.Money.payLeaf 586575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001663856766 1008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000769306428
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q206 _ q269)
      have q271 := HeckeWeil.Money.payLeft _ _ _ q266 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q270)
      let q272 := HeckeWeil.Money.scale 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002433163194
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q206)
      let q273 := q272 + q242
      have q274 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 40356 q267 (q273 + q266) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q271
      have q277 := HeckeWeil.Money.payRight _ _ _ q249 _ (HeckeWeil.Money.payLeaf 0 110598327 q42)
      have q278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q277
      have q279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))) _ q278
      have q280 := HeckeWeil.Money.payRight _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q228 _ q279)
      have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _ (@HeckeWeil.Money.payRight 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q73 _ q138 q29
        (@HeckeWeil.Money.payLeaf 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q29))
      let q283 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q249 + q78) + (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0))))
      have q284 := HeckeWeil.Money.payLeft _ _ _ q283 _ (HeckeWeil.Money.payRight _ _ _ q227 _ q282)
      have q286 := HeckeWeil.Money.payLeft _ _ _ q283 _ (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q227 _ q74 q27
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q217 _ q69 q27
        (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q123 q70 q216 q27 q116)))
      let q287 := q272 + (q86 + q241)
      have q290 := HeckeWeil.Money.payRight _ _ _ q86 _ (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q62 _ q60 q32
        (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q61 _ _ q32
        (@HeckeWeil.Money.payLeaf 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q32)))
      have q291 := HeckeWeil.Money.payLeft _ _ _ (q69 + (q70 + q216) + q74 + q283) _ (HeckeWeil.Money.payRight _ _ _ q272 _ q290)
      have q292 := HeckeWeil.Money.payLeft _ _ _ q74 _ (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ q72 q69 q30
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q216 q71 q70 q30
        (@HeckeWeil.Money.payLeaf 0 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q30)))
      have q293 := HeckeWeil.Money.payRight _ _ _ (q272 + q87) _ (HeckeWeil.Money.payLeft _ _ _ q283 _ q292)
      have q294 := HeckeWeil.Money.payLeft _ _ _ (q75 + q283) _ (@HeckeWeil.Money.payLeft 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q272 _ q87 q10
        (@HeckeWeil.Money.payRight 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 _ _ _ q10
        (@HeckeWeil.Money.payRight 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q206 q65 _ q10 q199)))
      have q296 := HeckeWeil.Money.payLeaf 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001216581597 1216581597 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q296)
      let q298 := q75 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q79 + (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))))
      have q299 := HeckeWeil.Money.payLeft _ _ _ q298 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q297)
      let q300 := HeckeWeil.Money.scale 1105983270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 110598327
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1595475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002433163194
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q65) + q87
      have q301 := HeckeWeil.Money.payScale 110598327 11 (q88 + q298) (q300 + q298) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q299
      have q302 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeaf 110598327 110598327 q76)
      have q303 := HeckeWeil.Money.payRight 110598327 q79 (q249 + q78) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q76 q302
      have q304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110598327 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747
        (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))) _ q303
      have q305 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q304)
      have q306 := HeckeWeil.Money.payRight _ _ _ q88 _ (@HeckeWeil.Money.payRight 110598327 _ q81 q75 _ (@HeckeWeil.Money.payLeft 110598327 _ q80 _ _ (@HeckeWeil.Money.payLeft 110598327 _ _ q79 _ q237)))
      have q307 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q315 := fun (q16 : q19 = HeckeWeil.Money.scale 100 q20 → q22 = HeckeWeil.Money.scale 88000 q19 → q24 = -q22 → q26 = -q27 → q28 = HeckeWeil.Money.scale 90000 q19 → Real.log
        (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) → Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q29 = q10 → q30 = q31 → q32 = q33 → HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) → q29 ≤ q20 → q28 ≤ q27 → q32 < q30 → 0 < q10 → q34 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q35 : q32 < q30) (q36 : q32 = q33) (q37 : q28 ≤ q27) (q38 : q30 = q31) (q39 : q29 ≤ q20)
        (q40 : q29 = q10) (q41 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q42) (q43 : HeckeWeil.Money.scale 869 (Real.log
        (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q44 : Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q45 : Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)) (q46 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q47 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q48 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q49 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (q50 : q28 = HeckeWeil.Money.scale 90000 q19) (q51 : q26 = -q27) (q52 : q24 = -q22) (q53 : q22 = HeckeWeil.Money.scale 88000 q19) (q54 : q19 = HeckeWeil.Money.scale 100 q20) => have q91 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q89
        (HeckeWeil.Money.payLeft _ _ _ q82 _ q90) (HeckeWeil.Money.flipEq _ _ q54) :); have q101 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q82 _ q94) q100 (@HeckeWeil.Money.weakenEq q22 _ q53) :);
        have q108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q104 q107 (@HeckeWeil.Money.flipEq q24 _ q52) :); have q120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q119 (HeckeWeil.Money.weakenEq _ _ q51) :);
        have q132 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q129 (HeckeWeil.Money.payRight _ _ _ q128 _ q131) (@HeckeWeil.Money.flipEq q28 _ q50) :); have q133 := (HeckeWeil.Money.stepLL _ _ _ q108 (HeckeWeil.Money.stepLL _ _ _ q120 q132) :);
        have q134 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q91 q101) q133 :); have q150 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q145 q149 (@HeckeWeil.Money.flipEq _ _ q49) :);
        have q154 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q142 _ q148) (HeckeWeil.Money.payRight _ _ _ q143 _ q153) (@HeckeWeil.Money.flipEq _ _ q48) :); have q169 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q164 q168
        (@HeckeWeil.Money.flipEq _ _ q46) :); have q170 := (HeckeWeil.Money.stepLL _ _ _ q150 (HeckeWeil.Money.stepLL _ _ _ q154 q169) :); have q189 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q174 _ q171) q188
        (@HeckeWeil.Money.weakenEq _ _ q45) :); have q197 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q174 _ q187) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q193 q196) (@HeckeWeil.Money.weakenEq _ _ q44) :);
        have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q202 (HeckeWeil.Money.payRight _ _ _ q208 _ q204) (HeckeWeil.Money.flipEq _ _ q40) :); have q210 := (HeckeWeil.Money.stepLL _ _ _ q189 (HeckeWeil.Money.stepLL _ _ _ q197 q209) :);
        have q211 := (HeckeWeil.Money.stepLL _ _ _ q134 (HeckeWeil.Money.stepLL _ _ _ q170 q210) :); have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q214 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 q222) (HeckeWeil.Money.weakenEq _ _ q38) :);
        have q236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q233 q235 (HeckeWeil.Money.flipEq _ _ q36) :); have q275 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q262 q265 q47)
        (HeckeWeil.Money.payLe _ _ _ _ _ _ q268 q274 q43) :); have q281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 110598327 _ q266 q273 _ (@HeckeWeil.Money.payRight 110598327 _ _ q228 _
        (@HeckeWeil.Money.payRight 110598327 _ _ q257 _ q152))) q280 q41 :); have q285 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q273 _ q284)
        (@HeckeWeil.Money.payLeft 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q273 _ _ q20
        (@HeckeWeil.Money.payRight 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q242 _ q272 q20
        (@HeckeWeil.Money.payLeft 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 q85 q86 q241 q20 q59))) q39 :); have q288 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ _ q28
        (@HeckeWeil.Money.payLeft 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 _ _ q283 q28
        (@HeckeWeil.Money.payRight 21725000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016565747 q74 q140 q227 q28 q130))) (HeckeWeil.Money.payRight _ _ _ q287 _ q286) q37 :);
        have q289 := (HeckeWeil.Money.stepLL _ _ _ q281 (HeckeWeil.Money.stepLL _ _ _ q285 q288) :); have q314 := (fun (q55 : 0 < q10) => have q254 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q244 q248) q253
        (@HeckeWeil.Money.flipEq q76 _ (@HeckeWeil.Money.DB.mulLogP _ q9 q55)) :); have q276 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q223 q236) (HeckeWeil.Money.stepLT _ _ _ q254 q275) :);
        have q295 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003313149400000 _) q294 q55 :);
        have q308 := (q16 q54 q53 q52 q51 q50 q46 q45 q44 q40 q38 q36 q43 q39 q37 q35 q55 :); have q309 := (HeckeWeil.Money.Bridge.cmpLe _ q34 _ (@HeckeWeil.Money.Bridge.dyadic _ q10 q76
        (@HeckeWeil.Money.Bridge.right q10) 11) _ _ _ q307 q55 q308 :); have q310 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q301 q305) q306 q309 :); have q311 := (HeckeWeil.Money.stepTT _ _ _
        (HeckeWeil.Money.payLt _ _ _ _ _ _ q291 q293 q35) (HeckeWeil.Money.stepTL _ _ _ q295 q310) :); have q312 := (HeckeWeil.Money.stepTT _ _ _ q276 (HeckeWeil.Money.stepLT _ _ _ q289 q311) :); (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepLT _ _ _ q211 q312) :) :); (HeckeWeil.Money.refuteLt _ _ q314 :)
      let q333 := HeckeWeil.Money.scale 869 q22
      have q334 := HeckeWeil.Money.payLeft _ _ _ q333 _ (HeckeWeil.Money.payLeaf 0 173800000 q20)
      let q335 := HeckeWeil.Money.scale 869 q24
      let q336 := HeckeWeil.Money.scale 869 q32
      let q337 := q335 + q336
      let q338 := HeckeWeil.Money.scale 173800000 q10
      let q339 := HeckeWeil.Money.scale 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q338
      let q340 := HeckeWeil.Money.scale 78210000 q19
      let q341 := HeckeWeil.Money.scale 869 (Real.log 1) + q340
      let q342 := q339 + q341
      have q343 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payLeft _ _ _ q337 _ q334)
      let q344 := HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 869 q26
      let q345 := HeckeWeil.Money.scale 869 q27
      let q346 := HeckeWeil.Money.scale 869 q30
      let q347 := q345 + q346
      let q348 := HeckeWeil.Money.scale 173800000 q29
      let q349 := q348 + (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))
      let q350 := HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + HeckeWeil.Money.scale 869 q28 + q349
      let q351 := q344 + q347 + q350
      let q352 := q83 + q333
      let q353 := q352 + q337
      let q354 := HeckeWeil.Money.scale 173800000 q20 + q333
      let q355 := q354 + q337
      let q356 := q342 + q355 + q351
      have q357 := HeckeWeil.Money.payScale 1738000 100 (q342 + q353 + q351) q356 q20 (HeckeWeil.Money.payLeft _ _ _ q351 _ q343)
      have q358 := HeckeWeil.Money.payLeft _ _ _ q353 _ (@HeckeWeil.Money.payRight 1738000 q341 _ q339 q19 (@HeckeWeil.Money.payRight 1738000 q340 _ _ q19 (@HeckeWeil.Money.payLeaf 78210000 1738000 q19)))
      have q360 := HeckeWeil.Money.payLeft _ _ _ q337 _ (@HeckeWeil.Money.payRight 869 _ q333 q83 q22 (@HeckeWeil.Money.payLeaf 0 869 q22))
      let q361 := q339 + (HeckeWeil.Money.scale 869 (Real.log 1) + HeckeWeil.Money.scale 79948000 q19)
      have q362 := HeckeWeil.Money.payLeft _ _ _ q351 _ (HeckeWeil.Money.payRight _ _ _ q361 _ q360)
      have q363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 869 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 79948000 76472000 q19)
      let q364 := q96 + q337
      have q365 := HeckeWeil.Money.payLeft _ _ _ q364 _ (HeckeWeil.Money.payRight _ _ _ q339 _ q363)
      let q366 := q339 + (HeckeWeil.Money.scale 869 (Real.log 1) + HeckeWeil.Money.scale 156420000 q19)
      have q367 := HeckeWeil.Money.payScale 869 88000 (q361 + q364 + q351) (q366 + q364 + q351) q19 (HeckeWeil.Money.payLeft _ _ _ q351 _ q365)
      have q369 := HeckeWeil.Money.payRight _ _ _ q366 _ (@HeckeWeil.Money.payRight 869 q337 _ q352 q24 (@HeckeWeil.Money.payLeft 869 q335 _ q336 q24 (@HeckeWeil.Money.payLeaf 869 869 q24)))
      have q371 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 869 q26)
      have q372 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q371)
      let q373 := q352 + (HeckeWeil.Money.scale 1738 q24 + q336)
      let q374 := q366 + q373
      have q375 := HeckeWeil.Money.payLeft _ _ _ q346 _ (HeckeWeil.Money.payLeaf 0 869 q27)
      let q376 := HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q110
      have q377 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q376 _ q375)
      have q378 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q374 _ q377)
      have q381 := HeckeWeil.Money.payLeft _ _ _ q373 _ (@HeckeWeil.Money.payRight 78210000 q341 _ q339 q19 (@HeckeWeil.Money.payRight 78210000 q340 _ _ q19 (@HeckeWeil.Money.payLeaf 78210000 78210000 q19)))
      let q382 := q123 + q346
      let q383 := q376 + q382
      let q384 := q383 + q350
      let q385 := q342 + q373
      have q386 := HeckeWeil.Money.payScale 869 90000 (q385 + q384) (q374 + q384) q19 (HeckeWeil.Money.payLeft _ _ _ q384 _ q381)
      have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 869 869 q28)
      have q388 := HeckeWeil.Money.payRight _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q349 _ q387)
      have q390 := HeckeWeil.Money.payLeft _ _ _ q340 _ (HeckeWeil.Money.payLeaf 0 869 (Real.log 1))
      let q391 := HeckeWeil.Money.scale 0 (Real.log 1) + q340
      let q392 := HeckeWeil.Money.scale 64688 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q338
      have q393 := HeckeWeil.Money.payRight 869 q391 q341 q392 (Real.log 1) q390
      let q394 := HeckeWeil.Money.scale 1738 q28
      let q395 := HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q394
      let q396 := q395 + q349
      let q397 := q383 + q396
      have q398 := HeckeWeil.Money.payLeft _ _ _ q397 _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q393)
      have q399 := HeckeWeil.Money.payLeaf 63819 869 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q400 := HeckeWeil.Money.payLeft _ _ _ q341 _ (HeckeWeil.Money.payLeft _ _ _ q338 _ q399)
      have q401 := HeckeWeil.Money.payLeft _ _ _ q397 _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q400)
      have q402 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q398 (HeckeWeil.Money.payNeg _ _ _ _ q401)
      have q403 := HeckeWeil.Money.payLeaf 869 869 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      have q404 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q403)
      let q405 := q392 + q391 + q373
      have q406 := HeckeWeil.Money.payRight _ _ _ q405 _ (HeckeWeil.Money.payLeft _ _ _ q396 _ q404)
      let q408 := HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q110
      let q409 := q408 + q382
      have q410 := HeckeWeil.Money.payRight _ _ _ q409 _ (@HeckeWeil.Money.payLeft 869 _ q395 q349 _ (@HeckeWeil.Money.payLeft 869 _ _ q394 _ (@HeckeWeil.Money.payLeaf 0 869 _)))
      have q411 := HeckeWeil.Money.payLeaf 869 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
      have q412 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q411
      let q413 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q394
      have q414 := HeckeWeil.Money.payRight _ _ _ q413 _ (HeckeWeil.Money.payRight _ _ _ q348 _ q412)
      have q415 := HeckeWeil.Money.payRight _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q409 _ q414)
      let q416 := q409 + (q413 + (q348 + (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))))
      let q417 := q405 + q416
      have q418 := HeckeWeil.Money.payScale 869 1 (q405 + (q409 + (q413 + q349))) q417 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q415
      have q419 := HeckeWeil.Money.payLeaf 869 869 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))
      have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q419
      have q421 := HeckeWeil.Money.payRight _ _ _ q413 _ (HeckeWeil.Money.payRight _ _ _ q348 _ q420)
      have q422 := HeckeWeil.Money.payRight _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q409 _ q421)
      have q424 := HeckeWeil.Money.payLeaf 64688 22594 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q425 := HeckeWeil.Money.payLeft _ _ _ q391 _ (HeckeWeil.Money.payLeft _ _ _ q338 _ q424)
      have q426 := HeckeWeil.Money.payLeft _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q425)
      have q427 := HeckeWeil.Money.payScale 869 26 q417 (HeckeWeil.Money.scale 87282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q338 + q391 + q373 + q416) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q426
      have q428 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q427 (@HeckeWeil.Money.payLeft 869 _ _ q416 _ (@HeckeWeil.Money.payLeft 869 _ _ q373 _ (@HeckeWeil.Money.payRight 869 q391 q341 _ _ q390)))
      have q431 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 173800000 q10)
      have q432 := HeckeWeil.Money.payLeft _ _ _ q373 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q431)
      have q433 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _
        (HeckeWeil.Money.payLeaf 173800000 173800000 q29)
      have q434 := HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payRight _ _ _ q413 _ q433)
      let q435 := HeckeWeil.Money.scale 87282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q205 + q341
      let q436 := q435 + q373
      have q438 := HeckeWeil.Money.payRight _ _ _ q123 _ (HeckeWeil.Money.payLeaf 0 869 q30)
      let q439 := HeckeWeil.Money.scale 347600000 q29
      let q440 := q439 + (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))
      have q441 := HeckeWeil.Money.payLeft _ _ _ (q413 + q440) _ (HeckeWeil.Money.payRight _ _ _ q408 _ q438)
      have q442 := HeckeWeil.Money.payLeaf 0 869 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))
      have q443 := HeckeWeil.Money.payLeft _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q442)
      have q444 := HeckeWeil.Money.payRight _ _ _ (q408 + q217) _ q443
      let q445 := q395 + q440
      have q446 := HeckeWeil.Money.payLeft _ _ _ q445 _ (@HeckeWeil.Money.payLeft 869 q408 _ q217 q26 (@HeckeWeil.Money.payRight 869 q110 _ _ q26 (HeckeWeil.Money.payLeaf 0 869 q26)))
      have q447 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q436 _ q444) (HeckeWeil.Money.payRight _ _ _ q436 _ q446)
      have q449 := HeckeWeil.Money.payRight _ _ _ (q435 + q353) _ (@HeckeWeil.Money.payLeft 869 _ _ q445 _ (@HeckeWeil.Money.payLeft 869 q344 _ q217 _ (@HeckeWeil.Money.payLeft 869 _ _ _ _ q403)))
      have q450 := HeckeWeil.Money.payRight _ _ _ q435 _ (@HeckeWeil.Money.payRight 869 q337 _ q352 q24 (@HeckeWeil.Money.payLeft 869 q335 _ q336 q24 (@HeckeWeil.Money.payLeaf 869 869 q24)))
      have q451 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1738 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 869 q26 + q217 + q445) _ q450
      have q452 := HeckeWeil.Money.payRight _ _ _ q435 _ (@HeckeWeil.Money.payRight 869 q337 _ q352 q32 (@HeckeWeil.Money.payRight 869 q336 _ q335 q32 (@HeckeWeil.Money.payLeaf 869 869 q32)))
      let q453 := q344 + q217
      let q454 := q453 + q445
      let q456 := q335 + HeckeWeil.Money.scale 1738 q32
      let q457 := q352 + q456
      let q458 := q435 + q457
      have q459 := HeckeWeil.Money.payRight _ _ _ q458 _ (@HeckeWeil.Money.payRight 869 _ q445 q453 _ (@HeckeWeil.Money.payRight 869 _ q440 q395 _ (@HeckeWeil.Money.payRight 869 _ _ q439 _ q412)))
      let q460 := q453 + (q395 + (q439 + (HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))))
      let q461 := q458 + q460
      have q462 := HeckeWeil.Money.payScale 1 869 q461 (q458 + q454) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q459
      have q463 := HeckeWeil.Money.payLeaf 87282 40356 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q464 := HeckeWeil.Money.payLeft _ _ _ q341 _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q463)
      have q465 := HeckeWeil.Money.payLeft _ _ _ q460 _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q464)
      let q466 := HeckeWeil.Money.scale 127638 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q205 + q341
      let q467 := q466 + q457
      have q468 := HeckeWeil.Money.payScale 1 40356 q461 (q467 + q460) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q465
      have q471 := HeckeWeil.Money.payRight _ _ _ q467 _ (@HeckeWeil.Money.payRight 173800000 q396 _ q453 q29 (@HeckeWeil.Money.payRight 173800000 q349 _ q395 q29 (@HeckeWeil.Money.payLeft 173800000 q348 q439 _ q29
        (HeckeWeil.Money.payLeaf 173800000 173800000 q29))))
      let q473 := q466 + (q354 + q456)
      have q474 := HeckeWeil.Money.payRight _ _ _ q473 _ (@HeckeWeil.Money.payLeft 869 q453 _ q350 q27 (@HeckeWeil.Money.payRight 869 q217 _ q344 q27 (@HeckeWeil.Money.payLeft 869 q123 q345 q216 q27 (HeckeWeil.Money.payLeaf 0 869 q27))))
      have q476 := HeckeWeil.Money.payRight _ _ _ q354 _ (@HeckeWeil.Money.payRight 869 q336 _ q335 q32 (@HeckeWeil.Money.payLeaf 869 869 q32))
      have q477 := HeckeWeil.Money.payLeft _ _ _ (q344 + (q345 + q216) + q350) _ (HeckeWeil.Money.payRight _ _ _ q466 _ q476)
      have q478 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payLeaf 0 869 q30)
      have q479 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q478)
      have q480 := HeckeWeil.Money.payRight _ _ _ (q466 + q355) _ q479
      have q481 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127638 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 43098688 q10)
      have q482 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q481)
      have q484 := HeckeWeil.Money.payLeaf 63819 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      let q485 := HeckeWeil.Money.scale 43098688 q10
      have q486 := HeckeWeil.Money.payLeft _ _ _ q341 _ (HeckeWeil.Money.payLeft _ _ _ q485 _ q484)
      have q487 := HeckeWeil.Money.payLeft _ _ _ q351 _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q486)
      have q488 := HeckeWeil.Money.payLeft _ _ _ q355 _ (@HeckeWeil.Money.payLeft 130701312 _ q339 q341 q10 (@HeckeWeil.Money.payRight 130701312 q485 q338 _ q10 (@HeckeWeil.Money.payLeaf 43098688 130701312 q10)))
      have q489 := HeckeWeil.Money.payScale 63819 2048 (HeckeWeil.Money.scale 63819 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q485 + q341 + q355 + q351) q356 q10 (HeckeWeil.Money.payLeft _ _ _ q351 _ q488)
      have q495 := fun (q316 : q19 = HeckeWeil.Money.scale 100 q20) (q317 : q22 = HeckeWeil.Money.scale 88000 q19) (q318 : q24 = -q22) (q319 : q26 = -q27) (q320 : q28 = HeckeWeil.Money.scale 90000 q19) (q321 : Real.log
        (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q322 : Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) (q323 : Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q324 : q29 = q10) (q325 : q30 = q31) (q326 : q32 = q33) (q327 : HeckeWeil.Money.scale 869 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) ≤ HeckeWeil.Money.scale 40356
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q328 : q29 ≤ q20) (q329 : q28 ≤ q27) (q330 : q32 < q30) (q331 : 0 < q10) => have q359 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q357 (HeckeWeil.Money.payLeft _ _ _ q351 _ q358)
        (HeckeWeil.Money.flipEq _ _ q316) :); have q368 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q362 q367 (@HeckeWeil.Money.weakenEq q22 _ q317) :); have q370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 869 _ _ q22
        (@HeckeWeil.Money.payLeft 869 _ _ q351 q22 (@HeckeWeil.Money.payRight 869 q364 q353 q366 q22 q360))) (HeckeWeil.Money.payLeft _ _ _ q351 _ q369) (@HeckeWeil.Money.flipEq q24 _ q318) :);
        have q379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q374 _ q372) q378 (HeckeWeil.Money.weakenEq _ _ q319) :); have q380 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q359 q368)
        (HeckeWeil.Money.stepLL _ _ _ q370 q379) :); have q389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q386 (HeckeWeil.Money.payRight _ _ _ q385 _ q388) (@HeckeWeil.Money.flipEq q28 _ q320) :);
        have q407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q402 q406 (@HeckeWeil.Money.flipEq _ _ q321) :); have q423 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q405 _ q410)
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q418 q422) (@HeckeWeil.Money.weakenEq _ _ q322) :); have q429 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q422 q428 (@HeckeWeil.Money.weakenEq _ _ q323) :); have q430 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q389 q407) (HeckeWeil.Money.stepLL _ _ _ q423 q429) :); have q437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q416 _ q432) (HeckeWeil.Money.payRight _ _ _ q436 _ q434)
        (HeckeWeil.Money.flipEq _ _ q324) :); have q448 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q436 _ q441) q447 (HeckeWeil.Money.weakenEq _ _ q325) :); have q455 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q449 q451) (HeckeWeil.Money.payLeft _ _ _ q454 _ q452) (HeckeWeil.Money.flipEq _ _ q326) :); have q469 := (HeckeWeil.Money.stepLL _ _ _ q455 (HeckeWeil.Money.payLe _ _ _ _ _ _ q462 q468 q327) :);
        have q470 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q437 q448) q469 :); have q472 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q471 (@HeckeWeil.Money.payLeft 173800000 q467 _ _ q20
        (@HeckeWeil.Money.payRight 173800000 q457 _ q466 q20 (@HeckeWeil.Money.payLeft 173800000 q352 q354 q456 q20 q334))) q328 :); have q475 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 869 _ _ _ q28
        (@HeckeWeil.Money.payRight 869 q350 q396 q453 q28 (HeckeWeil.Money.payLeft _ _ _ q349 _ q387))) q474 q329 :); have q483 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 43098688 _)
        (HeckeWeil.Money.payLeft _ _ _ q351 _ q482) q331 :); have q494 := (fun (q332 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < q34) => have q490 := (HeckeWeil.Money.stepTT _ _ _ q483
        (HeckeWeil.Money.payLt _ _ _ _ _ _ q487 q489 q332) :); have q491 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q477 q480 q330) q490 :); have q492 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q472 q475) q491 :); have q493 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q380 q430) (HeckeWeil.Money.stepLT _ _ _ q470 q492) :); (HeckeWeil.Money.crash _ q493 :) :);
        (HeckeWeil.Money.refuteLt _ _ q494 :)
      have q496 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q497 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q9)
      have q498 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q497
      have q499 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q498
      have q500 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q17) q499
      have q501 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q500 (r_eq u))
      have q502 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q496 q501)
      have q503 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q21) (HeckeWeil.Money.DB.evenPos _ 88000 q502)
      have q504 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 1 q23) q503
      have q505 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q506 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
      have q507 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
      have q508 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
      have q509 := HeckeWeil.Money.NormLemma.tr _ _ _ q506 (HeckeWeil.Money.NormLemma.tr _ _ _ q507 q508)
      have q510 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q509
      have q511 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q510
      have q512 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
      have q513 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q511 q512)
      have q514 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q513
      have q515 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
      have q516 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q514 q515) (HeckeWeil.Money.NormLemma.rr q25)
      have q517 := HeckeWeil.Money.NormLemma.tr _ (64 * OfScientific.ofScientific 1 false 20 * q25) _ (HeckeWeil.Money.Translate.rdiv r0 q2) q516
      have q518 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
      have q519 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.qp_nat 99)
      have q520 := HeckeWeil.Money.NormLemma.tr _ _ _ q519 (HeckeWeil.Money.NormLemma.rpnat q17 99)
      have q521 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q17 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) q520
      have q522 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q523 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
      have q524 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q522 q523)
      have q525 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q521 q524
      have q526 := HeckeWeil.Money.NormLemma.tr _ _ _ q525 (HeckeWeil.Money.NormLemma.rpnat q18 87999)
      have q527 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 44) * A))) _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q526
      have q528 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q527)
      have q529 := HeckeWeil.Money.NormLemma.tr _ _ _ q528 (HeckeWeil.Money.NormLemma.ti1' q23)
      have q530 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q531 := HeckeWeil.Money.NormLemma.tr _ _ _ q530 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
      have q532 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q518 q529) q531
      have q533 := HeckeWeil.Money.NormLemma.ticomm q23 (HeckeWeil.Money.NormLemma.qp 0 1)
      have q534 := HeckeWeil.Money.NormLemma.tr _ (1 / P u ^ (44 * A) * 2⁻¹) _ (HeckeWeil.Money.Translate.rdiv (blur u) 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q532 q533)
      have q537 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q538 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
      have q539 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q537 q538)
      have q540 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q521 q539
      have q541 := HeckeWeil.Money.NormLemma.tr _ _ _ q540 (HeckeWeil.Money.NormLemma.rpnat q18 89999)
      have q542 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 45) * A))) _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q541
      have q543 := HeckeWeil.Money.Translate.r_le _ _ _ _ q542 (HeckeWeil.Money.NormLemma.rr q2)
      have q544 := HeckeWeil.Money.Translate.yes _ _ q543 (@And.left _ _ (@rows_bounds u))
      have q545 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q502) q544
      have q547 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q548 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q549 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
        (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q550 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q549
      have q551 := HeckeWeil.Money.NormLemma.tr _ _ _ q550 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q552 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q551
      have q553 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q552) (HeckeWeil.Money.NormLemma.rr q9)
      have q554 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q553 (t_big u))
      have q555 := HeckeWeil.Money.LogConst.powBound 95367431640624 1 869 40356 rfl
      have q556 := HeckeWeil.Money.LogConst.splitLog 67108863 1 26 0 rfl
      have q557 := HeckeWeil.Money.LogConst.splitLog 6399999999999999999999 95367431640624 1 67108863 rfl
      have q558 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have q563 := fun (q1 : ¬r0 / q2 ≤ blur u / 2) => have q535 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q517 q534) q1 :); have q536 := (HeckeWeil.Money.DB.logPosLt _ _ q504
        (HeckeWeil.Money.refuteLe _ _ q535) :); have q546 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn q23 _ (HeckeWeil.Money.DB.scaleSame 0 1 q23) (@HeckeWeil.Money.DB.Same.nn q21 q23 (HeckeWeil.Money.DB.invSame q21)
        (@HeckeWeil.Money.DB.evenNN q18 44000))) (HeckeWeil.Money.refuteLe _ _ q535) :); have q559 := (HeckeWeil.Money.protectCut _ q315 (HeckeWeil.Money.protectCut _ q495) q536 (HeckeWeil.Money.DB.mulLogP _ _ q504) q545
        (HeckeWeil.Money.DB.mulLogP _ _ q546) (HeckeWeil.Money.DB.logPosLe _ _ q496 q501) (HeckeWeil.Money.DB.rpLog _ _ _ q547 q548) q554 q555 q556 q557 (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper
        (@Real.log_exp _) q558 (HeckeWeil.Money.DB.powLog q18 90000) (Real.log_inv q2) (Real.log_inv q21) (HeckeWeil.Money.DB.powLog q18 88000) (HeckeWeil.Money.DB.powLog q17 100) :); have q560 := (HeckeWeil.Money.protectCut _ q15 q559
        (@HeckeWeil.Money.stepTL _ _ q9 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q553 (t_big u))) :); have q561 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q7 (@HeckeWeil.Money.payZero 10000 _) q560 :);
        have q562 := (HeckeWeil.Money.stepTT _ _ _ q4 (HeckeWeil.Money.stepTL _ _ _ q5 q561) :); (HeckeWeil.Money.crash _ q562 :)
      exact q0 (Classical.byContradiction q563)); intro hsmall)
  (suffices q0 : 0 < blur u → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fund u s * Δ + fund u s * blur u) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      let q3 : ℝ := Nat.cast (r u)
      have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
      have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q4
      have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q5
      have q7 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q6
      have q8 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q7 (r_eq u))
      have q9 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q2 q8)
      let q11 := (q3 ^ 100) ^ 88000
      have q15 := fun (q10 : q11 ≤ 0) => have q14 := (fun (q12 : 0 < q3 ^ 100) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 88000 q12) q10 :); (HeckeWeil.Money.refuteLt _ _ q14 :)
      have q20 := fun (q16 : q11⁻¹ ≤ 0) => have q19 := (fun (q17 : 0 < q11) => have q18 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q11) q17 :); (HeckeWeil.Money.absurdLt _ _ q18 q16 :) :);
        (HeckeWeil.Money.refuteLt _ _ q19 :)
      have q21 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
      have q22 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
      have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (HeckeWeil.Money.NormLemma.rpnat q3 99)
      have q24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) q23
      have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q26 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
      have q27 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q25 q26)
      have q28 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q24 q27
      have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ q28 (HeckeWeil.Money.NormLemma.rpnat (q3 ^ 100) 87999)
      have q30 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 44) * A))) _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q29
      have q31 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q30)
      have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ q31 (HeckeWeil.Money.NormLemma.ti1' (q11⁻¹))
      have q33 := HeckeWeil.Money.Translate.r_lt _ (blur u) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q21 q32)
      have q36 := fun (q1 : ¬0 < blur u) => have q34 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q33 q1) :); have q35 := (HeckeWeil.Money.protectCut _ q15 (HeckeWeil.Money.protectCut _ q20 q34) :);
        (HeckeWeil.Money.badPair _ _ q9 q35 :)
      exact q0 (Classical.byContradiction q36)); intro hb)
  (suffices q0 : 0 < r0 → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fund u s * Δ + fund u s * blur u) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := HeckeWeil.Money.NormLemma.qp_pos 6399999999999999999999 0
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
      have q5 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
      have q6 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
      have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (HeckeWeil.Money.NormLemma.tr _ _ _ q5 q6)
      have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q7
      have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q8
      have q10 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
      have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10)
      have q12 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q11
      have q13 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
      have q14 := HeckeWeil.Money.Translate.r_lt _ r0 _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13)
      have q16 := fun (q1 : ¬0 < r0) => have q15 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q14 q1) :); (HeckeWeil.Money.badPair _ _ q2 q15 :)
      exact q0 (Classical.byContradiction q16)); intro hr0)
  have hb' : Y ≤ (Δ + blur u / 2) * (n * (s * u.L^2)) := by
    calc
      _ ≤ ((Δ + r0 / rows u) * k) / r0 := by
        rw [le_div_iff₀ hr0, mul_comm Y]
        exact (div_le_iff₀ hk').mp hdiff
      _ ≤ _ := by
        rw [mul_div_assoc]
        gcongr
        rw [div_le_iff₀ hr0, mul_comm _ r0]
        exact hk.trans (mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        have q3 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 1 0) + HeckeWeil.Money.scale 1
                                                          (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 1 0) + HeckeWeil.Money.scale 2
                                                          (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) (@HeckeWeil.Money.payRight 1 _ _ _ _
                                                          (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                        have q4 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.qVal 6399999999999999999999 0)
                                                        have q5 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6400000000000000000000 _ _ _ (@HeckeWeil.Money.payLeft 6400000000000000000000 _ _ _ _
                                                          (@HeckeWeil.Money.payLeaf 0 6400000000000000000000 _))) q3 q4
                                                        have q6 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 1 0) + HeckeWeil.Money.scale 2
                                                          (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 1 0) + HeckeWeil.Money.scale 2
                                                          (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) (HeckeWeil.Money.NormLemma.qp 1 0) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                                          (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                        have q7 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.qVal 1 0)
                                                        have q8 := HeckeWeil.Money.payLe _ _ _ _ _ _ q6 (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 2 _))) q7
                                                        have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                        have q10 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                        have q11 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                        have q12 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                        have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ q10 (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                                        have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q13
                                                        have q15 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q14
                                                        have q16 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                        have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q15 q16)
                                                        have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q17
                                                        have q19 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                                        have q20 := HeckeWeil.Money.Translate.r_le _ r0 _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q18 q19)
                                                        have q22 := HeckeWeil.Money.payLeaf 1 1 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)
                                                        have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 1 0)) _ q22
                                                        have q24 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6400000000000000000000 1) _ q23
                                                        have q25 := HeckeWeil.Money.payLeaf 0 1 (HeckeWeil.Money.NormLemma.qp 1 0)
                                                        have q26 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) _ q25
                                                        have q27 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6400000000000000000000 1) _ q26
                                                        have q30 := fun (q1 : ¬2 ≤ r0) => have q21 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q20 q1) :); have q28 := (HeckeWeil.Money.stepTT _ _ _
                                                          (@HeckeWeil.Money.payLt 6399999999999999999997 _ _ _ _ _ (@HeckeWeil.Money.payZero 6399999999999999999998 _) (@HeckeWeil.Money.payLeft 6399999999999999999998 _ _ _ _
                                                          (@HeckeWeil.Money.payLeaf 2 6399999999999999999998 _)) HeckeWeil.Money.DB.onePos) (HeckeWeil.Money.payLt _ _ _ _ _ _ q24 q27 q21) :); have q29 := (HeckeWeil.Money.stepLT _ _ _
                                                          (HeckeWeil.Money.stepLL _ _ _ q5 q8) q28 :); (HeckeWeil.Money.crash _ q29 :)
                                                        exact Classical.byContradiction q30)) (by positivity))
  rw [add_mul]
  refine (add_le_add hj' (mul_le_mul_of_nonneg_right hb' (sq_nonneg _))).trans ?_
  unfold fund
  exact le_of_eq (by ring)

end Arch

namespace Jets.Workshop

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (J : ArchKit D.arena) (i : Fin u.cap)

/-- Coarse bucket label. -/
def coarseProbe : D.S ⟶ᵢ fixed (Fin (rows u)) :=
  icomp (bucket (rows u) _) (hpGet W.probe)

set_option maxHeartbeats 4000000 in
private lemma raw_flow_bound (a b : Fin (rows u)) (x y : D.S) (g : Hy Gate)
    (hx : W.coarseProbe x = std a) (hy : W.coarseProbe y = std b)
    (h : (W.frameO J i).raw.coeff x y g ≠ 0) :
    a ≤ b ∧ Op.archBdd ((W.frameO J i).raw.coeff x y g)
      (D.n * std (depth u s a - depth u s b + fund u s * blur u)) := by
  obtain ⟨ht,hb⟩ := W.frameO_band J i x y g h
  clear h
  have hj := (u.j_sized D.large W.pos (some i)).upper
  have hk := (u.k_sized D.large W.pos).upper
  have hn := Op.cast_pos D.large
  unfold coarseProbe at hx hy
  rw [show (a ≤ b) = (Transfer.Use (a ≤ b)) by rfl]
  (suffices q0 : ∀ (capture : ℕ), ∀ (x22 : Type), ∀ (x23 : Port x22 (Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2))))), ∀ (x24 : x22), ∀ (x25 : x22), ((x23.get x24).val ≤ (x23.get x25).val) → ∀ (x27 : Matrix x22 x22 (MonoidAlgebra
     (↥D.K) Gate)), ∀ (x28 : Gate), (∀ (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (x27 x24 x25).coeff x28)‖ ≤ Real.exp ((Nat.cast (upDy (Nat.cast capture * Param.jScale u s (some i))) + Nat.cast (x23.get x25).val - Nat.cast
     (x23.get x24).val) * Param.L u ^ 2)) → ((bucketStd (rows u) (upDy (Nat.cast capture * (s * Param.L u ^ 2))) ∘ x23.get) x24 = a) → ((bucketStd (rows u) (upDy (Nat.cast capture * (s * Param.L u ^ 2))) ∘ x23.get) x25 = b) → (Nat.cast
     (upDy (Nat.cast capture * Param.jScale u s (some i))) ≤ Nat.cast (nat_lit 2) * (Nat.cast capture * Param.jScale u s (some i))) → (Nat.cast (upDy (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2)))) ≤ Nat.cast
     (nat_lit 2) * (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2)))) → (@LT.lt ℝ _ 0 (Nat.cast capture)) → a ≤ b ∧ ∀ (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (x27 x24 x25).coeff x28)‖ ≤ Real.exp
     (Nat.cast capture * (depth u s a - depth u s b + fund u s * blur u)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := GermKit.U.standard Type
      let q8 := D.S
      let q10 := s * Param.L u ^ 2
      let q13 := Param.k u q4 s
      let q16 := Probe u q4 s
      let q22 := HP q8 q16
      let q23 := probe W
      let q30 := hpGet q23
      let q31 := ieval q30 x
      let q40 := Arr q8 q16
      let q44 := HFin q13
      let q47 := hval q31
      let q49 := ieval q30 y
      let q54 := hval q49
      let q66 := opObj q8 (↥D.K) Gate
      let q67 := (frameO W J i).raw
      have q70 := @coeff._proof_1 q8 ↥D.K Gate (IntermediateField.toField D.K) q67 x y g
      let q77 := coeff q67 x y g
      let q79 := Param.j u q4 s (some i)
      let q80 : (Hy ℝ) := hnatCast q79
      let q81 : (Hy ℝ) := hnatCast q54
      let q82 := q80 + q81
      let q83 : (Hy ℝ) := hnatCast q47
      let q84 := q82 - q83
      let q85 := std (Param.L u ^ 2)
      let q86 := Param.jScale u s (some i)
      let q90 := fixed ℝ
      let q118 := fixed (Fin (rows u))
      have q119 := instNeZeroNatRows u
      let q120 := bucket (rows u) q13
      let q121 := hpGet q23
      let q122 := icomp q120 q121
      let q132 := Arr q44 q118
      let q136 := Arr q8 q44
      let q139 := Arr q8 q118
      have q172 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q173 : (Hy ℝ) := hnatCast q4
      let q174 := std q86
      let q175 := q173 * q174
      let q191 := std q10
      let q192 := q173 * q191
      let q224 := std (depth u s a - depth u s b + fund u s * blur u)
      let q231 := q173 * q224
      have q260 := fun (q1 : ShelfModel.Stage) => have q258 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 i) * q10)) (@Transfer.Prog.models_empty q1) q12 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q256 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q8 q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ q5
        (@Transfer.Prog.models_empty q1) q6 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q16 _ (fun i => Fin (upDy (Nat.cast (q2 i) * q10))) q9 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q17 :); have q255 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → Port (q5 (q19.run i)) (Fin (upDy (Nat.cast (q2 (q19.run i)) * q10)))) (q21 : Rep q19.stage q23 q20) => have q253 := (fun
        (q24 : Reidx q19.stage) (q25 : (i : ShelfModel.Sample) → q5 (q19.run (q24.run i))) (q26 : Rep q24.stage x q25) => have q251 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q5 (q19.run (q24.run (q27.run i))))
        (q29 : Rep q27.stage y q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q19.run (q24.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q19) q24) q27) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run i)))) * q10)) (@Transfer.Prog.models_empty q27.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run (q24.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q19) q24) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q16 _ (fun i => Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run i)))) * q10))) q35
        (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q37 := (Rep.reidx (@Rep.reidx _ q22 _ q23 q20 q21 q24) q27 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q20 (q24.run
        (q27.run i))) q36 q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q8 q16 q23) _ q38 :); have q41 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q40
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q16) q30 (fun i => ⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run i)))⟩, Fin (upDy (Nat.cast (q2
        (q19.run (q24.run (q27.run i)))) * q10))⟩) (fun i => (q20 (q24.run (q27.run i))).get) q36 q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ x _ (fun i => q25 (q27.run i)) q41 (Rep.reidx q26 q27) :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q16 q30 x) _ q42 :); have q45 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q13) q31 (fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q19.run (q24.run (q27.run i)))) * q10)⟩) (fun i => (q20 (q24.run (q27.run i))).get (q25 (q27.run i))) q34 q43 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q13 q31) _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => ((q20 (q24.run (q27.run i))).get (q25 (q27.run i))).val)
        (@Transfer.Prog.models_empty q27.stage) q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ q28 q41 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q16 q30 y) _ q50 :);
        have q52 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q13) q49 (fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q19.run
        (q24.run (q27.run i)))) * q10)⟩) (fun i => (q20 (q24.run (q27.run i))).get (q28 i)) q34 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q13 q49) _ q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q54 _ (fun i => ((q20 (q24.run (q27.run i))).get (q28 i)).val) q48 q53 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q250 := (fun (q57 : Reidx q27.stage)
        (q58 : ∀ (i : ShelfModel.Sample), ((q20 (q24.run (q27.run (q57.run i)))).get (q25 (q27.run (q57.run i)))).val ≤ ((q20 (q24.run (q27.run (q57.run i)))).get (q28 (q57.run i))).val) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q19) q24) q27) q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run (q24.run (q27.run (q57.run i))))) (@Transfer.Prog.models_empty q57.stage) q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run (q24.run (q27.run (q57.run i))))) q60 q59 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra
        (↥D.K) Gate)) _ _ q61 :); have q249 := (fun (q63 : Reidx q57.stage) (q64 : (i : ShelfModel.Sample) → Matrix (q5 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) (q5 (q19.run (q24.run (q27.run (q57.run (q63.run i))))))
        (MonoidAlgebra (↥D.K) Gate)) (q65 : Rep q63.stage q67 q64) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run (q24.run (q27.run (q57.run (q63.run i))))))
        (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q7 _ _ _ q59 q63) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) q66 _ q67 _ q64 q71 q65 :); have q73 := (Rep.reidx (Rep.reidx
        (Rep.reidx q26 q27) q57) q63 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q8 _ x _ (fun i => q25 (q27.run (q57.run (q63.run i)))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _
        (fun i => q28 (q57.run (q63.run i))) q74 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y q28 q29 q57) q63) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q86) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q24) q27) q57) q63)) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q79 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q86)) (@Transfer.Prog.models_empty q63.stage) q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q79) _ q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q80 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q86)))
        (@Transfer.Prog.models_empty q63.stage) q89 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q63.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q24) q27) q57) q63)) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run i)))))) * q10)) (@Transfer.Prog.models_empty q63.stage) q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q8 q16 q23) _ (@Transfer.Prog.models_push _ _ _ q22 _ q23 _ _
        (@Transfer.Prog.models_push _ _ _ q7 _ q16 _ _ q71 (@Transfer.Prog.rep_readType _ _ _ _ _ q93)) (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ q37 q57) q63)) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ q16 _ (fun i => Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q10))) q71 (@Transfer.Prog.rep_readType _ _ _ _ _ q93) :); have q96 := (@Transfer.Prog.models_push q63.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q16) q30 (fun i =>
        ⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))⟩, Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q10))⟩) (fun i => (q20 (q24.run (q27.run (q57.run (q63.run i))))).get) q95 q94 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ (fun i => q28 (q57.run (q63.run i))) q96 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y q28 q29 q57) q63) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q8 q16 q30 y) _ q97 :); have q99 := (@Transfer.Prog.models_push q63.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q13) q49 (fun i =>
        ⟨PUnit.unit, upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q10)⟩) (fun i => (q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q28 (q57.run (q63.run i)))) q93 q98 :);
        have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q13 q49) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _ (fun i => ((q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q28 (q57.run
        (q63.run i)))).val) (@Transfer.Prog.models_empty q63.stage) q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q54) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q90 _ q81 _ (fun i => Nat.cast ((q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q28 (q57.run (q63.run i)))).val) q91 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd q80 q81) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q82 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run
        (q63.run i)))))) * q86)) + Nat.cast ((q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q28 (q57.run (q63.run i)))).val) (@Transfer.Prog.models_empty q63.stage) q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q13 q31) _ (@Transfer.Prog.models_push _ _ _ q44 _ q31 _ _ q93 (@Transfer.Prog.rep_read _ _ _ _ _ q16 (@ieval._proof_1 q8 q16 q30 x) _ (@Transfer.Prog.models_push _ _ _ q8 _ x _ _ q96 q73))) :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => ((q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q25 (q27.run (q57.run (q63.run i))))).val) (@Transfer.Prog.models_empty q63.stage) q106 :);
        have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q47) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q83 _ (fun i => Nat.cast ((q20 (q24.run (q27.run (q57.run
        (q63.run i))))).get (q25 (q27.run (q57.run (q63.run i))))).val) q105 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q82 q83) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q90 _ q84 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q86)) + Nat.cast ((q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q28 (q57.run (q63.run i)))).val - Nat.cast ((q20
        (q24.run (q27.run (q57.run (q63.run i))))).get (q25 (q27.run (q57.run (q63.run i))))).val) (@Transfer.Prog.models_empty q63.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q85 _ (fun i =>
        Param.L u ^ 2) q111 (@Transfer.tr_std q63.stage ℝ (Param.L u ^ 2)) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q84 q85) _ q112 :); have q247 := (fun (q68 : ShelfModel.Sample → Gate)
        (q69 : Rep q63.stage g q68) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ g _ q68 q75 q69 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ q77 _ (fun i => DFunLike.coe (q64 i
        (q25 (q27.run (q57.run (q63.run i)))) (q28 (q57.run (q63.run i)))).coeff (q68 i)) (@Transfer.Prog.models_empty q63.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q76) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _
        (q84 * q85) _ (fun i => (Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q86)) + Nat.cast ((q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q28 (q57.run (q63.run i)))).val - Nat.cast ((q20
        (q24.run (q27.run (q57.run (q63.run i))))).get (q25 (q27.run (q57.run (q63.run i))))).val) * Param.L u ^ 2) q78 q113 :); have q115 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (v : Arch ↥D.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q114 :); have q246 := (fun (q116 : Reidx q63.stage) (q117 : ∀ (i : ShelfModel.Sample) (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (q64 (q116.run i) (q25 (q27.run
        (q57.run (q63.run (q116.run i))))) (q28 (q57.run (q63.run (q116.run i))))).coeff (q68 (q116.run i)))‖ ≤ Real.exp ((Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q86)) + Nat.cast ((q20
        (q24.run (q27.run (q57.run (q63.run (q116.run i)))))).get (q28 (q57.run (q63.run (q116.run i))))).val - Nat.cast ((q20 (q24.run (q27.run (q57.run (q63.run (q116.run i)))))).get (q25 (q27.run (q57.run (q63.run
        (q116.run i)))))).val) * Param.L u ^ 2)) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) (@Transfer.Prog.models_empty q116.stage)
        (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q59 q63) q116) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rows u)) q123 (@Transfer.tr_std q116.stage Type (Fin (rows u))) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) (@Transfer.Prog.models_empty q116.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q24) q27) q57) q63) q116) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q125 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10)) (@Transfer.Prog.models_empty q116.stage) q126 :);
        have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q44 _ (fun i => Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run
        (q116.run i))))))) * q10))) q123 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rows u)) q129 (@Transfer.tr_std q116.stage Type (Fin (rows u))) :);
        have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ q119 q13) _ q127 :); have q133 := (@Transfer.Prog.models_push q116.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120
        (fun i => ⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10))⟩, Fin (rows u)⟩) (fun i => bucketStd
        (rows u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10))) q130 q131 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q8 q44) _ q23 _ (fun i => q20 (q24.run
        (q27.run (q57.run (q63.run (q116.run i)))))) q129 (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ q37 q57) q63) q116) :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q8 q44 q23) _ q134 :); have q137 := (@Transfer.Prog.models_push q116.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q136 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120) q121 (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run (q116.run i))))))) * q10))⟩, Fin (rows u)⟩, bucketStd (rows u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10))⟩) (fun i => (q20 (q24.run (q27.run (q57.run
        (q63.run (q116.run i)))))).get) q133 q135 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q8 q44 q118 q120 q121) _ q137 :); have q140 := (@Transfer.Prog.models_push q116.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q139 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q118) q122 (fun i =>
        ⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))⟩, Fin (rows u)⟩) (fun i => bucketStd (rows u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10)) ∘ (q20
        (q24.run (q27.run (q57.run (q63.run (q116.run i)))))).get) q124 q138 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ x _ (fun i => q25 (q27.run (q57.run (q63.run (q116.run i))))) q140
        (@Rep.reidx _ q8 _ x _ q73 q116) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q118 q122 x) _ q141 :); have q143 := (Transfer.tr_eq _ _ (ieval q122 x) _ _ _ q142 (@Transfer.tr_std q116.stage (Fin
        (rows u)) a) :); have q245 := (fun (q144 : Reidx q116.stage) (q145 : ∀ (i : ShelfModel.Sample), (bucketStd (rows u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10)) ∘ (q20
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))).get) (q25 (q27.run (q57.run (q63.run (q116.run (q144.run i)))))) = a) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) (@Transfer.Prog.models_empty q144.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q59 q63) q116) q144) :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rows u)) q146 (@Transfer.tr_std q144.stage Type (Fin (rows u))) :); have q148 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q24) q27) q57) q63) q116) q144 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q19.run (q24.run (q27.run (q57.run (q63.run
        (q116.run (q144.run i)))))))) (@Transfer.Prog.models_empty q144.stage) q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10)) (@Transfer.Prog.models_empty q144.stage) q150 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q44 _ (fun i => Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))) q146 q152 :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rows u)) q153 (@Transfer.tr_std q144.stage Type (Fin (rows u))) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _
        (@bucket._proof_1 _ q119 q13) _ q151 :); have q156 := (@Transfer.Prog.models_push q144.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120 (fun i => ⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run
        (q57.run (q63.run (q116.run (q144.run i)))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))⟩, Fin (rows u)⟩) (fun i => bucketStd (rows u) (upDy (Nat.cast (q2 (q19.run
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))) q154 q155 :); have q157 := (Rep.reidx (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ q37 q57) q63) q116) q144 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q8 q44) _ q23 _ (fun i => q20 (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))) q153 q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q8 q44 q23) _ q158 :); have q160 := (@Transfer.Prog.models_push q144.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q136 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120) q121 (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))⟩, Fin (rows u)⟩, bucketStd (rows u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))⟩) (fun i => (q20
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))).get) q156 q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q8 q44 q118 q120 q121) _ q160 :);
        have q162 := (@Transfer.Prog.models_push q144.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q139 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q7 Transfer.Prog.empty q8) q118) q122 (fun i => ⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))⟩, Fin (rows u)⟩) (fun i => bucketStd (rows u) (upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10)) ∘ (q20 (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))).get) q147 q161 :); have q163 := (Rep.reidx (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y _
        (@Rep.reidx _ q8 _ y q28 q29 q57) q63) q116) q144 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ (fun i => q28 (q57.run (q63.run (q116.run (q144.run i))))) q162 q163 :);
        have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q118 q122 y) _ q164 :); have q166 := (Transfer.tr_eq _ _ (ieval q122 y) _ _ _ q165 (@Transfer.tr_std q144.stage (Fin (rows u)) b) :); have q244 := (fun
        (q167 : Reidx q144.stage) (q168 : ∀ (i : ShelfModel.Sample), (bucketStd (rows u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run i))))))))) * q10)) ∘ (q20 (q24.run (q27.run (q57.run
        (q63.run (q116.run (q144.run (q167.run i)))))))).get) (q28 (q57.run (q63.run (q116.run (q144.run (q167.run i)))))) = b) => have q169 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q79 _ (fun i => upDy (Nat.cast (q2
        (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run i))))))))) * q86)) (@Transfer.Prog.models_empty q167.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q86) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q167.stage) (@Rep.reidx _ _ _ _ _ q148 q167))) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q79) _ q169 :);
        have q171 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q80 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run i))))))))) * q86)))
        (@Transfer.Prog.models_empty q167.stage) q170 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q167.stage) (@Transfer.tr_std q167.stage ℝ (Nat.cast 2)) :);
        have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q167.stage) (@Rep.reidx _ _ _ _ _ q148 q167)) :);
        have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q173 _ (fun i => Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run i)))))))))) (@Transfer.Prog.models_empty q167.stage) q177 :);
        have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q174 _ (fun i => q86) q178 (@Transfer.tr_std q167.stage ℝ q86) :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q173 q174) _ q179 :);
        have q181 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q175 _ (fun i => Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run i))))))))) * q86) q176 q180 :);
        have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q175) _ q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ (2 * q175) _ (fun i => Nat.cast 2 * (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run i))))))))) * q86)) q171 q182 :); have q184 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q183 :); have q211 := (Rep.reidx (@Rep.reidx _ q7 _ _ _
        (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q59 q63) q116) q144) q167 :); have q220 := (Rep.reidx (Rep.reidx (Rep.reidx q69 q116) q144) q167 :); have q243 := (fun (q185 : Reidx q167.stage)
        (q186 : ∀ (i : ShelfModel.Sample), Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run i)))))))))) * q86)) ≤ Nat.cast 2 * (Nat.cast (q2 (q19.run (q24.run (q27.run
        (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run i)))))))))) * q86)) => have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q185.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q148 q167) q185)) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run i)))))))))) * q10)) (@Transfer.Prog.models_empty q185.stage) q187 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q13) _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ (hnatCast q13) _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run
        (q144.run (q167.run (q185.run i)))))))))) * q10))) (@Transfer.Prog.models_empty q185.stage) q189 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q185.stage)
        (@Transfer.tr_std q185.stage ℝ (Nat.cast 2)) :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q185.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q148 q167) q185)) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q173 _ (fun i => Nat.cast (q2 (q19.run (q24.run (q27.run
        (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run i))))))))))) (@Transfer.Prog.models_empty q185.stage) q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q191 _ (fun i => q10) q195
        (@Transfer.tr_std q185.stage ℝ q10) :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q173 q191) _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q192 _ (fun i => Nat.cast
        (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run i)))))))))) * q10) q193 q197 :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q192) _ q198 :);
        have q200 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ (2 * q192) _ (fun i => Nat.cast 2 * (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run i)))))))))) * q10)) q190 q199 :);
        have q201 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q200 :); have q214 := (Rep.reidx (@Rep.reidx _ q66 _ _ _ (@Rep.reidx _ q66 _ _ _ (@Rep.reidx _ q66 _ _ q64 q65 q116) q144) q167) q185 :); have q216 := (Rep.reidx
        (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x _ q73 q116) q144) q167) q185 :); have q242 := (fun (q202 : Reidx q185.stage) (q203 : ∀ (i : ShelfModel.Sample), Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run i))))))))))) * q10)) ≤ Nat.cast 2 * (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run
        (q202.run i))))))))))) * q10)) => have q204 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q202.stage) (@Transfer.tr_std q202.stage ℝ 0) :); have q205 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run i))))))))))) (@Transfer.Prog.models_empty q202.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q148 q167) q185) q202) :); have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q90 _ q173 _ (fun i => Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run i)))))))))))) q204 q206 :); have q208 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q207 :); have q241 := (fun (q209 : Reidx q202.stage) (q210 : ∀ (x231 : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run
        (q209.run x231)))))))))))))) => have q212 := (Rep.reidx (Rep.reidx (Rep.reidx q211 q185) q202) q209 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run (q24.run (q27.run (q57.run (q63.run
        (q116.run (q144.run (q167.run (q185.run (q202.run (q209.run i)))))))))))) (@Transfer.Prog.models_empty q209.stage) q212 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) q66 _ q67 _
        (fun i => q64 (q116.run (q144.run (q167.run (q185.run (q202.run (q209.run i))))))) q213 (Rep.reidx (Rep.reidx q214 q202) q209) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q8 _ x _ (fun i => q25 (q27.run (q57.run
        (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run (q209.run i)))))))))) q215 (Rep.reidx (Rep.reidx q216 q202) q209) :); have q218 := (Rep.reidx (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y _
        (@Rep.reidx _ q8 _ y _ q163 q167) q185) q202) q209 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ (fun i => q28 (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run
        (q209.run i))))))))) q217 q218 :); have q221 := (Rep.reidx (Rep.reidx (Rep.reidx q220 q185) q202) q209 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ g _ (fun i => q68 (q116.run (q144.run (q167.run
        (q185.run (q202.run (q209.run i))))))) q219 q221 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ q77 _ (fun i => DFunLike.coe (q64 (q116.run (q144.run (q167.run (q185.run (q202.run (q209.run i)))))) (q25
        (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run (q209.run i)))))))))) (q28 (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run (q209.run i)))))))))).coeff (q68 (q116.run (q144.run
        (q167.run (q185.run (q202.run (q209.run i)))))))) (@Transfer.Prog.models_empty q209.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q222) :); have q225 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q148 q167) q185) q202) q209 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run
        (q202.run (q209.run i)))))))))))) (@Transfer.Prog.models_empty q209.stage) q225 :); have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q226 :); have q228 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q90 _ q173 _ (fun i => Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run (q185.run (q202.run (q209.run i))))))))))))) (@Transfer.Prog.models_empty q209.stage) q227 :);
        have q229 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q224 _ (fun i => depth u s a - depth u s b + fund u s * blur u) q228 (@Transfer.tr_std _ ℝ _) :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q173 q224) _ q229 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q231 _ (fun i => Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run
        (q185.run (q202.run (q209.run i)))))))))))) * (depth u s a - depth u s b + fund u s * blur u)) q223 q230 :); have q233 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch ↥D.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q232 :);
        have q234 := (Transfer.tr_and (Transfer.Use (a ≤ b)) (archBdd q77 q231) _ _ (@Transfer.tr_const q209.stage (a ≤ b)) q233 :); have q239 := (fun (q235 : ShelfModel.Sample) => let q236 := (q185.run (q202.run (q209.run q235)) :);
        let q237 := (q144.run (q167.run q236) :); (q0 _ _ _ _ _ (q58 (q63.run (q116.run q237))) _ _ (q117 q237) (q145 (q167.run q236)) (q168 q236) (q186 (q202.run (q209.run q235))) (q203 (q209.run q235)) (q210 q235) :) :);
        (Transfer.doneBase q209.stage _ (Transfer.finish _ _ q234 q239) :) :); (Transfer.dischargeProof _ _ _ hn _ q208 q241 :) :); (Transfer.dischargeProof _ _ _ hk _ q201 q242 :) :); (Transfer.dischargeProof _ _ _ hj _ q184 q243 :) :);
        (Transfer.dischargeProof _ _ _ hy _ q166 q244 :) :); (Transfer.dischargeProof _ _ _ hx _ q143 q245 :) :); (Transfer.dischargeProof _ _ _ hb _ q115 q246 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q63.stage Type Gate) q247 :) :); (Transfer.discharge _ _ q66 _ _ q62 q249 :) :); (Transfer.dischargeProof _ _ _ ht _ q56 q250 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q19) q24) q251 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q19) q253 :) :); (Transfer.discharge _ _ q22 _ _ q18 q255 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q256 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q258 :)
      exact Transfer.doneClose _ _ q260); clear x y g hx hy ht hb hj hk hn; intro capture capture capture x y ht capture g hb hx hy hj hk hn)
  rw [← hx, ← hy]
  refine ⟨bucketStd_mono ht, fun v => (hb v).trans (Real.exp_le_exp.mpr ?_)⟩
  norm_num at hj hk
  exact price W.pos hn hj hk ht

lemma frameO_flow :
    Flow (D := D.script) W.coarseProbe (depth u s) (fund u s * blur u) (W.frameO J i).raw :=
  flow_of_coeff (depth_anti W.pos) (by (set_option backward.isDefEq.respectTransparency false in
                                        let q3 := Real.log (Nat.cast (Param.r u))
                                        let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                        let q5 := q4 ^ 4
                                        let q6 := q5 * s
                                        have q11 := fun (q2 : q6 < 0) (q7 : 0 ≤ q5) => have q10 := (fun (q8 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q7 q8) q2 :); (HeckeWeil.Money.refuteLe _ _ q10 :)
                                        let q13 : ℝ := Nat.cast (Param.r u) ^ 100
                                        let q14 := (q13 ^ 88000)⁻¹
                                        have q19 := fun (q12 : q14 * q6 < 0) (q15 : 0 ≤ q14) => have q18 := (fun (q16 : 0 ≤ q6) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q15 q16) q12 :);
                                          (HeckeWeil.Money.refuteLe _ _ q18 :)
                                        have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                        have q21 := HeckeWeil.Money.NormLemma.ticomm q3 (HeckeWeil.Money.NormLemma.qp 99 0)
                                        have q22 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q20 q21) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                        have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (HeckeWeil.Money.NormLemma.rpnat q4 3)
                                        have q24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (Param.L u) 4) q23
                                        have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q24
                                        have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (HeckeWeil.Money.NormLemma.ticomm s q5)
                                        have q27 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ (44 * Param.A))
                                        have q28 := HeckeWeil.Money.Translate.rpowN (Param.P u) (44 * Param.A)
                                        have q29 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                        have q30 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q29 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                        have q31 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
                                        have q32 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100)
                                          (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31)
                                        have q33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                        have q34 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
                                        have q35 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q33 q34)
                                        have q36 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q32 q35
                                        have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ q36 (HeckeWeil.Money.NormLemma.rpnat q13 87999)
                                        have q38 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 44) * Param.A))) _ q28 q37
                                        have q39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q38)
                                        have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ q39 (HeckeWeil.Money.NormLemma.ti1' q14)
                                        have q41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q26 (HeckeWeil.Money.NormLemma.tr _ _ _ q27 q40)
                                        have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ q41 (HeckeWeil.Money.NormLemma.ticomm q6 q14)
                                        have q43 := HeckeWeil.Money.Translate.r_le _ (fund u s * blur u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q42
                                        have q45 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (q13 ^ 88000)) (HeckeWeil.Money.DB.evenNN q13 44000)
                                        have q48 := fun (q1 : ¬0 ≤ fund u s * blur u) => have q44 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q43 q1) :); have q46 := (HeckeWeil.Money.protectCut _ q11
                                          (HeckeWeil.Money.protectCut _ q19 q44 q45) (HeckeWeil.Money.DB.evenNN q4 2) :); (HeckeWeil.Money.badPair _ _ q46 (HeckeWeil.Money.relax _ _ (@pos E u D s W)) :)
                                        exact Classical.byContradiction q48)) (W.frameO_valid J i).good
    (W.raw_flow_bound J i)

lemma testO_flow {M : Type} (l : Layout u M) (β : M → ℤ) :
    Flow W.coarseProbe (depth u s) (fund u s * blur u) (W.testO J l i β) := by
  refine flow_of_coeff (depth_anti W.pos) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q3 := Real.log (Nat.cast (Param.r u))
                                               let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                               let q5 := q4 ^ 4
                                               let q6 := q5 * s
                                               have q11 := fun (q2 : q6 < 0) (q7 : 0 ≤ q5) => have q10 := (fun (q8 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q7 q8) q2 :); (HeckeWeil.Money.refuteLe _ _ q10 :)
                                               let q13 : ℝ := Nat.cast (Param.r u) ^ 100
                                               let q14 := (q13 ^ 88000)⁻¹
                                               have q19 := fun (q12 : q14 * q6 < 0) (q15 : 0 ≤ q14) => have q18 := (fun (q16 : 0 ≤ q6) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q15 q16) q12 :);
                                                 (HeckeWeil.Money.refuteLe _ _ q18 :)
                                               have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                               have q21 := HeckeWeil.Money.NormLemma.ticomm q3 (HeckeWeil.Money.NormLemma.qp 99 0)
                                               have q22 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q20 q21) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                               have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (HeckeWeil.Money.NormLemma.rpnat q4 3)
                                               have q24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (Param.L u) 4) q23
                                               have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q24
                                               have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (HeckeWeil.Money.NormLemma.ticomm s q5)
                                               have q27 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ (44 * Param.A))
                                               have q28 := HeckeWeil.Money.Translate.rpowN (Param.P u) (44 * Param.A)
                                               have q29 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                               have q30 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q29 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                               have q31 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
                                               have q32 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100)
                                                 (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31)
                                               have q33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                               have q34 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
                                               have q35 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q33 q34)
                                               have q36 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q32 q35
                                               have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ q36 (HeckeWeil.Money.NormLemma.rpnat q13 87999)
                                               have q38 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 44) * Param.A))) _ q28 q37
                                               have q39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q38)
                                               have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ q39 (HeckeWeil.Money.NormLemma.ti1' q14)
                                               have q41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q26 (HeckeWeil.Money.NormLemma.tr _ _ _ q27 q40)
                                               have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ q41 (HeckeWeil.Money.NormLemma.ticomm q6 q14)
                                               have q43 := HeckeWeil.Money.Translate.r_le _ (fund u s * blur u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q42
                                               have q45 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (q13 ^ 88000)) (HeckeWeil.Money.DB.evenNN q13 44000)
                                               have q48 := fun (q1 : ¬0 ≤ fund u s * blur u) => have q44 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q43 q1) :); have q46 := (HeckeWeil.Money.protectCut _ q11
                                                 (HeckeWeil.Money.protectCut _ q19 q44 q45) (HeckeWeil.Money.DB.evenNN q4 2) :); (HeckeWeil.Money.badPair _ _ q46 (HeckeWeil.Money.relax _ _ (@pos E u D s W)) :)
                                               exact Classical.byContradiction q48)) (W.testO_good ..) ?_
  intro a b x y g hx hy
  rw [testO_eq, Frame.coeff_test]
  exact W.raw_flow_bound J i _ _ _ _ _ hx hy

end Jets.Workshop
end OAI.NumberTheory.ShaFiniteness
