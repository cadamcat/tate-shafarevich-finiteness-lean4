-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.TestOp
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.Flow

/- Modified from ShaFiniteness.Arch.Flow; see also credits in ShaFiniteness. -/

/-!
# Formal-test motion on coarse probe blocks

The probe offset tilt also gives bounds on the test in a
tilted-height system. This will be used for the taper and in
activation descent.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets Op

namespace Arch

variable {D : Script} {ι : Type} [LinearOrder ι]

private lemma flow_of_coeffV {b : D.S ⟶ᵢ fixed ι} {a : ι → ℝ} {δ : ℝ} {A : D.R}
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

def fundV (u : ParamV) (s : ℝ) := s * u.L ^ 4

def depthV (u : ParamV) (s : ℝ) (i : Fin (rowsV u)) := fundV u s * tilt _ i

variable {u : ParamV} {s : ℝ}

lemma fund_posV (u : ParamV) (hs : 0 < s) : 0 < fundV u s := by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := Real.log (Nat.cast (Param.r u.base))
                                                                 let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                                                 let q4 := HeckeWeil.Money.scale 1 q3
                                                                 let q5 : ℝ := Nat.cast u.base.t
                                                                 let q6 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5
                                                                 let q7 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                                                 let q8 := HeckeWeil.Money.scale 100 q6 + q7
                                                                 let q9 := HeckeWeil.Money.scale 0 q2 + q4 + q8
                                                                 let q10 := HeckeWeil.Money.scale 100 q2 + q4
                                                                 have q11 := HeckeWeil.Money.payScale 1 100 q9 (q10 + q8) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                                 let q12 := HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3
                                                                 have q13 := HeckeWeil.Money.payScale 1 1 q9 (q12 + q8) q3 (@HeckeWeil.Money.payLeft 1 _ _ q8 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)))
                                                                 have q14 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                                                                 have q15 := HeckeWeil.Money.NormLemma.ticomm q5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                 have q16 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                 have q17 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q15 q16)
                                                                 let q18 := HeckeWeil.Money.scale 0 q6
                                                                 have q19 := HeckeWeil.Money.payLeft 100 q18 (HeckeWeil.Money.scale 100 q6) q7 q6 (HeckeWeil.Money.payLeaf 0 100 q6)
                                                                 have q20 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                                                 have q21 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q20)
                                                                 have q22 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q12 _ q19) q21 q17
                                                                 have q23 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q11 q13 q14) q22
                                                                 have q24 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                 have q25 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                 have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                   (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                                                                 have q27 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q25 q26) (Param.r_eq u.base)
                                                                 have q28 := HeckeWeil.Money.DB.logPosLe _ _ q24 (HeckeWeil.Money.flipEq _ _ q27)
                                                                 have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ q21 (@HeckeWeil.Money.payLeft 100 q12 _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q28
                                                                 let q31 := q3 ^ 4
                                                                 have q35 := fun (q30 : q31 ≤ 0) => have q34 := (fun (q32 : 0 < q3) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 4 q32) q30 :);
                                                                   (HeckeWeil.Money.refuteLt _ _ q34 :)
                                                                 have q41 := fun (q36 : q31 * s ≤ 0) (q37 : 0 < s) => have q40 := (fun (q38 : 0 < q31) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q38 q37) q36 :);
                                                                   (HeckeWeil.Money.refuteLt _ _ q40 :)
                                                                 have q42 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _
                                                                   (@HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                                 have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ q42 (HeckeWeil.Money.NormLemma.rpnat q3 3)
                                                                 have q44 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                   (ParamV.L u) 4) q43
                                                                 have q45 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q44
                                                                 have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ q45 (HeckeWeil.Money.NormLemma.ticomm s q31)
                                                                 have q47 := HeckeWeil.Money.Translate.r_lt _ (fundV u s) _ _ (HeckeWeil.Money.NormLemma.rr 0) q46
                                                                 have q50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                                                                 let q51 := q18 + q7
                                                                 let q52 := q10 + q51
                                                                 have q62 := fun (q54 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q55 : HeckeWeil.Money.scale 10000 (Real.log
                                                                   (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q57 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                                   (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                                   (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q54 :); have q58 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                                   (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
                                                                   (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q55 :); have q61 := (fun (q56 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                   have q59 := (HeckeWeil.Money.stepTL _ _ _ q58 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                                   (@HeckeWeil.Money.payZero 10000 _) q56) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q57 q59) :) :); (HeckeWeil.Money.refuteLe _ _ q61 :)
                                                                 have q63 := HeckeWeil.Money.protectCut _ q62 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                 have q64 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                 have q65 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                   (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                   (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                 have q66 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q65
                                                                 have q67 := HeckeWeil.Money.NormLemma.tr _ _ _ q66 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                 have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q67
                                                                 have q69 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q68) (HeckeWeil.Money.NormLemma.rr q5)
                                                                 have q70 := HeckeWeil.Money.Translate.yes _ _ q69 (Param.t_big u.base)
                                                                 have q71 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q70
                                                                 have q72 := HeckeWeil.Money.payLt 99 q52 q52 (q10 + q8) 0 q6 (HeckeWeil.Money.payZero 100 q52) (HeckeWeil.Money.payRight _ _ _ q10 _ q19)
                                                                   (HeckeWeil.Money.DB.mulPP _ _ q63 q71)
                                                                 have q75 := fun (q1 : ¬0 < fundV u s) => have q48 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q47 q1) :); have q49 := (HeckeWeil.Money.protectCut _ q35
                                                                   (HeckeWeil.Money.protectCut _ q41 q48 hs) :); have q53 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q50)
                                                                   (HeckeWeil.Money.payZero 1 q52) q49 :); have q73 := (HeckeWeil.Money.stepLT _ _ _ q29 (HeckeWeil.Money.stepLT _ _ _ q53 q72) :);
                                                                   (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q23 q73) :)
                                                                 exact Classical.byContradiction q75)

lemma depth_antiV (hs : 0 < s) : Antitone (depthV u s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (tilt_strictAnti.antitone h) (fund_posV _ hs).le

open ParamV

set_option maxHeartbeats 4000000 in
private lemma priceV {i : Fin u.cap} (hs : 0 < s) {n j k : ℕ} (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * u.jScale s (some i)))
    (hk : (k : ℝ) ≤ 2 * (n * (s * u.L ^ 2)))
    {x y : Fin k} (h : x ≤ y) :
    (j + (y.val : ℝ) - x.val) * u.L^2 ≤
      n * (depthV u s (bucketStd (rowsV u) k x) - depthV u s (bucketStd (rowsV u) k y) +
        fundV u s * blurV u) := by
  let R (z : Fin k) := tilt _ (bucketStd (rowsV u) k z)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Fin.pos x
  have hdiff : r0 * ((y.val : ℝ) - x.val) / k ≤ R x - R y + r0 / rowsV u := by
    rw [mul_sub, sub_div]
    linear_combination
        (bucketStd_tilt_bounds (rowsV u) x).1 + (bucketStd_tilt_bounds (rowsV u) y).2
  have hr : 0 ≤ R x - R y :=
    sub_nonneg.mpr (tilt_strictAnti.antitone (bucketStd_mono h))
  rw [depthV,depthV,← mul_sub]
  change _ ≤ (n : ℝ) * (fundV u s * (R x - R y) + _)
  rw [add_sub_assoc]
  generalize (y.val : ℝ) - x.val = Y at *
  generalize R x - R y = Δ at *
  simp only [jScale] at hj
  (suffices q0 : Nat.cast j * L u ^ 2 ≤ Nat.cast n * fundV u s * blurV u / 2 → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fundV u s * Δ + fundV u s * blurV u) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q3 : ℝ := Nat.cast (Param.r u.base)
      let q4 := Real.log q3
      have q13 := fun (q5 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q6 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q8 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q5 :); have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) q6 :); have q12 := (fun (q7 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q10 := (HeckeWeil.Money.stepTL _ _ _ q9 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q7) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q8 q10) :) :);
        (HeckeWeil.Money.refuteLe _ _ q12 :)
      have q14 := HeckeWeil.Money.protectCut _ q13 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q16
      have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ q17 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q18
      let q20 : ℝ := Nat.cast u.base.t
      have q21 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q19) (HeckeWeil.Money.NormLemma.rr q20)
      have q22 := HeckeWeil.Money.Translate.yes _ _ q21 (Param.t_big u.base)
      have q23 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q22
      let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q20)
      let q26 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q20
      have q29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q25) _ (HeckeWeil.Money.payLeaf 0 1 q26)
      have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q29
      have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q26) _ (HeckeWeil.Money.payLeaf 1 1 q25)
      have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q31
      have q37 := fun (q24 : q25 = q26) (q27 : q25 ≤ q4) => have q33 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q30 q32 (HeckeWeil.Money.flipEq _ _ q24) :); have q36 := (fun (q28 : q4 < q26) => have q34 := (HeckeWeil.Money.stepLT _ _ _
        (@HeckeWeil.Money.payLe 1 _ _ _ q25 q4 q32 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q27) (@HeckeWeil.Money.payLt 0 _ _ _ q4 q26 (@HeckeWeil.Money.payLeft 1 _ _ _ q4
        (@HeckeWeil.Money.payLeaf 1 1 q4)) q30 q28) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q33 q34) :) :); (HeckeWeil.Money.refuteLt _ _ q36 :)
      have q38 := HeckeWeil.Money.NormLemma.ticomm q20 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q39 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q40 := HeckeWeil.Money.DB.rpPos _ q20 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q20 q20
        (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q20)))
      have q42 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q41
      have q43 := HeckeWeil.Money.Translate.yes _ _ q42 (Param.r_eq u.base)
      have q44 := HeckeWeil.Money.DB.logPosLe _ _ q40 (HeckeWeil.Money.flipEq _ _ q43)
      have q45 := HeckeWeil.Money.protectCut _ q37 (HeckeWeil.Money.DB.rpLog _ _ _ q38 q39) q44
      have q46 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q14 q23) q45
      let q48 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
      have q52 := fun (q47 : q48 ≤ 0) => have q51 := (fun (q49 : 0 < q4) => have q50 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q4) q49 :); (HeckeWeil.Money.absurdLt _ _ q50 q47 :) :);
        (HeckeWeil.Money.refuteLt _ _ q51 :)
      let q54 := HeckeWeil.Money.scale 1 q48
      let q55 := HeckeWeil.Money.scale 100 q4
      let q57 := Real.log (q3 ^ 100)
      let q58 := Real.log (P u)
      let q61 := P u ^ 88000
      let q62 := Real.log q61
      let q63 := q61⁻¹
      let q64 := Real.log q63
      let q65 := q48 ^ 4
      let q66 := Real.log q65
      let q67 := Real.log q48
      let q68 := HeckeWeil.Money.scale 4 q67
      let q69 := q48 ^ 2
      let q70 := Real.log q69
      let q71 := HeckeWeil.Money.scale 2 q67
      let q72 : ℝ := Nat.cast (D u)
      let q73 := q72 ^ 2
      let q74 := Real.log q73
      let q75 := Real.log q72
      let q76 := q73⁻¹
      let q77 := Real.log q76
      let q78 := P u ^ 20000000
      let q79 := Real.log q78
      let q80 := Real.log (P u ^ 200000000)
      let q81 := s * Nat.cast n
      let q82 := q78 * q81
      let q83 := Real.log q82
      let q84 := Real.log q81
      let q85 := q79 + q84
      let q86 := q69 * Nat.cast j
      let q87 := Real.log q86
      let q88 := Real.log (Nat.cast j)
      let q89 := q70 + q88
      let q90 := q76 * q82
      let q91 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * q90)
      let q92 := Real.log q90
      let q93 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q92
      let q94 := q77 + q83
      let q95 := q48 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
      let q96 := Real.log q95
      let q97 := Real.log q4
      let q98 := q65 * q81
      let q99 := Real.log q98
      let q100 := q63 * q98
      let q101 := Real.log q100
      let q102 := HeckeWeil.Money.NormLemma.qp 0 1 * q100
      let q103 := Real.log q102
      let q104 := Real.log q58
      let q119 := Real.log q20
      have q143 := HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q62
      let q144 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q64
      have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log 1)) _
        (HeckeWeil.Money.payLeft _ _ _ q144 _ q143)
      have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q145
      let q147 := HeckeWeil.Money.scale 1945149440000000000000000000000000000000000000000000000000000000000000000000000000000000000000086841936914747445600000 q4
      let q148 := HeckeWeil.Money.scale 45716610983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q147
      let q149 := HeckeWeil.Money.scale 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q48
      let q150 := HeckeWeil.Money.scale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000914337393025200000000 q58
      let q151 := q149 + q150
      let q152 := q148 + q151
      let q153 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q97
      let q154 := HeckeWeil.Money.scale 102400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030438470831884 q67
      let q155 := q153 + q154
      let q156 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q84
      let q157 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 99 0)) + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q66 + q156)
      let q158 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q99
      let q159 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q101
      let q160 := q158 + q159
      let q161 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q103
      let q162 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q70
      let q163 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q162
      let q164 := q160 + (q161 + q163)
      let q165 := q155 + q157 + q164
      have q166 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payRight _ _ _ q152 _ q146)
      let q167 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q88
      let q168 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q87 + q167
      let q169 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q74
      let q170 := q169 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q75
      let q171 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q79
      let q172 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q77 + q171
      let q173 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q83
      let q174 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q92
      let q175 := q174 + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q91
      let q176 := q173 + q175
      let q177 := q172 + q176
      let q178 := q168 + q170 + q177
      let q179 := Real.log q26
      let q180 := HeckeWeil.Money.scale 4571661098368 q179
      let q181 := HeckeWeil.Money.scale 4571661098368 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q180
      let q182 := HeckeWeil.Money.scale 4571661098368 q119
      let q183 := HeckeWeil.Money.scale 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q57
      let q184 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q104
      let q185 := q182 + (q183 + q184)
      let q186 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q96
      let q187 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q80
      let q188 := q186 + q187 + (HeckeWeil.Money.scale 4571661098368 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q189 := q181 + q185 + q188
      let q190 := q178 + q189
      let q191 := HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log 1) + (HeckeWeil.Money.scale 0 q62 + q144))
      have q192 := HeckeWeil.Money.payLeft _ _ _ q191 _ (@HeckeWeil.Money.payRight 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201154226465544000 q151 _ q148 q58
        (@HeckeWeil.Money.payRight 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201154226465544000 q150 _ q149 q58
        (@HeckeWeil.Money.payLeaf 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000914337393025200000000 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201154226465544000 q58)))
      have q193 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q192)
      let q194 := HeckeWeil.Money.scale 20484505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000914538547251665544000 q58
      let q195 := q148 + (q149 + q194)
      have q196 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 88000 (q152 + q191 + q165 + q190) (q195 + q191 + q165 + q190) q58 q193
      have q198 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q190 q62
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q165 q62
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q191 _ q195 q62 q146)))
      have q199 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q64
      let q200 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q62
      have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log 1)) _
        (HeckeWeil.Money.payRight _ _ _ q200 _ q199)
      have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q201
      have q203 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q202)
      let q205 := q200 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q64
      let q206 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log 1) + q205
      let q207 := HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q206
      have q208 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payRight 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 _ _ q148 q48
        (@HeckeWeil.Money.payLeft 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 _ q149 q194 q48
        (@HeckeWeil.Money.payLeaf 0 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q48)))
      have q209 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q208)
      let q210 := HeckeWeil.Money.scale 0 q48
      let q211 := q210 + q194
      let q212 := q148 + q211 + q207 + q165 + q190
      have q213 := HeckeWeil.Money.payScale 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 1 q212 (q195 + q207 + q165 + q190) q48 q209
      have q214 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payLeft 1945149440000000000000000000000000000000000000000000000000000000000000000000000000000000000000086841936914747445600000 q148 _ q211 q4
        (@HeckeWeil.Money.payRight 1945149440000000000000000000000000000000000000000000000000000000000000000000000000000000000000086841936914747445600000 q147 _ _ q4
        (@HeckeWeil.Money.payLeaf 1945149440000000000000000000000000000000000000000000000000000000000000000000000000000000000000086841936914747445600000 1945149440000000000000000000000000000000000000000000000000000000000000000000000000000000000000086841936914747445600000 q4)))
      have q215 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q214)
      let q216 := HeckeWeil.Money.scale 45716610983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 3890298880000000000000000000000000000000000000000000000000000000000000000000000000000000000000173683873829494891200000 q4
      let q217 := q216 + q211 + q207
      let q218 := q217 + q165 + q190
      have q219 := HeckeWeil.Money.payScale 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 100 q212 q218 q4 q215
      have q221 := HeckeWeil.Money.payLeft _ _ _ q164 _ (@HeckeWeil.Money.payLeft 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 _ q155 q157 q67
        (@HeckeWeil.Money.payRight 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 _ q154 q153 q67
        (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q67)))
      have q222 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q221)
      let q223 := q153 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 q67
      have q224 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 4 (q217 + (q223 + q157 + q164) + q190) q218 q67 q222
      have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q156 q66
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q66))
      have q226 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q225)
      have q227 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q226)
      have q230 := HeckeWeil.Money.payRight _ _ _ q160 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q163 q161 q70
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q162 _ q70
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q70)))
      let q231 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q66
      let q232 := q231 + q156
      let q233 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q232
      let q234 := q223 + q233
      have q235 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payRight _ _ _ q234 _ q230)
      let q236 := HeckeWeil.Money.scale 0 q70
      let q237 := q160 + (q161 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q236))
      have q238 := HeckeWeil.Money.payLeft _ _ _ q237 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q223 _ q233 q67
        (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ q153 q67
        (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q67)))
      have q239 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q238)
      let q240 := q153 + HeckeWeil.Money.scale 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866783866758 q67
      let q241 := q240 + q233
      let q242 := q241 + q237
      let q243 := q217 + q242
      let q244 := q243 + q190
      have q245 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 2 (q217 + (q234 + q237) + q190) q244 q67 q239
      have q247 := HeckeWeil.Money.payLeft _ _ _ q177 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q170 q168 q75
        (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ q169 q75
        (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q75)))
      have q248 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q247)
      let q249 := HeckeWeil.Money.scale 0 q75
      let q250 := q169 + q249
      let q251 := q168 + q250
      have q252 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 2 (q243 + (q251 + q177 + q189)) q244 q75 q248
      have q253 := HeckeWeil.Money.payLeft _ _ _ q177 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q250 _ q168 q74
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q169 _ q249 q74
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q74)))
      have q254 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q253)
      have q256 := HeckeWeil.Money.payRight _ _ _ (q168 + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q74 + q249)) _
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q172 q176 q77
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q171 q77
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q77)))
      have q257 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q256)
      let q258 := HeckeWeil.Money.scale 0 q77
      let q259 := q258 + q171
      have q260 := HeckeWeil.Money.payLeft _ _ _ (q259 + q176) _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q250 _ q168 q74
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q169 _ q249 q74
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q74)))
      have q261 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q260)
      have q263 := HeckeWeil.Money.payRight _ _ _ q251 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q259 q176 q79
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q171 q258 q79
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q79)))
      have q264 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q263)
      have q265 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payRight 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260000000 q211 _ q216 q58
        (@HeckeWeil.Money.payRight 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260000000 q194 _ q210 q58
        (@HeckeWeil.Money.payLeaf 20484505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000914538547251665544000 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260000000 q58)))
      let q266 := q258 + HeckeWeil.Money.scale 0 q79
      let q267 := q251 + (q266 + q176)
      let q268 := q267 + q189
      have q269 := HeckeWeil.Money.payLeft _ _ _ q268 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q265)
      let q270 := q210 + HeckeWeil.Money.scale 21508505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000960255416902925544000 q58
      let q271 := q216 + q270 + q207 + q242 + q268
      have q272 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 20000000 (q243 + q268) q271 q58 q269
      have q274 := HeckeWeil.Money.payLeaf 1945149440000000000000000000000000000000000000000000000000000000000000000000000000000000000000086841936914747445600000 1945149440000000000000000000000000000000000000000000000000000000000000000000000000000000000000086841936914747445600000 q4
      have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45716610983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q274
      have q276 := HeckeWeil.Money.payLeft _ _ _ q207 _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q275)
      have q277 := HeckeWeil.Money.payLeft _ _ _ q268 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q276)
      let q278 := q148 + q270 + q207 + q242
      have q279 := HeckeWeil.Money.payScale 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 100 (q278 + q268) q271 q4 q277
      have q280 := HeckeWeil.Money.payRight _ _ _ q181 _ (@HeckeWeil.Money.payRight 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 _ _ q182 q57
        (@HeckeWeil.Money.payLeft 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q183 _ q184 q57
        (@HeckeWeil.Money.payLeaf 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q57)))
      have q281 := HeckeWeil.Money.payRight _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q188 _ q280)
      have q285 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payRight 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000914337393025200000000 _ q270 q148 q58
        (@HeckeWeil.Money.payRight 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000914337393025200000000 _ _ q210 q58
        (@HeckeWeil.Money.payLeaf 1028505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000045918023877725544000 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000914337393025200000000 q58)))
      let q286 := HeckeWeil.Money.scale 38902988800000000000000000000000000000000000000000000000000000000000000000000000000000000000001736838738294948912000 q57 + q184
      let q287 := q181 + (q182 + q286)
      let q288 := q267 + (q287 + q188)
      have q289 := HeckeWeil.Money.payLeft _ _ _ q288 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q285)
      let q290 := q210 + HeckeWeil.Money.scale 1028505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000045918023877725544000 q58
      let q291 := q148 + q290 + q207 + q242
      have q292 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 200000000 (q291 + q288) (q278 + q288) q58 q289
      have q293 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4571661098368 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q187 _ q186 q80
        (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q80))
      have q294 := HeckeWeil.Money.payRight _ _ _ q267 _ (HeckeWeil.Money.payRight _ _ _ q287 _ q293)
      have q296 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payLeft 45716610983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q148 q290 _
        (@HeckeWeil.Money.payLeft 45716610983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q147 _
        (@HeckeWeil.Money.payLeaf 0 45716610983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
      let q297 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q80
      let q298 := q186 + q297
      let q299 := q267 + (q287 + (q298 + (HeckeWeil.Money.scale 4571661098368 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))))
      have q300 := HeckeWeil.Money.payLeft _ _ _ q299 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q296)
      let q301 := HeckeWeil.Money.scale 0 1 + q147
      let q302 := q301 + q290
      let q303 := q302 + q207 + q242
      let q304 := q303 + q299
      have q305 := HeckeWeil.Money.payScale 4571661098368 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q304 (q291 + q299) 1 q300
      have q306 := HeckeWeil.Money.payLeaf 4571661098368 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q306
      have q308 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q206 _ q307)
      have q309 := HeckeWeil.Money.payLeft _ _ _ q299 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q308)
      have q310 := HeckeWeil.Money.payScale 4571661098368 1 q304 (q302 + (HeckeWeil.Money.scale 9143322196736
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q206) + q242 + q299) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q309
      have q312 := HeckeWeil.Money.payLeaf 4571661098368 4571661098368 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q312
      have q314 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q313)
      have q315 := HeckeWeil.Money.payRight _ _ _ q303 _ (HeckeWeil.Money.payRight _ _ _ q267 _ q314)
      have q317 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006857504580931 102399948800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014437592320701
        (Real.log 1)
      have q318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q317)
      have q319 := HeckeWeil.Money.payLeft _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q318)
      let q320 := q267 + (q287 + (q298 + (HeckeWeil.Money.scale 9143322196736 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))))
      have q322 := HeckeWeil.Money.payLeaf 4571661098368 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log 1)
      have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157486391482563
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q322)
      have q324 := HeckeWeil.Money.payLeft _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q323)
      have q325 := HeckeWeil.Money.payLeaf 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q326 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q325
      have q327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006857504580931 (Real.log 1) + q205) _ q326
      have q328 := HeckeWeil.Money.payLeft _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q327)
      have q329 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q320 _ q328)
      have q330 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q320 _ q324) q329
      have q331 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563
        (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      have q332 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q331)
      have q333 := HeckeWeil.Money.payRight _ _ _ q241 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q332)
      let q334 := HeckeWeil.Money.scale 4571661098368 (Real.log 1) + q205
      let q335 := q302 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157486391482563
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q334)
      have q336 := HeckeWeil.Money.payLeft _ _ _ q320 _ (HeckeWeil.Money.payRight _ _ _ q335 _ q333)
      let q340 := q160 + (q161 + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q236))
      have q341 := HeckeWeil.Money.payLeft _ _ _ q340 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 _ q233 q240 _
        (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 _ _ q232 _
        (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 _)))
      have q342 := HeckeWeil.Money.payLeft _ _ _ q320 _ (HeckeWeil.Money.payRight _ _ _ q335 _ q341)
      have q343 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have q344 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q343
      have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9143322196736 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q344
      have q346 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q345)
      let q347 := q240 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q232) + q340
      let q348 := q335 + q347
      have q349 := HeckeWeil.Money.payRight _ _ _ q348 _ (HeckeWeil.Money.payRight _ _ _ q267 _ q346)
      let q350 := q287 + (q298 + (HeckeWeil.Money.scale 9143322196736 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042590193803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))))
      let q351 := q267 + q350
      let q352 := q348 + q351
      have q353 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 1 (q348 + q320) q352 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q349
      have q354 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
      have q355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042590193803264 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0))) _ q354
      have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9143322196736 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q355
      have q357 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q356)
      have q358 := HeckeWeil.Money.payRight _ _ _ q348 _ (HeckeWeil.Money.payRight _ _ _ q267 _ q357)
      have q360 := HeckeWeil.Money.payLeaf 680350153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157486391482563 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042590193803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q360
      have q362 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q334 _ q361)
      have q363 := HeckeWeil.Money.payLeft _ _ _ q351 _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q362)
      have q364 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 2 q352 (q302 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885150153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200076585285827
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q334) + q347 + q351) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q363
      have q365 := HeckeWeil.Money.payLeaf 4571661098368 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log 1)
      have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885150153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200076585285827
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q365)
      have q367 := HeckeWeil.Money.payLeft _ _ _ q347 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q366)
      have q368 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q364 (HeckeWeil.Money.payLeft _ _ _ q351 _ q367)
      have q370 := HeckeWeil.Money.payRight _ _ _ q251 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q176 q266 q83
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q173 q175 q83
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q83)))
      let q371 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 (Real.log 1) + q205
      let q372 := q302 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885150153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200076585285827
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q371)
      let q373 := q372 + q347
      have q374 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q370)
      have q375 := HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q79
      let q376 := HeckeWeil.Money.scale 0 q83
      let q377 := q376 + q175
      have q378 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q375)
      have q379 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q251 _ q378)
      have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q156 _ q231 q84
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q84))
      have q381 := HeckeWeil.Money.payLeft _ _ _ q340 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q380)
      let q382 := q259 + q377
      have q383 := HeckeWeil.Money.payLeft _ _ _ (q251 + q382 + q350) _ (HeckeWeil.Money.payRight _ _ _ q372 _ q381)
      have q384 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q373 _ q379) q383
      have q386 := HeckeWeil.Money.payLeft _ _ _ q382 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q168 q250 q87
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q167 q87
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q87)))
      let q387 := q231 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q84
      let q388 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q387
      let q389 := q240 + q388
      have q390 := HeckeWeil.Money.payRight _ _ _ (q372 + (q389 + q340)) _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q386)
      have q391 := HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q70
      have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q391
      have q393 := HeckeWeil.Money.payRight _ _ _ q160 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q392)
      have q394 := HeckeWeil.Money.payRight _ _ _ q372 _ (HeckeWeil.Money.payRight _ _ _ q389 _ q393)
      let q395 := HeckeWeil.Money.scale 0 q87
      let q396 := q395 + q167
      have q397 := HeckeWeil.Money.payLeft _ _ _ (q396 + q250 + q382 + q350) _ q394
      have q398 := HeckeWeil.Money.payLeft _ _ _ q382 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q396 _ q250 q88
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q167 _ q395 q88
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q88)))
      let q399 := q161 + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q162)
      let q400 := q160 + q399
      let q401 := q389 + q400
      let q402 := q372 + q401
      have q403 := HeckeWeil.Money.payRight _ _ _ q402 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q398)
      have q405 := HeckeWeil.Money.payRight _ _ _ q259 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q175 q376 q91
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q174 q91
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q91)))
      let q406 := q395 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q88
      let q407 := q406 + q250
      have q408 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q407 _ q405)
      have q409 := HeckeWeil.Money.payLeaf 885150153600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200076585285827 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q410 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q409
      have q411 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q410)
      let q412 := HeckeWeil.Money.scale 0 q91
      let q413 := q174 + q412
      let q414 := q376 + q413
      have q415 := HeckeWeil.Money.payLeft _ _ _ (q407 + (q259 + q414) + q350) _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q411)
      have q416 := HeckeWeil.Money.payRight _ _ _ q259 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q413 _ q376 q92
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q174 _ q412 q92
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q92)))
      have q417 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q407 _ q416)
      let q418 := q302 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885150204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202362428768390
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q371)
      let q419 := q418 + q401
      have q420 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q415 (HeckeWeil.Money.payRight _ _ _ q419 _ q417)
      have q425 := HeckeWeil.Money.payLeft _ _ _ q414 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q258 _ q171 q77
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q77))
      have q426 := HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (q259 + q414) (q172 + q414) q407 q77 q425
      have q427 := HeckeWeil.Money.payRight _ _ _ q419 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q426)
      have q428 := HeckeWeil.Money.payRight _ _ _ q407 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q414 _ q172 q83
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q376 q173 q413 q83
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q83)))
      have q429 := HeckeWeil.Money.payRight _ _ _ q419 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q428)
      have q431 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9143322196736 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042590193803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 _ q186 q297 q96
        (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q96))
      let q432 := q172 + (q173 + q413)
      let q433 := q407 + q432
      have q434 := HeckeWeil.Money.payRight _ _ _ q433 _ (HeckeWeil.Money.payRight _ _ _ q287 _ q431)
      let q435 := HeckeWeil.Money.scale 0 q96
      let q436 := q435 + q297
      let q437 := q436 + (HeckeWeil.Money.scale 9143322196736 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042590193803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q438 := q433 + (q287 + q437)
      let q439 := q419 + q438
      have q440 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758 1000000 q439 (q419 + (q433 + q350)) q96 (HeckeWeil.Money.payRight _ _ _ q419 _ q434)
      have q441 := HeckeWeil.Money.payLeft _ _ _ q400 _ (@HeckeWeil.Money.payLeft 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866783866758 q240 _ q388 q67
        (@HeckeWeil.Money.payRight 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866783866758 _ _ q153 q67
        (@HeckeWeil.Money.payLeaf 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866783866758 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866783866758 q67)))
      have q442 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q441)
      have q443 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758 1000001 q439
        (q418 + (q153 + HeckeWeil.Money.scale 204800204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051733567733516 q67 + q388 + q400) + q438) q67 q442
      have q445 := HeckeWeil.Money.payLeft _ _ _ q400 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 q155 _ q388 q67
        (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 q154 _ q153 q67
        (@HeckeWeil.Money.payLeaf 102400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030438470831884 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 q67)))
      have q446 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q445)
      have q447 := HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      have q448 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payLeft _ _ _ q387 _ q447)
      have q449 := HeckeWeil.Money.payRight _ _ _ q418 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q448)
      have q450 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 99 0)) + q387) _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 q153 _ q154 q97
        (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 q97))
      have q451 := HeckeWeil.Money.payRight _ _ _ q418 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q450)
      have q452 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q438 _ q449) (HeckeWeil.Money.payLeft _ _ _ q438 _ q451)
      have q458 := fun (q453 : 0 < q69) (q454 : 0 ≤ q48) => have q457 := (fun (q455 : q48 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q454 q455) q453 :); (HeckeWeil.Money.refuteLe _ _ q457 :)
      let q461 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047161854901632 q97 + q154
      have q462 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payRight _ _ _ q461 _ q225)
      have q463 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q462)
      have q464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q156 _ q231 q84
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q84))
      have q465 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payRight _ _ _ q461 _ q464)
      have q466 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q465)
      have q467 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q99
      have q468 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q467)
      let q469 := q461 + q157
      have q470 := HeckeWeil.Money.payRight _ _ _ q418 _ (HeckeWeil.Money.payRight _ _ _ q469 _ q468)
      have q475 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 (Real.log 1)) _
        (HeckeWeil.Money.payRight _ _ _ q200 _ q199)
      have q476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885150204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202362428768390
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q475
      have q477 := HeckeWeil.Money.payLeft _ _ _ (q469 + q400) _ (HeckeWeil.Money.payRight _ _ _ q302 _ q476)
      have q478 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q438 _ q477) (HeckeWeil.Money.payLeft _ _ _ q438 _ q470)
      have q479 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q101
      have q480 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q479)
      let q481 := q200 + q144
      let q482 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 (Real.log 1) + q481
      let q483 := q302 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885150204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202362428768390
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q482)
      have q484 := HeckeWeil.Money.payRight _ _ _ q483 _ (HeckeWeil.Money.payRight _ _ _ q469 _ q480)
      have q486 := HeckeWeil.Money.payRight _ _ _ q469 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q399 q160 _
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q163 _ q161 _
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q162 _ q331)))
      have q487 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q483 _ q486)
      have q488 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q487 (HeckeWeil.Money.payLeft _ _ _ q438 _ q484)
      have q489 := HeckeWeil.Money.payRight _ _ _ q469 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q160 q103
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q161 _ q163 q103
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q103)))
      have q490 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q483 _ q489)
      have q495 := HeckeWeil.Money.payLeaf 0 4571661098368 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q496 := HeckeWeil.Money.scale 0 q119 + q286
      have q497 := HeckeWeil.Money.payLeft _ _ _ q496 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q495)
      have q498 := HeckeWeil.Money.payRight _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q437 _ q497)
      let q499 := q469 + (q160 + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q103 + q163))
      let q500 := q483 + q499
      have q501 := HeckeWeil.Money.payLeft _ _ _ q437 _ (@HeckeWeil.Money.payRight 4571661098368 q496 _ q181 q119 (@HeckeWeil.Money.payLeft 4571661098368 _ q182 q286 q119 (@HeckeWeil.Money.payLeaf 0 4571661098368 q119)))
      have q502 := HeckeWeil.Money.payRight _ _ _ q500 _ (HeckeWeil.Money.payRight _ _ _ q433 _ q501)
      have q503 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q500 _ q498) q502
      have q504 := HeckeWeil.Money.payLeaf 4571661098368 4571661098368 q179
      have q505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q504
      have q506 := HeckeWeil.Money.payLeft _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q496 _ q505)
      have q507 := HeckeWeil.Money.payRight _ _ _ q500 _ (HeckeWeil.Money.payRight _ _ _ q433 _ q506)
      let q510 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 9143322196736 q179
      let q511 := q510 + q496
      have q512 := HeckeWeil.Money.payRight _ _ _ q511 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 _ _ q436 _ q345)
      have q513 := HeckeWeil.Money.payRight _ _ _ q500 _ (HeckeWeil.Money.payRight _ _ _ q433 _ q512)
      let q514 := q433 + (q511 + (q436 + (HeckeWeil.Money.scale 9143322196736 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))))
      let q515 := q500 + q514
      have q516 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005198998267 4096 q515 (q500 + (q433 + (q511 + q437))) (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) q513
      have q517 := HeckeWeil.Money.payLeaf 885150204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202362428768390 475550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098895345034874
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q517
      have q519 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q482 _ q518)
      have q520 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payLeft _ _ _ q499 _ q519)
      let q521 := HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1360700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301257773803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q482
      let q522 := q302 + q521 + q499
      have q523 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005198998267 19022 q515 (q522 + q514) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q520
      have q524 := HeckeWeil.Money.payRight _ _ _ q522 _ (@HeckeWeil.Money.payRight 4571661098368 _ _ q433 _ (@HeckeWeil.Money.payRight 4571661098368 _ _ q511 _ (@HeckeWeil.Money.payRight 4571661098368 _ _ q436 _ q313)))
      let q525 := q436 + (HeckeWeil.Money.scale 4571661098368 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      have q526 := HeckeWeil.Money.payLeft _ _ _ q525 _ (@HeckeWeil.Money.payRight 4571661098368 q496 _ q510 q119 (@HeckeWeil.Money.payLeft 4571661098368 _ q182 q286 q119 (@HeckeWeil.Money.payLeaf 0 4571661098368 q119)))
      have q527 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q433 _ q526)
      have q531 := HeckeWeil.Money.payRight _ _ _ q510 _ (@HeckeWeil.Money.payRight 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 _ q286 q182 q57
        (@HeckeWeil.Money.payLeft 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q183 _ q184 q57
        (@HeckeWeil.Money.payLeaf 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q57)))
      have q532 := HeckeWeil.Money.payRight _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q525 _ q531)
      have q533 := HeckeWeil.Money.payLeft _ _ _ q521 _ (@HeckeWeil.Money.payRight 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q290 _ q301 q58
        (@HeckeWeil.Money.payRight 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 _ q150 q210 q58
        (@HeckeWeil.Money.payLeaf 1028505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000045918023877725544000 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q58)))
      let q534 := q510 + q185
      have q535 := HeckeWeil.Money.payLeft _ _ _ (q433 + (q534 + q525)) _ (HeckeWeil.Money.payLeft _ _ _ q499 _ q533)
      have q537 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q80
      have q538 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4571661098368 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q435 _ q537)
      have q539 := HeckeWeil.Money.payRight _ _ _ q433 _ (HeckeWeil.Money.payRight _ _ _ q534 _ q538)
      let q540 := q301 + (q210 + q150) + q521 + q499
      have q541 := HeckeWeil.Money.payRight _ _ _ q406 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q249 _ q169 q75
        (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q75))
      have q542 := HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q407 (q406 + q170) q432 q75 q541
      let q543 := q435 + q187 + (HeckeWeil.Money.scale 4571661098368 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q544 := q534 + q543
      have q545 := HeckeWeil.Money.payRight _ _ _ q540 _ (HeckeWeil.Money.payLeft _ _ _ q544 _ q542)
      have q547 := HeckeWeil.Money.payLeft _ _ _ q170 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q167 _ q395 q88
        (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q88))
      have q548 := HeckeWeil.Money.payLeft _ _ _ q544 _ (HeckeWeil.Money.payLeft _ _ _ q432 _ q547)
      have q549 := HeckeWeil.Money.payRight _ _ _ q173 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q412 _ q174 q91
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q91))
      let q550 := q396 + q170
      have q551 := HeckeWeil.Money.payRight _ _ _ q550 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q549)
      have q552 := HeckeWeil.Money.payRight _ _ _ q540 _ (HeckeWeil.Money.payLeft _ _ _ q544 _ q551)
      have q554 := HeckeWeil.Money.payLeft _ _ _ q521 _ (@HeckeWeil.Money.payRight 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 _ q151 q301 q48
        (@HeckeWeil.Money.payLeft 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q210 q149 q150 q48
        (@HeckeWeil.Money.payLeaf 0 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 q48)))
      have q555 := HeckeWeil.Money.payLeft _ _ _ (q550 + q177 + q544) _ (HeckeWeil.Money.payLeft _ _ _ q499 _ q554)
      have q557 := HeckeWeil.Money.payLeft _ _ _ q170 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q395 _ q167 q87
        (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q87))
      have q558 := HeckeWeil.Money.payLeft _ _ _ q544 _ (HeckeWeil.Money.payLeft _ _ _ q177 _ q557)
      let q559 := q301 + q151
      let q560 := q559 + q521
      let q561 := q560 + (q469 + q164)
      have q565 := HeckeWeil.Money.payRight _ _ _ q510 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 _ _ q182 q104
        (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 _ q184 q183 q104
        (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q104)))
      have q566 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payLeft _ _ _ q543 _ q565)
      have q567 := HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q96
      have q568 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4571661098368 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q187 _ q567)
      let q569 := HeckeWeil.Money.scale 0 q104
      let q570 := q510 + (q182 + (q183 + q569))
      have q571 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q570 _ q568)
      have q574 := HeckeWeil.Money.payLeaf 746300204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146057225803264 614400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q574
      have q576 := HeckeWeil.Money.payRight _ _ _ q559 _ (HeckeWeil.Money.payLeft _ _ _ q482 _ q575)
      let q577 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 q97 + q154 + q157 + q164
      let q578 := q178 + (q570 + q188)
      have q579 := HeckeWeil.Money.payLeft _ _ _ q578 _ (HeckeWeil.Money.payLeft _ _ _ q577 _ q576)
      let q580 := q559 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746300204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146057225803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q482)
      let q581 := q580 + q577
      have q582 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 6 (q581 + q578) (q560 + q577 + q578) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) q579
      have q583 := HeckeWeil.Money.payLeft _ _ _ q164 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 _ q461 q157 q97
        (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 _ _ q154 q97
        (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q97)))
      have q584 := HeckeWeil.Money.payLeft _ _ _ q578 _ (HeckeWeil.Money.payRight _ _ _ q560 _ q583)
      have q589 := fun (q585 : 0 < q48) => have q588 := (fun (q586 : q4 ≤ 0) => have q587 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q4) q586 :); (HeckeWeil.Money.absurdLe _ _ q587 q585 :) :);
        (HeckeWeil.Money.refuteLe _ _ q588 :)
      have q594 := HeckeWeil.Money.payRight _ _ _ q581 _ (@HeckeWeil.Money.payRight 4571661098368 _ _ q178 q179 (@HeckeWeil.Money.payLeft 4571661098368 _ q534 q188 q179 (@HeckeWeil.Money.payLeft 4571661098368 _ q510 q185 q179 q505)))
      have q595 := HeckeWeil.Money.payLeft _ _ _ q164 _ (@HeckeWeil.Money.payLeft 4571661098368 _ q155 q157 q97 (@HeckeWeil.Money.payLeft 4571661098368 _ q153 q154 q97
        (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 4571661098368 q97)))
      let q596 := q178 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q180 + q185 + q188)
      have q597 := HeckeWeil.Money.payLeft _ _ _ q596 _ (HeckeWeil.Money.payRight _ _ _ q580 _ q595)
      have q599 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 4571661098368 (Real.log 1)
      have q600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746300204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146057225803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q481 _ q599)
      have q601 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payRight _ _ _ q559 _ q600)
      have q602 := HeckeWeil.Money.payLeaf 746300204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146057225803264 9143322196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q603 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q602
      let q604 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021295096901632 (Real.log 1) + q481
      have q605 := HeckeWeil.Money.payRight _ _ _ q559 _ (HeckeWeil.Money.payLeft _ _ _ q604 _ q603)
      have q606 := HeckeWeil.Money.payLeft _ _ _ q596 _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q605)
      let q607 := q559 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746300204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q604) + q165
      have q608 := HeckeWeil.Money.payScale 4571661098368 2 (q559 + (HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746300204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146057225803264
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q604) + q165 + q596) (q607 + q596) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q606
      have q609 := HeckeWeil.Money.payRight _ _ _ q607 _ (@HeckeWeil.Money.payRight 4571661098368 _ q189 q178 _ (@HeckeWeil.Money.payLeft 4571661098368 _ _ q188 _ (@HeckeWeil.Money.payLeft 4571661098368 _ q181 q185 _
        (HeckeWeil.Money.payLeft _ _ _ q180 _ q495))))
      have q610 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q614 := HeckeWeil.Money.payLeaf 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000 65950102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q615 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571661098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q614
      have q616 := HeckeWeil.Money.payRight _ _ _ q559 _ (HeckeWeil.Money.payLeft _ _ _ q604 _ q615)
      have q617 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q616)
      let q618 := HeckeWeil.Money.scale 4571661098368
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155200548000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q604
      let q619 := q559 + q618 + q165 + q190
      have q620 := HeckeWeil.Money.payScale 6595010240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q619 (q607 + q190) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q617
      have q621 := HeckeWeil.Money.payLeaf 0 45716610983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have q622 := HeckeWeil.Money.payLeft _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q621)
      have q623 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q618 _ q622)
      have q624 := HeckeWeil.Money.payScale 6595010240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q619 (q152 + q618 + q165 + q190) 1 (HeckeWeil.Money.payLeft _ _ _ q190 _ q623)
      have q630 := fun (q53 : q54 = q55 → q25 = q26 → 0 < q48 → q4 ≤ q25 → 0 < q26) (q56 : q54 = q55 → q57 = q55 → q57 ≤ q58 → 0 < q48 → 0 < q58) (q59 : q54 = q55 → q57 = q55 → q57 ≤ q58 → 0 < q48 → HeckeWeil.Money.scale 64 q4 < q58)
        (q60 : q62 = HeckeWeil.Money.scale 88000 q58 → q64 = -q62 → q54 = q55 → q66 = q68 → q70 = q71 → q74 = HeckeWeil.Money.scale 2 q75 → q77 = -q74 → q79 = HeckeWeil.Money.scale 20000000 q58 → q57 = q55 → q80 = HeckeWeil.Money.scale 200000000 q58 → Real.log 1 = 0 → Real.log
        (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q83 = q85 → q87 = q89 → q91 = q93 → q92 = q94 → HeckeWeil.Money.scale 1000000 q96 = HeckeWeil.Money.scale 1000001 q67 → q67 = Real.log
        (HeckeWeil.Money.NormLemma.qp 99 0) + q97 → q99 = q66 + q84 → q101 = q64 + q99 → q103 = Real.log (HeckeWeil.Money.NormLemma.qp 0 1) + q101 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) → q57 ≤ q58 → q80 ≤ q75 → q88 ≤ q91 → 0 < q48 → q103 < q87 → q104 ≤ q96 → HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q97 < q104 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) (q105 : q26 ≤ q4) (q106 : q92 = q94) (q107 : q91 = q93) (q108 : q88 ≤ q91) (q109 : q87 = q89) (q110 : 0 < q69) (q111 : q83 = q85) (q112 : q80 ≤ q75) (q113 : 0 < q63) (q114 : q57 ≤ q58)
        (q115 : q4 ≤ q25) (q116 : q25 = q26) (q117 : 0 < q81) (q118 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q119)
        (q120 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q121 : Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q122 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q123 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q124 : HeckeWeil.Money.scale 10000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q125 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q126 : Real.log 1 = 0)
        (q127 : q58 ≤ q95) (q128 : q102 < q86) (q129 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q130 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (q131 : q80 = HeckeWeil.Money.scale 200000000 q58) (q132 : q57 = q55) (q133 : q79 = HeckeWeil.Money.scale 20000000 q58) (q134 : q77 = -q74) (q135 : q74 = HeckeWeil.Money.scale 2 q75) (q136 : q70 = q71) (q137 : q66 = q68)
        (q138 : q54 = q55) (q139 : q64 = -q62) (q140 : q62 = HeckeWeil.Money.scale 88000 q58) (q141 : @LT.lt ℝ _ 0 1) => have q197 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q166) q196
        (HeckeWeil.Money.weakenEq _ _ q140) :); have q204 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q198 (HeckeWeil.Money.payLeft _ _ _ q190 _ q203) (HeckeWeil.Money.flipEq _ _ q139) :); have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q213 q219
        (HeckeWeil.Money.weakenEq _ _ q138) :); have q228 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224 q227 (HeckeWeil.Money.flipEq _ _ q137) :); have q229 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q197 q204)
        (HeckeWeil.Money.stepLL _ _ _ q220 q228) :); have q246 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q235) q245 (HeckeWeil.Money.weakenEq _ _ q136) :);
        have q255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q252 q254 (HeckeWeil.Money.flipEq _ _ q135) :); have q262 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q257 (HeckeWeil.Money.payNeg _ _ _ _ q261) (HeckeWeil.Money.weakenEq _ _ q134) :);
        have q273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q264 q272 (HeckeWeil.Money.weakenEq _ _ q133) :); have q282 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q279 (HeckeWeil.Money.payRight _ _ _ q278 _ q281)
        (HeckeWeil.Money.flipEq _ _ q132) :); have q283 := (HeckeWeil.Money.stepLL _ _ _ q262 (HeckeWeil.Money.stepLL _ _ _ q273 q282) :); have q284 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q246 q255) q283 :);
        have q295 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q292 (HeckeWeil.Money.payRight _ _ _ q291 _ q294) (HeckeWeil.Money.flipEq _ _ q131) :); have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q310 (@HeckeWeil.Money.flipEq _ _ q130) :);
        have q316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q309 q315 (@HeckeWeil.Money.flipEq _ _ q129) :); have q321 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q320 _ q319)
        (@HeckeWeil.Money.payZero 102399948800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014437592320701 _) (HeckeWeil.Money.weakenEq _ _ q126) :);
        have q337 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q330 q336 (@HeckeWeil.Money.flipEq _ _ q123) :); have q338 := (HeckeWeil.Money.stepLL _ _ _ q316 (HeckeWeil.Money.stepLL _ _ _ q321 q337) :); have q339 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q295 q311) q338 :); have q359 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q353 q358) (@HeckeWeil.Money.weakenEq _ _ q122) :);
        have q369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q358 q368 (@HeckeWeil.Money.weakenEq _ _ q121) :); have q385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q374 q384 (HeckeWeil.Money.weakenEq _ _ q111) :);
        have q404 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q390 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q397 q403) (HeckeWeil.Money.weakenEq _ _ q109) :); have q421 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q402 _ q408) q420 (HeckeWeil.Money.weakenEq _ _ q107) :); have q422 := (HeckeWeil.Money.stepLL _ _ _ q385 (HeckeWeil.Money.stepLL _ _ _ q404 q421) :); have q423 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q359 q369) q422 :); have q424 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q229 q284) (HeckeWeil.Money.stepLL _ _ _ q339 q423) :); have q430 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q419 _ q417) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q427 q429) (HeckeWeil.Money.weakenEq _ _ q106) :); have q528 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q516 q523 q120)
        (HeckeWeil.Money.payLe _ _ _ _ _ _ q524 q527 q118) :); have q536 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q522 _ q532) q535 q114 :); have q546 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q540 _ q539) q545 q112 :); have q553 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q540 _ q548) q552 q108 :); have q629 := (fun (q142 : 0 ≤ q48) =>
        have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q440 q443 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q48 1000000 999999 q142)) :); have q459 := (HeckeWeil.Money.DB.mulLogP _ _
        (HeckeWeil.Money.protectCut _ q458 q110 q142) :); have q460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q446 q452 (HeckeWeil.Money.weakenEq _ _ q459) :); have q471 := (HeckeWeil.Money.DB.evenPos _ 4
        (HeckeWeil.Money.protectCut _ q458 q110 q142) :); have q472 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q471 q117) :); have q473 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q463 q466) (HeckeWeil.Money.payLeft _ _ _ q438 _ q470) (HeckeWeil.Money.flipEq _ _ q472) :); have q474 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q430 q444)
        (HeckeWeil.Money.stepLL _ _ _ q460 q473) :); have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q478 (HeckeWeil.Money.payLeft _ _ _ q438 _ q484) (@HeckeWeil.Money.flipEq q101 _ (@HeckeWeil.Money.DB.mulLogP q63 q98
        (@HeckeWeil.Money.DB.mulPP q63 q98 q113 (HeckeWeil.Money.DB.mulPP _ _ q471 q117)))) :); have q491 := (HeckeWeil.Money.DB.mulPP _ _ q113 (HeckeWeil.Money.DB.mulPP _ _ q471 q117) :); have q492 := (HeckeWeil.Money.DB.Same.pos
        (HeckeWeil.Money.DB.scaleSame 0 1 q100) q491 :); have q493 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q492) :); have q494 := (HeckeWeil.Money.stepLL _ _ _ q485
        (HeckeWeil.Money.payLe _ _ _ _ _ _ q488 q490 q493) :); have q508 := (q53 q138 q116 (HeckeWeil.Money.protectCut _ q458 q110 q142) q115 :); have q509 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q508) :);
        have q529 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q503 q507 q509) q528 :); have q530 := (HeckeWeil.Money.stepLL _ _ _ q474 (HeckeWeil.Money.stepLL _ _ _ q494 q529) :);
        have q556 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 19451494400000000000000000000000000000000000000000000000000000000000000000000000000000000000000868419369147474456000 _) q555
        (HeckeWeil.Money.protectCut _ q458 q110 q142) :); have q562 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ _ q103
        (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q499 _ q103 q489)) (HeckeWeil.Money.payRight _ _ _ q561 _ q558)
        (HeckeWeil.Money.DB.logPosLt _ _ q492 q128) :); have q563 := (HeckeWeil.Money.stepLT _ _ _ q553 (HeckeWeil.Money.stepTT _ _ _ q556 q562) :); have q564 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q536 q546) q563 :); have q572 := (q56 q138 q132 q114 (HeckeWeil.Money.protectCut _ q458 q110 q142) :); have q573 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q561 _ q566)
        (HeckeWeil.Money.payRight _ _ _ q561 _ q571) (HeckeWeil.Money.DB.logPosLe _ _ q572 q127) :); have q590 := (HeckeWeil.Money.protectCut _ q589 (HeckeWeil.Money.protectCut _ q458 q110 q142) :); have q591 := (q59 q138 q132 q114
        (HeckeWeil.Money.protectCut _ q458 q110 q142) :); have q592 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q4) _ (@HeckeWeil.Money.Bridge.dyadic _ q4 q97 (HeckeWeil.Money.Bridge.right q4) 6) _ _ _
        (HeckeWeil.Money.Bridge.right q58) q590 q591 :); have q593 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q582 q584)
        (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q578 _ q581 q104
        (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 _ _ q178 q104
        (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025866758000000 q570 q534 q188 q104 q565))) q592 :);
        have q598 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q594 q597 (@HeckeWeil.Money.Bridge.cmpLe _ q26 q179 (@HeckeWeil.Money.Bridge.right q26) _ q4 q97 (HeckeWeil.Money.Bridge.right q4) q508 q105) :);
        have q611 := (q60 q140 q139 q138 q137 q136 q135 q134 q133 q132 q131 q126 q123 q122 q121 q111 q109 q107 q106 (HeckeWeil.Money.DB.rpQ _ 1000000 999999 q142) q459 q472 (HeckeWeil.Money.DB.mulLogP _ _ q491)
        (HeckeWeil.Money.DB.mulLogP _ _ q492) q125 q120 q114 q112 q108 (HeckeWeil.Money.protectCut _ q458 q110 q142) (HeckeWeil.Money.DB.logPosLt _ _ q492 q128) (HeckeWeil.Money.DB.logPosLe _ _ q572 q127) q592 :);
        have q612 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q610 2) q141 q611 :);
        have q613 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q596 _ q601) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q608 q609) q612 :); have q625 := (HeckeWeil.Money.stepLT _ _ _ q613
        (HeckeWeil.Money.payLt _ _ _ _ _ _ q620 q624 q124) :); have q626 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q573 q593) (HeckeWeil.Money.stepLT _ _ _ q598 q625) :); have q627 := (HeckeWeil.Money.stepLT _ _ _ q530
        (HeckeWeil.Money.stepTT _ _ _ q564 q626) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q424 q627) :) :); (HeckeWeil.Money.refuteLe _ _ q629 :)
      let q636 := q55 + q210
      let q637 := HeckeWeil.Money.scale 100 q26
      let q638 := q637 + HeckeWeil.Money.scale 100 q25
      let q639 := q636 + q638
      let q640 := q55 + q54
      have q641 := HeckeWeil.Money.payScale 1 1 q639 (q640 + q638) q48 (@HeckeWeil.Money.payLeft 1 _ _ _ q48 (@HeckeWeil.Money.payRight 1 q210 q54 q55 q48 (@HeckeWeil.Money.payLeaf 0 1 q48)))
      let q642 := HeckeWeil.Money.scale 200 q4
      let q643 := q642 + q210
      have q644 := HeckeWeil.Money.payScale 1 100 q639 (q643 + q638) q4 (@HeckeWeil.Money.payLeft 100 q636 _ q638 q4 (@HeckeWeil.Money.payLeft 100 q55 _ q210 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
      let q647 := HeckeWeil.Money.scale 0 q25
      let q648 := HeckeWeil.Money.scale 200 q26 + q647
      have q649 := HeckeWeil.Money.payRight _ _ _ q642 _ (HeckeWeil.Money.payLeaf 0 1 q48)
      have q651 := HeckeWeil.Money.payLeft _ _ _ q647 _ (HeckeWeil.Money.payLeaf 100 100 q26)
      let q652 := q642 + q54
      have q653 := HeckeWeil.Money.payZero 100 (q652 + (q637 + q647))
      have q659 := fun (q631 : q54 = q55) (q632 : q25 = q26) (q633 : 0 < q48) (q634 : q4 ≤ q25) => have q645 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q641 q644 (HeckeWeil.Money.weakenEq _ _ q631) :);
        have q646 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ q638 q643 q25 (@HeckeWeil.Money.payRight 100 _ _ q637 q25 (@HeckeWeil.Money.payLeaf 0 100 q25))) (@HeckeWeil.Money.payRight 100 _ _ q643 q26
        (@HeckeWeil.Money.payLeft 100 q637 _ _ q26 (@HeckeWeil.Money.payLeaf 100 100 q26))) (HeckeWeil.Money.weakenEq _ _ q632) :); have q650 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q643 + q648))
        (HeckeWeil.Money.payLeft _ _ _ q648 _ q649) q633 :); have q655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 q640 q652 _ q4 (@HeckeWeil.Money.payLeft 100 q55 q642 q54 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
        (@HeckeWeil.Money.payRight 100 _ q638 q640 q25 (@HeckeWeil.Money.payRight 100 q647 _ q637 q25 (@HeckeWeil.Money.payLeaf 0 100 q25))) q634 :); have q658 := (fun (q635 : q26 ≤ 0) => have q654 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q652 _ q651) q653 q635 :); have q656 := (HeckeWeil.Money.stepTL _ _ _ q650 (HeckeWeil.Money.stepLL _ _ _ q654 q655) :); have q657 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q645 q646) q656 :); (HeckeWeil.Money.crash _ q657 :) :); (HeckeWeil.Money.refuteLe _ _ q658 :)
      let q665 := HeckeWeil.Money.scale 1 q58 + HeckeWeil.Money.scale 1 q57
      let q666 := q636 + q665
      have q667 := HeckeWeil.Money.payScale 1 100 q666 (q643 + q665) q4 (@HeckeWeil.Money.payLeft 100 q636 q643 _ q4 (@HeckeWeil.Money.payLeft 100 q55 q642 q210 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
      have q675 := fun (q660 : q54 = q55) (q661 : q57 = q55) (q662 : q57 ≤ q58) (q663 : 0 < q48) => have q668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 1 _ _ q48 (@HeckeWeil.Money.payLeft 1 q636 q640 _ q48
        (@HeckeWeil.Money.payRight 1 q210 q54 q55 q48 (HeckeWeil.Money.payLeaf 0 1 q48)))) q667 (HeckeWeil.Money.weakenEq _ _ q660) :); have q669 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q667 (@HeckeWeil.Money.payRight 1 q665 _ q636 q57
        (@HeckeWeil.Money.payRight 1 _ _ _ q57 (@HeckeWeil.Money.payLeaf 1 1 q57))) (HeckeWeil.Money.flipEq _ _ q661) :); have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q665 _ q636 q57
        (@HeckeWeil.Money.payRight 1 _ _ _ q57 (@HeckeWeil.Money.payLeaf 1 1 q57))) (@HeckeWeil.Money.payRight 1 q665 _ q636 q58 (@HeckeWeil.Money.payLeft 1 _ _ _ q58 (@HeckeWeil.Money.payLeaf 1 1 q58))) q662 :); have q674 := (fun
        (q664 : q58 ≤ 0) => have q671 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q665 _ q640 q58 (@HeckeWeil.Money.payLeft 1 _ _ _ q58 (@HeckeWeil.Money.payLeaf 1 1 q58))) (@HeckeWeil.Money.payZero 1 _) q664 :);
        have q672 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q48 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q636 q640 _ q48 (@HeckeWeil.Money.payRight 1 q210 q54 q55 q48
        (HeckeWeil.Money.payLeaf 0 1 q48))) q663) q671 :); have q673 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q668 q669) (HeckeWeil.Money.stepLT _ _ _ q670 q672) :); (HeckeWeil.Money.crash _ q673 :) :);
        (HeckeWeil.Money.refuteLe _ _ q674 :)
      let q681 := HeckeWeil.Money.scale 25 q57
      let q682 := HeckeWeil.Money.scale 25 q58 + q681
      let q683 := HeckeWeil.Money.scale 2500 q4 + q210 + q682
      let q684 := HeckeWeil.Money.scale 9 q48
      let q685 := HeckeWeil.Money.scale 2500 q4 + q684 + q682
      have q686 := HeckeWeil.Money.payScale 9 1 q683 q685 q48 (@HeckeWeil.Money.payLeft 9 _ _ _ q48 (@HeckeWeil.Money.payRight 9 q210 _ _ q48 (@HeckeWeil.Money.payLeaf 0 9 q48)))
      let q687 := HeckeWeil.Money.scale 3400 q4 + q210 + q682
      have q688 := HeckeWeil.Money.payScale 9 100 q683 q687 q4 (@HeckeWeil.Money.payLeft 900 _ _ q682 q4 (@HeckeWeil.Money.payLeft 900 _ _ q210 q4 (@HeckeWeil.Money.payLeaf 2500 900 q4)))
      let q690 := HeckeWeil.Money.scale 900 q4
      let q691 := q690 + q210
      have q692 := HeckeWeil.Money.payScale 25 100 (q691 + q682) q687 q4 (@HeckeWeil.Money.payLeft 2500 _ _ q682 q4 (@HeckeWeil.Money.payLeft 2500 _ _ q210 q4 (@HeckeWeil.Money.payLeaf 900 2500 q4)))
      have q694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 q58) _ (HeckeWeil.Money.payLeaf 25 25 q57)
      have q695 := HeckeWeil.Money.payLeft _ _ _ q681 _ (HeckeWeil.Money.payLeaf 25 25 q58)
      let q696 := HeckeWeil.Money.scale 50 q58 + q681
      have q697 := HeckeWeil.Money.payRight 25 q682 q696 q691 q58 q695
      have q699 := HeckeWeil.Money.payRight _ _ _ q690 _ (HeckeWeil.Money.payLeaf 0 9 q48)
      have q701 := HeckeWeil.Money.payScale 25 64 (q690 + q684 + q682) q685 q4 (@HeckeWeil.Money.payLeft 1600 _ _ q682 q4 (@HeckeWeil.Money.payLeft 1600 q690 _ q684 q4 (@HeckeWeil.Money.payLeaf 900 1600 q4)))
      have q706 := fun (q676 : q54 = q55) (q677 : q57 = q55) (q678 : q57 ≤ q58) (q679 : 0 < q48) => have q689 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q686 q688 (HeckeWeil.Money.weakenEq _ _ q676) :);
        have q693 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q692 (@HeckeWeil.Money.payRight 25 q682 _ q691 q57 (@HeckeWeil.Money.payRight 25 q681 _ _ q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) (HeckeWeil.Money.flipEq _ _ q677) :);
        have q698 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q691 _ q694) q697 q678 :); have q700 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 (q691 + q696))
        (HeckeWeil.Money.payLeft _ _ _ q696 _ q699) q679 :); have q705 := (fun (q680 : q58 ≤ HeckeWeil.Money.scale 64 q4) => have q702 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q682 q696 _ q58 q695) q701 q680 :);
        have q703 := (HeckeWeil.Money.stepLT _ _ _ q698 (HeckeWeil.Money.stepTL _ _ _ q700 q702) :); have q704 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q689 q693) q703 :); (HeckeWeil.Money.crash _ q704 :) :);
        (HeckeWeil.Money.refuteLe _ _ q705 :)
      let q740 := HeckeWeil.Money.scale 40512 q64
      have q741 := HeckeWeil.Money.payLeft _ _ _ q740 _ (HeckeWeil.Money.payLeaf 0 40512 q62)
      have q742 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567769028524 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q741
      let q743 := HeckeWeil.Money.scale 1539099494400000 q4
      let q744 := HeckeWeil.Money.scale 20406257131 1 + q743
      let q745 := HeckeWeil.Money.scale 15390994944000 q48
      let q746 := q745 + HeckeWeil.Money.scale 16204800000000 q58
      let q747 := q744 + q746
      let q748 := HeckeWeil.Money.scale 81024000000 q97
      let q749 := HeckeWeil.Money.scale 81024162048 q67
      let q750 := q748 + q749
      let q751 := HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 40512 q66
      let q752 := HeckeWeil.Money.scale 40512 q99
      let q753 := HeckeWeil.Money.scale 40512 q84 + q752
      let q754 := HeckeWeil.Money.scale 40512 q101
      let q755 := q754 + HeckeWeil.Money.scale 40512 q103
      let q756 := q753 + q755
      let q757 := q750 + q751 + q756
      have q758 := HeckeWeil.Money.payLeft _ _ _ q757 _ (HeckeWeil.Money.payRight _ _ _ q747 _ q742)
      let q759 := HeckeWeil.Money.scale 40512 q70
      let q760 := HeckeWeil.Money.scale 40512 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q759
      let q761 := HeckeWeil.Money.scale 40512 q88
      let q762 := HeckeWeil.Money.scale 40512 q87 + q761
      let q763 := HeckeWeil.Money.scale 40512 q74
      let q764 := HeckeWeil.Money.scale 40512 q79
      let q765 := HeckeWeil.Money.scale 40512 q77 + q764
      let q766 := q763 + HeckeWeil.Money.scale 81024 q75 + q765
      let q767 := q760 + q762 + q766
      let q768 := HeckeWeil.Money.scale 40512 q92
      let q769 := HeckeWeil.Money.scale 40512 q83 + q768
      let q770 := HeckeWeil.Money.scale 40512 q91
      let q771 := HeckeWeil.Money.scale 15390994944000 q57
      let q772 := q769 + (q770 + q771)
      let q773 := HeckeWeil.Money.scale 81024000000 q96
      let q774 := HeckeWeil.Money.scale 81024000000 q104 + q773
      let q775 := HeckeWeil.Money.scale 81024 q80 + (HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
      let q776 := q774 + q775
      let q777 := q772 + q776
      let q778 := q767 + q777
      let q779 := HeckeWeil.Money.scale 567769028524 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + (HeckeWeil.Money.scale 0 q62 + q740)
      have q780 := HeckeWeil.Money.payLeft _ _ _ q779 _ (@HeckeWeil.Money.payRight 3565056000 q746 _ q744 q58 (@HeckeWeil.Money.payRight 3565056000 _ _ q745 q58 (@HeckeWeil.Money.payLeaf 16204800000000 3565056000 q58)))
      have q781 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payLeft _ _ _ q757 _ q780)
      let q782 := HeckeWeil.Money.scale 16208365056000 q58
      let q783 := q744 + (q745 + q782)
      have q784 := HeckeWeil.Money.payScale 40512 88000 (q747 + q779 + q757 + q778) (q783 + q779 + q757 + q778) q58 q781
      have q786 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 40512 _ _ q778 q62 (@HeckeWeil.Money.payLeft 40512 _ _ q757 q62 (@HeckeWeil.Money.payRight 40512 q779 _ q783 q62 q742)))
      let q787 := HeckeWeil.Money.scale 40512 q62
      have q788 := HeckeWeil.Money.payRight _ _ _ q787 _ (HeckeWeil.Money.payLeaf 40512 40512 q64)
      have q789 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567769028524 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q788
      have q790 := HeckeWeil.Money.payLeft _ _ _ q757 _ (HeckeWeil.Money.payRight _ _ _ q783 _ q789)
      have q792 := HeckeWeil.Money.payLeft _ _ _ q782 _ (HeckeWeil.Money.payLeaf 0 15390994944000 q48)
      let q793 := q787 + HeckeWeil.Money.scale 81024 q64
      let q794 := HeckeWeil.Money.scale 567769028524 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q793
      have q795 := HeckeWeil.Money.payLeft _ _ _ q794 _ (HeckeWeil.Money.payRight _ _ _ q744 _ q792)
      have q796 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payLeft _ _ _ q757 _ q795)
      let q797 := q210 + q782
      let q798 := q744 + q797 + q794 + q757 + q778
      have q799 := HeckeWeil.Money.payScale 15390994944000 1 q798 (q783 + q794 + q757 + q778) q48 q796
      have q800 := HeckeWeil.Money.payLeft _ _ _ q794 _ (@HeckeWeil.Money.payLeft 1539099494400000 q744 _ q797 q4 (@HeckeWeil.Money.payRight 1539099494400000 q743 _ _ q4 (@HeckeWeil.Money.payLeaf 1539099494400000 1539099494400000 q4)))
      have q801 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payLeft _ _ _ q757 _ q800)
      let q802 := HeckeWeil.Money.scale 20406257131 1 + HeckeWeil.Money.scale 3078198988800000 q4
      let q803 := q802 + q797 + q794
      let q804 := q803 + q757 + q778
      have q805 := HeckeWeil.Money.payScale 15390994944000 100 q798 q804 q4 q801
      have q807 := HeckeWeil.Money.payLeft _ _ _ q756 _ (@HeckeWeil.Money.payLeft 162048 _ q750 q751 q67 (@HeckeWeil.Money.payRight 162048 _ q749 q748 q67 (@HeckeWeil.Money.payLeaf 81024000000 162048 q67)))
      have q808 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payRight _ _ _ q803 _ q807)
      let q809 := q748 + HeckeWeil.Money.scale 81024000000 q67
      have q810 := HeckeWeil.Money.payScale 40512 4 (q803 + (q809 + q751 + q756) + q778) q804 q67 q808
      have q811 := HeckeWeil.Money.payLeft _ _ _ q756 _ (@HeckeWeil.Money.payRight 40512 q751 _ q809 q66 (@HeckeWeil.Money.payRight 40512 _ _ _ q66 (@HeckeWeil.Money.payLeaf 40512 40512 q66)))
      have q812 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payRight _ _ _ q803 _ q811)
      have q815 := HeckeWeil.Money.payLeft _ _ _ q766 _ (@HeckeWeil.Money.payLeft 40512 _ q760 q762 q70 (@HeckeWeil.Money.payRight 40512 q236 q759 _ q70 (@HeckeWeil.Money.payLeaf 0 40512 q70)))
      let q816 := HeckeWeil.Money.scale 81024 q66
      let q817 := HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q816
      let q818 := q803 + (q809 + q817 + q756)
      have q819 := HeckeWeil.Money.payRight _ _ _ q818 _ (HeckeWeil.Money.payLeft _ _ _ q777 _ q815)
      have q820 := HeckeWeil.Money.payLeft _ _ _ q756 _ (@HeckeWeil.Money.payLeft 81024 q809 _ q817 q67 (@HeckeWeil.Money.payRight 81024 _ _ q748 q67 (@HeckeWeil.Money.payLeaf 81024000000 81024 q67)))
      let q821 := HeckeWeil.Money.scale 40512 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q236 + q762
      let q822 := q821 + q766 + q777
      have q823 := HeckeWeil.Money.payLeft _ _ _ q822 _ (HeckeWeil.Money.payRight _ _ _ q803 _ q820)
      let q824 := q748 + HeckeWeil.Money.scale 81024081024 q67
      let q825 := q824 + q817 + q756
      let q826 := q803 + q825
      let q827 := q826 + q822
      have q828 := HeckeWeil.Money.payScale 40512 2 (q818 + q822) q827 q67 q823
      have q830 := HeckeWeil.Money.payRight _ _ _ q763 _ (HeckeWeil.Money.payLeaf 0 81024 q75)
      have q831 := HeckeWeil.Money.payRight _ _ _ q821 _ (HeckeWeil.Money.payLeft _ _ _ q765 _ q830)
      have q832 := HeckeWeil.Money.payRight _ _ _ q826 _ (HeckeWeil.Money.payLeft _ _ _ q777 _ q831)
      let q833 := q763 + q249
      let q834 := q833 + q765
      have q835 := HeckeWeil.Money.payScale 40512 2 (q826 + (q821 + q834 + q777)) q827 q75 q832
      have q836 := HeckeWeil.Money.payRight _ _ _ q821 _ (@HeckeWeil.Money.payLeft 40512 q833 _ q765 q74 (@HeckeWeil.Money.payLeft 40512 q763 _ q249 q74 (@HeckeWeil.Money.payLeaf 40512 40512 q74)))
      have q837 := HeckeWeil.Money.payRight _ _ _ q826 _ (HeckeWeil.Money.payLeft _ _ _ q777 _ q836)
      have q839 := HeckeWeil.Money.payLeft _ _ _ q764 _ (HeckeWeil.Money.payLeaf 0 40512 q77)
      have q840 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81024 q74 + q249) _ q839
      have q841 := HeckeWeil.Money.payLeft _ _ _ q777 _ (HeckeWeil.Money.payRight _ _ _ q821 _ q840)
      have q842 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payLeaf 40512 40512 q74)
      let q843 := q258 + q764
      have q844 := HeckeWeil.Money.payRight _ _ _ q821 _ (HeckeWeil.Money.payLeft _ _ _ q843 _ q842)
      have q845 := HeckeWeil.Money.payRight _ _ _ q826 _ (HeckeWeil.Money.payLeft _ _ _ q777 _ q844)
      have q847 := HeckeWeil.Money.payRight _ _ _ q258 _ (HeckeWeil.Money.payLeaf 0 40512 q79)
      have q848 := HeckeWeil.Money.payRight _ _ _ q821 _ (HeckeWeil.Money.payRight _ _ _ q833 _ q847)
      have q849 := HeckeWeil.Money.payRight _ _ _ q826 _ (HeckeWeil.Money.payLeft _ _ _ q777 _ q848)
      have q850 := HeckeWeil.Money.payLeft _ _ _ q794 _ (@HeckeWeil.Money.payRight 810240000000 q797 _ q802 q58 (@HeckeWeil.Money.payRight 810240000000 q782 _ q210 q58 (@HeckeWeil.Money.payLeaf 16208365056000 810240000000 q58)))
      let q851 := q833 + q266
      let q852 := q821 + q851
      let q853 := q852 + q777
      have q854 := HeckeWeil.Money.payLeft _ _ _ q853 _ (HeckeWeil.Money.payLeft _ _ _ q825 _ q850)
      let q855 := q210 + HeckeWeil.Money.scale 17018605056000 q58
      let q856 := q802 + q855 + q794 + q825 + q853
      have q857 := HeckeWeil.Money.payScale 40512 20000000 (q826 + q853) q856 q58 q854
      have q860 := HeckeWeil.Money.payLeaf 1539099494400000 1539099494400000 q4
      have q861 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20406257131 1) _ q860
      have q862 := HeckeWeil.Money.payLeft _ _ _ q794 _ (HeckeWeil.Money.payLeft _ _ _ q855 _ q861)
      have q863 := HeckeWeil.Money.payLeft _ _ _ q853 _ (HeckeWeil.Money.payLeft _ _ _ q825 _ q862)
      let q864 := q744 + q855 + q794 + q825
      have q865 := HeckeWeil.Money.payScale 15390994944000 100 (q864 + q853) q856 q4 q863
      have q866 := HeckeWeil.Money.payLeft _ _ _ q776 _ (@HeckeWeil.Money.payRight 15390994944000 _ _ q769 q57 (@HeckeWeil.Money.payRight 15390994944000 q771 _ q770 q57 (@HeckeWeil.Money.payLeaf 15390994944000 15390994944000 q57)))
      have q867 := HeckeWeil.Money.payRight _ _ _ q864 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q866)
      have q869 := HeckeWeil.Money.payLeft _ _ _ q794 _ (@HeckeWeil.Money.payRight 16204800000000 _ q855 q744 q58 (@HeckeWeil.Money.payRight 16204800000000 _ _ q210 q58 (@HeckeWeil.Money.payLeaf 813805056000 16204800000000 q58)))
      let q870 := HeckeWeil.Money.scale 30781989888000 q57
      let q871 := q770 + q870
      let q872 := q769 + q871
      let q873 := q852 + (q872 + q776)
      have q874 := HeckeWeil.Money.payLeft _ _ _ q873 _ (HeckeWeil.Money.payLeft _ _ _ q825 _ q869)
      let q875 := q210 + HeckeWeil.Money.scale 813805056000 q58
      let q876 := q744 + q875
      let q877 := q876 + q794 + q825
      have q878 := HeckeWeil.Money.payScale 81024 200000000 (q877 + q873) (q864 + q873) q58 q874
      have q879 := HeckeWeil.Money.payRight _ _ _ q872 _ (@HeckeWeil.Money.payRight 81024 q775 _ q774 q80 (@HeckeWeil.Money.payLeft 81024 _ _ _ q80 (@HeckeWeil.Money.payLeaf 81024 81024 q80)))
      have q880 := HeckeWeil.Money.payRight _ _ _ q877 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q879)
      have q882 := HeckeWeil.Money.payLeaf 40512 81023959488 (Real.log 1)
      have q883 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567769028524 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q882
      have q884 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q793 _ q883)
      let q885 := HeckeWeil.Money.scale 162048 q80
      let q886 := q885 + (HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
      let q887 := q872 + (q774 + q886)
      let q888 := q852 + q887
      have q889 := HeckeWeil.Money.payLeft _ _ _ q888 _ (HeckeWeil.Money.payLeft _ _ _ q825 _ q884)
      have q891 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567769069036 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 40512 (Real.log 1))
      have q892 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q793 _ q891)
      have q893 := HeckeWeil.Money.payLeft _ _ _ q888 _ (HeckeWeil.Money.payLeft _ _ _ q825 _ q892)
      have q894 := HeckeWeil.Money.payLeaf 567769028524 40512 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q895 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40512 (Real.log 1)) _ q894
      have q896 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q793 _ q895)
      have q897 := HeckeWeil.Money.payLeft _ _ _ q888 _ (HeckeWeil.Money.payLeft _ _ _ q825 _ q896)
      have q898 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q893 (HeckeWeil.Money.payNeg _ _ _ _ q897)
      have q899 := HeckeWeil.Money.payLeaf 40512 40512 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      have q900 := HeckeWeil.Money.payLeft _ _ _ q762 _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q899)
      have q901 := HeckeWeil.Money.payLeft _ _ _ q887 _ (HeckeWeil.Money.payLeft _ _ _ q851 _ q900)
      let q902 := q876 + (HeckeWeil.Money.scale 567769069036 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q793)
      have q903 := HeckeWeil.Money.payRight _ _ _ (q902 + q825) _ q901
      have q906 := HeckeWeil.Money.payLeft _ _ _ q756 _ (@HeckeWeil.Money.payRight 81024000000 _ q817 q824 _ (@HeckeWeil.Money.payLeft 81024000000 _ _ q816 _ (@HeckeWeil.Money.payLeaf 0 81024000000 _)))
      let q907 := HeckeWeil.Money.scale 81024 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q236
      let q908 := q907 + q762
      let q909 := q908 + q851
      let q910 := q909 + q887
      have q911 := HeckeWeil.Money.payLeft _ _ _ q910 _ (HeckeWeil.Money.payRight _ _ _ q902 _ q906)
      have q912 := HeckeWeil.Money.payLeaf 81024000000 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have q913 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q912
      have q914 := HeckeWeil.Money.payRight _ _ _ q774 _ (HeckeWeil.Money.payRight _ _ _ q885 _ q913)
      have q915 := HeckeWeil.Money.payRight _ _ _ q909 _ (HeckeWeil.Money.payRight _ _ _ q872 _ q914)
      let q916 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q816
      let q917 := q824 + q916
      let q918 := q917 + q756
      let q919 := q902 + q918
      let q920 := q885 + (HeckeWeil.Money.scale 162048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
      let q921 := q774 + q920
      let q922 := q909 + (q872 + q921)
      let q923 := q919 + q922
      have q924 := HeckeWeil.Money.payScale 81024000000 1 (q919 + q910) q923 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q919 _ q915)
      have q925 := HeckeWeil.Money.payLeaf 81024000000 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
      have q926 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 162048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q925
      have q927 := HeckeWeil.Money.payRight _ _ _ q774 _ (HeckeWeil.Money.payRight _ _ _ q885 _ q926)
      have q928 := HeckeWeil.Money.payRight _ _ _ q909 _ (HeckeWeil.Money.payRight _ _ _ q872 _ q927)
      have q929 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q924 (HeckeWeil.Money.payRight _ _ _ q919 _ q928)
      have q931 := HeckeWeil.Money.payLeaf 567769069036 162048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q932 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q931
      have q933 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q793 _ q932)
      have q934 := HeckeWeil.Money.payLeft _ _ _ q922 _ (HeckeWeil.Money.payLeft _ _ _ q918 _ q933)
      have q935 := HeckeWeil.Money.payScale 81024000000 2 q923 (q876 + (HeckeWeil.Money.scale 729817069036 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q793) + q918 + q922) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) q934
      have q936 := HeckeWeil.Money.payLeaf 0 81024000000 (Real.log 1)
      have q937 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 729817069036 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q936
      have q938 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q793 _ q937)
      have q939 := HeckeWeil.Money.payLeft _ _ _ q922 _ (HeckeWeil.Money.payLeft _ _ _ q918 _ q938)
      have q941 := HeckeWeil.Money.payLeft _ _ _ q921 _ (@HeckeWeil.Money.payLeft 40512 _ q769 q871 q83 (@HeckeWeil.Money.payLeft 40512 q376 _ q768 q83 (@HeckeWeil.Money.payLeaf 0 40512 q83)))
      let q942 := q876 + (HeckeWeil.Money.scale 729817069036 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q793)
      let q943 := q942 + q918
      have q944 := HeckeWeil.Money.payRight _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q909 _ q941)
      have q945 := HeckeWeil.Money.payRight _ _ _ q917 _ (@HeckeWeil.Money.payLeft 40512 q753 _ q755 q84 (@HeckeWeil.Money.payLeft 40512 _ _ q752 q84 (@HeckeWeil.Money.payLeaf 40512 40512 q84)))
      let q946 := q833 + q843
      let q947 := q376 + q768
      let q948 := q947 + q871 + q921
      have q949 := HeckeWeil.Money.payLeft _ _ _ (q908 + q946 + q948) _ (HeckeWeil.Money.payRight _ _ _ q942 _ q945)
      have q950 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40512 _ _ q943 q79 (@HeckeWeil.Money.payLeft 40512 q909 _ _ q79 (@HeckeWeil.Money.payRight 40512 q851 _ q908 q79
        (HeckeWeil.Money.payRight _ _ _ q833 _ q847)))) q949
      have q952 := HeckeWeil.Money.payLeft _ _ _ q761 _ (HeckeWeil.Money.payLeaf 0 40512 q87)
      have q953 := HeckeWeil.Money.payLeft _ _ _ q946 _ (HeckeWeil.Money.payRight _ _ _ q907 _ q952)
      let q954 := HeckeWeil.Money.scale 81024 q84 + q752 + q755
      let q955 := q917 + q954
      let q956 := q942 + q955
      have q957 := HeckeWeil.Money.payRight _ _ _ q956 _ (HeckeWeil.Money.payLeft _ _ _ q948 _ q953)
      have q958 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81024 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 40512 q70)
      let q959 := q395 + q761
      have q960 := HeckeWeil.Money.payLeft _ _ _ q946 _ (HeckeWeil.Money.payLeft _ _ _ q959 _ q958)
      have q961 := HeckeWeil.Money.payRight _ _ _ q956 _ (HeckeWeil.Money.payLeft _ _ _ q948 _ q960)
      have q962 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payLeaf 40512 40512 q88)
      let q963 := HeckeWeil.Money.scale 81024 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q759
      have q964 := HeckeWeil.Money.payLeft _ _ _ q946 _ (HeckeWeil.Money.payRight _ _ _ q963 _ q962)
      have q965 := HeckeWeil.Money.payRight _ _ _ q956 _ (HeckeWeil.Money.payLeft _ _ _ q948 _ q964)
      have q969 := HeckeWeil.Money.payLeft _ _ _ q921 _ (@HeckeWeil.Money.payRight 40512 _ q871 q947 q91 (@HeckeWeil.Money.payLeft 40512 q412 q770 q870 q91 (@HeckeWeil.Money.payLeaf 0 40512 q91)))
      let q970 := q395 + HeckeWeil.Money.scale 81024 q88
      let q971 := q963 + q970
      let q972 := q971 + q946
      have q973 := HeckeWeil.Money.payRight _ _ _ q956 _ (HeckeWeil.Money.payRight _ _ _ q972 _ q969)
      have q974 := HeckeWeil.Money.payLeaf 729817069036 40512 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q975 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q974
      have q976 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q793 _ q975)
      let q977 := q412 + q870
      let q978 := q947 + q977 + q921
      have q979 := HeckeWeil.Money.payLeft _ _ _ (q972 + q978) _ (HeckeWeil.Money.payLeft _ _ _ q955 _ q976)
      have q980 := HeckeWeil.Money.payLeft _ _ _ q921 _ (@HeckeWeil.Money.payLeft 40512 q947 _ q977 q92 (@HeckeWeil.Money.payRight 40512 q768 _ q376 q92 (@HeckeWeil.Money.payLeaf 40512 40512 q92)))
      let q981 := q876 + (HeckeWeil.Money.scale 729817109548 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q793)
      let q982 := q981 + q955
      have q983 := HeckeWeil.Money.payRight _ _ _ q982 _ (HeckeWeil.Money.payRight _ _ _ q972 _ q980)
      have q985 := HeckeWeil.Money.payRight _ _ _ q982 _ (@HeckeWeil.Money.payLeft 40512 q972 _ q978 q77 (@HeckeWeil.Money.payRight 40512 q946 q834 q971 q77 (@HeckeWeil.Money.payRight 40512 q843 q765 q833 q77 q839)))
      have q986 := HeckeWeil.Money.payLeft _ _ _ q977 _ (@HeckeWeil.Money.payLeft 40512 q376 _ q768 q83 (@HeckeWeil.Money.payLeaf 0 40512 q83))
      let q987 := q971 + q834
      have q988 := HeckeWeil.Money.payRight _ _ _ q987 _ (HeckeWeil.Money.payLeft _ _ _ q921 _ q986)
      have q989 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q985 (HeckeWeil.Money.payRight _ _ _ q982 _ q988)
      let q991 := q769 + q977
      have q992 := HeckeWeil.Money.payRight _ _ _ q991 _ (@HeckeWeil.Money.payLeft 81024000000 _ q774 q920 q96 (@HeckeWeil.Money.payRight 81024000000 q435 q773 _ q96 (@HeckeWeil.Money.payLeaf 0 81024000000 q96)))
      have q993 := HeckeWeil.Money.payRight _ _ _ q982 _ (HeckeWeil.Money.payRight _ _ _ q987 _ q992)
      let q994 := HeckeWeil.Money.scale 81024000000 q104 + q435
      let q995 := q991 + (q994 + q920)
      let q996 := q987 + q995
      let q997 := q982 + q996
      have q998 := HeckeWeil.Money.payScale 81024 1000000 q997 (q982 + (q987 + (q991 + q921))) q96 q993
      have q999 := HeckeWeil.Money.payLeft _ _ _ q954 _ (@HeckeWeil.Money.payLeft 81024081024 q824 _ q916 q67 (@HeckeWeil.Money.payRight 81024081024 _ _ q748 q67 (@HeckeWeil.Money.payLeaf 81024081024 81024081024 q67)))
      have q1000 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q981 _ q999)
      have q1001 := HeckeWeil.Money.payScale 81024 1000001 q997 (q981 + (q748 + HeckeWeil.Money.scale 162048162048 q67 + q916 + q954) + q996) q67 q1000
      have q1003 := HeckeWeil.Money.payLeft _ _ _ q954 _ (@HeckeWeil.Money.payLeft 81024000000 q750 _ q916 q67 (@HeckeWeil.Money.payRight 81024000000 q749 _ q748 q67 (@HeckeWeil.Money.payLeaf 81024162048 81024000000 q67)))
      have q1004 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q981 _ q1003)
      have q1005 := HeckeWeil.Money.payLeaf 0 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      have q1006 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payLeft _ _ _ q816 _ q1005)
      have q1007 := HeckeWeil.Money.payLeft 81024000000 (q750 + q916) (q750 + q817) q954 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) q1006
      have q1008 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q981 _ q1007)
      have q1009 := HeckeWeil.Money.payLeft _ _ _ q954 _ (@HeckeWeil.Money.payLeft 81024000000 q750 _ q817 q97 (@HeckeWeil.Money.payLeft 81024000000 q748 _ q749 q97 (@HeckeWeil.Money.payLeaf 81024000000 81024000000 q97)))
      have q1010 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q981 _ q1009)
      have q1013 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 40512 40512 q66)
      let q1014 := HeckeWeil.Money.scale 162048000000 q97 + q749
      have q1015 := HeckeWeil.Money.payLeft _ _ _ q756 _ (HeckeWeil.Money.payRight _ _ _ q1014 _ q1013)
      have q1016 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q981 _ q1015)
      have q1017 := HeckeWeil.Money.payRight _ _ _ (q1014 + q817) _ (@HeckeWeil.Money.payLeft 40512 q753 _ q755 q84 (@HeckeWeil.Money.payLeft 40512 _ _ q752 q84 (@HeckeWeil.Money.payLeaf 40512 40512 q84)))
      have q1018 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q981 _ q1017)
      let q1019 := q1014 + q751
      have q1020 := HeckeWeil.Money.payRight _ _ _ q1019 _ (@HeckeWeil.Money.payLeft 40512 q753 _ q755 q99 (@HeckeWeil.Money.payRight 40512 q752 _ _ q99 (@HeckeWeil.Money.payLeaf 40512 40512 q99)))
      have q1021 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q981 _ q1020)
      have q1023 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 729817109548 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q788
      let q1024 := q1019 + q756
      have q1025 := HeckeWeil.Money.payLeft _ _ _ q1024 _ (HeckeWeil.Money.payRight _ _ _ q876 _ q1023)
      have q1026 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q996 _ q1025) q1021
      have q1027 := HeckeWeil.Money.payRight _ _ _ q1019 _ (@HeckeWeil.Money.payRight 40512 q755 _ q753 q101 (@HeckeWeil.Money.payLeft 40512 q754 _ _ q101 (@HeckeWeil.Money.payLeaf 40512 40512 q101)))
      let q1028 := q787 + q740
      let q1029 := HeckeWeil.Money.scale 729817109548 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q1028
      let q1030 := q876 + q1029
      have q1031 := HeckeWeil.Money.payLeft _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q1030 _ q1027)
      have q1033 := HeckeWeil.Money.payLeft _ _ _ q995 _ (@HeckeWeil.Money.payLeft 40512 _ q971 q834 _ (@HeckeWeil.Money.payLeft 40512 q760 q963 q970 _ (@HeckeWeil.Money.payLeft 40512 _ _ q759 _ q899)))
      have q1034 := HeckeWeil.Money.payRight _ _ _ (q1030 + q1024) _ q1033
      have q1035 := HeckeWeil.Money.payRight _ _ _ q1019 _ (@HeckeWeil.Money.payRight 40512 q755 _ q753 q103 (@HeckeWeil.Money.payRight 40512 _ _ q754 q103 (@HeckeWeil.Money.payLeaf 40512 40512 q103)))
      let q1036 := q760 + q970
      let q1037 := q1036 + q834
      let q1038 := q1037 + q995
      have q1039 := HeckeWeil.Money.payLeft _ _ _ q1038 _ (HeckeWeil.Money.payRight _ _ _ q1030 _ q1035)
      have q1041 := HeckeWeil.Money.payLeft _ _ _ q1029 _ (@HeckeWeil.Money.payLeft 20406257131 _ q744 q875 _ (@HeckeWeil.Money.payLeft 20406257131 _ _ q743 _ (@HeckeWeil.Money.payLeaf 0 20406257131 _)))
      let q1042 := q1019 + (q753 + (q754 + HeckeWeil.Money.scale 81024 q103))
      have q1043 := HeckeWeil.Money.payLeft _ _ _ q1038 _ (HeckeWeil.Money.payLeft _ _ _ q1042 _ q1041)
      let q1044 := HeckeWeil.Money.scale 0 1 + q743
      let q1045 := q1044 + q875
      let q1046 := q1045 + q1029 + q1042 + q1038
      have q1047 := HeckeWeil.Money.payScale 2944201 6931 q1046 (q1030 + q1042 + q1038) 1 q1043
      have q1048 := HeckeWeil.Money.payLeaf 729817109548 29442010000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1049 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q1048
      have q1050 := HeckeWeil.Money.payRight _ _ _ q1045 _ (HeckeWeil.Money.payLeft _ _ _ q1028 _ q1049)
      have q1051 := HeckeWeil.Money.payLeft _ _ _ q1038 _ (HeckeWeil.Money.payLeft _ _ _ q1042 _ q1050)
      let q1052 := q1045 + (HeckeWeil.Money.scale 759259119548 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q1028) + q1042
      let q1053 := q1052 + q1038
      have q1054 := HeckeWeil.Money.payScale 2944201 10000 q1046 q1053 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1051
      have q1057 := HeckeWeil.Money.payRight _ _ _ q1052 _ (@HeckeWeil.Money.payRight 81024000000 _ q995 q1037 _ (@HeckeWeil.Money.payRight 81024000000 _ _ q991 _ (@HeckeWeil.Money.payRight 81024000000 q886 q920 q994 _
        (HeckeWeil.Money.payRight _ _ _ q885 _ q913))))
      let q1058 := q994 + q886
      let q1059 := q1037 + (q991 + q1058)
      let q1060 := q1052 + q1059
      have q1061 := HeckeWeil.Money.payScale 19781250 4096 q1060 q1053 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1057
      have q1062 := HeckeWeil.Money.payLeaf 759259119548 376278937500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1063 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q1062
      have q1064 := HeckeWeil.Money.payRight _ _ _ q1045 _ (HeckeWeil.Money.payLeft _ _ _ q1028 _ q1063)
      have q1065 := HeckeWeil.Money.payLeft _ _ _ q1059 _ (HeckeWeil.Money.payLeft _ _ _ q1042 _ q1064)
      let q1066 := HeckeWeil.Money.scale 1135538057048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q1028
      let q1067 := q1045 + q1066 + q1042
      have q1068 := HeckeWeil.Money.payScale 19781250 19022 q1060 (q1067 + q1059) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1065
      have q1070 := HeckeWeil.Money.payLeft _ _ _ q1058 _ (@HeckeWeil.Money.payRight 15390994944000 _ q977 q769 q57 (@HeckeWeil.Money.payRight 15390994944000 q771 q870 q412 q57 (@HeckeWeil.Money.payLeaf 15390994944000 15390994944000 q57)))
      have q1071 := HeckeWeil.Money.payRight _ _ _ q1067 _ (HeckeWeil.Money.payRight _ _ _ q1037 _ q1070)
      have q1072 := HeckeWeil.Money.payLeft _ _ _ q1066 _ (@HeckeWeil.Money.payRight 15390994944000 q875 _ q1044 q58 (@HeckeWeil.Money.payRight 15390994944000 _ _ q210 q58 (@HeckeWeil.Money.payLeaf 813805056000 15390994944000 q58)))
      let q1073 := q769 + (q412 + q771)
      have q1074 := HeckeWeil.Money.payLeft _ _ _ (q1037 + (q1073 + q1058)) _ (HeckeWeil.Money.payLeft _ _ _ q1042 _ q1072)
      have q1076 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 81024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
        (HeckeWeil.Money.payLeaf 81024 81024 q80)
      have q1077 := HeckeWeil.Money.payRight _ _ _ q1073 _ (HeckeWeil.Money.payRight _ _ _ q994 _ q1076)
      let q1078 := q1044 + (q210 + HeckeWeil.Money.scale 16204800000000 q58) + q1066 + q1042
      have q1079 := HeckeWeil.Money.payRight _ _ _ q1078 _ (HeckeWeil.Money.payRight _ _ _ q1037 _ q1077)
      let q1081 := q994 + q775
      let q1082 := q1073 + q1081
      have q1083 := HeckeWeil.Money.payLeft _ _ _ q1082 _ (@HeckeWeil.Money.payLeft 40512 _ q1036 q766 q88 (@HeckeWeil.Money.payRight 40512 q959 q970 q760 q88 q962))
      have q1084 := HeckeWeil.Money.payLeft _ _ _ q1081 _ (@HeckeWeil.Money.payRight 40512 _ _ q769 q91 (@HeckeWeil.Money.payLeft 40512 q412 q770 q771 q91 (@HeckeWeil.Money.payLeaf 0 40512 q91)))
      let q1085 := q760 + q959 + q766
      have q1086 := HeckeWeil.Money.payRight _ _ _ q1078 _ (HeckeWeil.Money.payRight _ _ _ q1085 _ q1084)
      have q1089 := HeckeWeil.Money.payLeft _ _ _ q1042 _ (@HeckeWeil.Money.payLeft 15390994944000 _ _ q1066 q48 (@HeckeWeil.Money.payRight 15390994944000 _ q746 q1044 q48 (@HeckeWeil.Money.payLeft 15390994944000 q210 q745 _ q48
        (HeckeWeil.Money.payLeaf 0 15390994944000 q48))))
      let q1090 := q772 + q1081
      have q1091 := HeckeWeil.Money.payLeft _ _ _ (q1085 + q1090) _ q1089
      have q1093 := HeckeWeil.Money.payLeft _ _ _ q1090 _ (@HeckeWeil.Money.payLeft 40512 _ _ q766 q87 (@HeckeWeil.Money.payRight 40512 q959 q762 q760 q87 q952))
      let q1094 := q1044 + q746
      let q1095 := q1094 + q1066
      let q1096 := q1095 + q1024
      have q1098 := HeckeWeil.Money.payRight _ _ _ q772 _ (@HeckeWeil.Money.payLeft 81024000000 _ q994 q775 q104 (@HeckeWeil.Money.payLeft 81024000000 q569 _ q435 q104 (@HeckeWeil.Money.payLeaf 0 81024000000 q104)))
      have q1099 := HeckeWeil.Money.payRight _ _ _ q1096 _ (HeckeWeil.Money.payRight _ _ _ q767 _ q1098)
      have q1100 := HeckeWeil.Money.payRight _ _ _ q569 _ (HeckeWeil.Money.payLeaf 0 81024000000 q96)
      have q1101 := HeckeWeil.Money.payRight _ _ _ q772 _ (HeckeWeil.Money.payLeft _ _ _ q775 _ q1100)
      have q1102 := HeckeWeil.Money.payRight _ _ _ q1096 _ (HeckeWeil.Money.payRight _ _ _ q767 _ q1101)
      have q1104 := HeckeWeil.Money.payLeaf 649394057048 486144000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q1104
      have q1106 := HeckeWeil.Money.payRight _ _ _ q1094 _ (HeckeWeil.Money.payLeft _ _ _ q1028 _ q1105)
      let q1107 := q767 + (q772 + (q569 + q773 + q775))
      have q1108 := HeckeWeil.Money.payLeft _ _ _ q1107 _ (HeckeWeil.Money.payLeft _ _ _ q757 _ q1106)
      let q1109 := q1094 + (HeckeWeil.Money.scale 649394057048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q1028) + q757
      have q1110 := HeckeWeil.Money.payScale 81024000000 6 (q1109 + q1107) (q1095 + q757 + q1107) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1108
      have q1111 := HeckeWeil.Money.payLeft _ _ _ q751 _ (@HeckeWeil.Money.payLeft 81024000000 q748 _ q749 q97 (@HeckeWeil.Money.payLeaf 81024000000 81024000000 q97))
      have q1112 := HeckeWeil.Money.payRight _ _ _ q1095 _ (HeckeWeil.Money.payLeft _ _ _ q756 _ q1111)
      have q1113 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1110 (HeckeWeil.Money.payLeft _ _ _ q1107 _ q1112)
      have q1114 := HeckeWeil.Money.payRight _ _ _ q772 _ (@HeckeWeil.Money.payLeft 81024000000 _ q774 q775 q104 (@HeckeWeil.Money.payLeft 81024000000 q569 _ q773 q104 (@HeckeWeil.Money.payLeaf 0 81024000000 q104)))
      have q1115 := HeckeWeil.Money.payRight _ _ _ q1109 _ (HeckeWeil.Money.payRight _ _ _ q767 _ q1114)
      have q1117 := HeckeWeil.Money.payLeaf 567769028524 81625028524 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81024000000 (Real.log 1)) _ q1117
      have q1119 := HeckeWeil.Money.payRight _ _ _ q1094 _ (HeckeWeil.Money.payLeft _ _ _ q1028 _ q1118)
      have q1120 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payLeft _ _ _ q757 _ q1119)
      let q1121 := HeckeWeil.Money.scale 567769028524 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81024000000 (Real.log 1) + q1028
      have q1122 := HeckeWeil.Money.payScale 20406257131 4 (q1094 + q1121 + q757 + q778) (q1109 + q778) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1120
      have q1123 := HeckeWeil.Money.payLeft _ _ _ q743 _ (HeckeWeil.Money.payLeaf 0 20406257131 1)
      have q1124 := HeckeWeil.Money.payLeft _ _ _ q1121 _ (HeckeWeil.Money.payLeft _ _ _ q746 _ q1123)
      have q1125 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payLeft _ _ _ q757 _ q1124)
      have q1132 := fun (q707 : q62 = HeckeWeil.Money.scale 88000 q58) (q708 : q64 = -q62) (q709 : q54 = q55) (q710 : q66 = q68) (q711 : q70 = q71) (q712 : q74 = HeckeWeil.Money.scale 2 q75) (q713 : q77 = -q74)
        (q714 : q79 = HeckeWeil.Money.scale 20000000 q58) (q715 : q57 = q55) (q716 : q80 = HeckeWeil.Money.scale 200000000 q58) (q717 : Real.log 1 = 0) (q718 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) (q719 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q720 : Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q721 : q83 = q85) (q722 : q87 = q89) (q723 : q91 = q93) (q724 : q92 = q94)
        (q725 : HeckeWeil.Money.scale 1000000 q96 = HeckeWeil.Money.scale 1000001 q67) (q726 : q67 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q97) (q727 : q99 = q66 + q84) (q728 : q101 = q64 + q99) (q729 : q103 = Real.log
        (HeckeWeil.Money.NormLemma.qp 0 1) + q101) (q730 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q731 : HeckeWeil.Money.scale 4096 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q732 : q57 ≤ q58) (q733 : q80 ≤ q75) (q734 : q88 ≤ q91) (q735 : 0 < q48) (q736 : q103 < q87) (q737 : q104 ≤ q96)
        (q738 : HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q97 < q104) => have q785 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q778 _ q758) q784 (HeckeWeil.Money.weakenEq _ _ q707) :);
        have q791 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q786 (HeckeWeil.Money.payLeft _ _ _ q778 _ q790) (HeckeWeil.Money.flipEq _ _ q708) :); have q806 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q799 q805 (HeckeWeil.Money.weakenEq _ _ q709) :);
        have q813 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q810 q812 (HeckeWeil.Money.flipEq _ _ q710) :); have q814 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q785 q791) (HeckeWeil.Money.stepLL _ _ _ q806 q813) :);
        have q829 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q819 q828 (HeckeWeil.Money.weakenEq _ _ q711) :); have q838 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q835 q837 (HeckeWeil.Money.flipEq _ _ q712) :);
        have q846 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q826 _ q841) (HeckeWeil.Money.payNeg _ _ _ _ q845) (HeckeWeil.Money.weakenEq _ _ q713) :); have q858 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q849 q857
        (HeckeWeil.Money.weakenEq _ _ q714) :); have q859 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q829 q838) (HeckeWeil.Money.stepLL _ _ _ q846 q858) :); have q868 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q865 q867
        (HeckeWeil.Money.flipEq _ _ q715) :); have q881 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q878 q880 (HeckeWeil.Money.flipEq _ _ q716) :); have q890 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q889 (@HeckeWeil.Money.payZero 81023959488 _)
        (HeckeWeil.Money.weakenEq _ _ q717) :); have q904 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q898 q903 (@HeckeWeil.Money.flipEq _ _ q718) :); have q905 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q868 q881)
        (HeckeWeil.Money.stepLL _ _ _ q890 q904) :); have q930 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q911 q929 (@HeckeWeil.Money.weakenEq _ _ q719) :); have q940 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q919 _ q928) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q935 q939) (@HeckeWeil.Money.weakenEq _ _ q720) :); have q951 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q944 q950 (HeckeWeil.Money.weakenEq _ _ q721) :);
        have q966 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q957 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q961 q965) (HeckeWeil.Money.weakenEq _ _ q722) :); have q967 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q930 q940)
        (HeckeWeil.Money.stepLL _ _ _ q951 q966) :); have q968 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q814 q859) (HeckeWeil.Money.stepLL _ _ _ q905 q967) :); have q984 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q973
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q979 q983) (HeckeWeil.Money.weakenEq _ _ q723) :); have q990 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q983 q989 (HeckeWeil.Money.weakenEq _ _ q724) :);
        have q1002 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q998 q1001 (@HeckeWeil.Money.weakenEq _ _ q725) :); have q1011 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1004 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1008 q1010)
        (@HeckeWeil.Money.weakenEq q67 _ q726) :); have q1012 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q984 q990) (HeckeWeil.Money.stepLL _ _ _ q1002 q1011) :); have q1022 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1016 q1018) q1021 (@HeckeWeil.Money.flipEq q99 _ q727) :); have q1032 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1026 q1031 (@HeckeWeil.Money.flipEq q101 _ q728) :);
        have q1040 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1034 q1031) q1039 (@HeckeWeil.Money.flipEq q103 _ q729) :); have q1055 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1047 q1054 q730 :);
        have q1056 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1022 q1032) (HeckeWeil.Money.stepLT _ _ _ q1040 q1055) :); have q1069 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1061 q1068 q731 :);
        have q1075 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1071 q1074 q732 :); have q1080 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1079 (@HeckeWeil.Money.payRight 81024 _ _ q1078 q75 (@HeckeWeil.Money.payLeft 81024 q1037 _ _ q75
        (@HeckeWeil.Money.payRight 81024 q834 q766 q1036 q75 (HeckeWeil.Money.payLeft _ _ _ q765 _ q830)))) q733 :); have q1087 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1078 _ q1083) q1086 q734 :);
        have q1088 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1069 q1075) (HeckeWeil.Money.stepLL _ _ _ q1080 q1087) :); have q1092 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payZero 15390994944000 _) q1091 q735 :); have q1097 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40512 _ _ _ q103 (@HeckeWeil.Money.payRight 40512 q1024 q1042 _ q103 q1035))
        (HeckeWeil.Money.payRight _ _ _ q1096 _ q1093) q736 :); have q1103 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1099 q1102 q737 :); have q1116 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1113 q1115 q738 :); have q1131 := (fun
        (q739 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1126 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1122 q1125 q739 :); have q1127 := (HeckeWeil.Money.stepLT _ _ _ q1103
        (HeckeWeil.Money.stepTT _ _ _ q1116 q1126) :); have q1128 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1092 q1097) q1127 :); have q1129 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1012 q1056)
        (HeckeWeil.Money.stepLT _ _ _ q1088 q1128) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q968 q1129) :) :); (HeckeWeil.Money.refuteLt _ _ q1131 :)
      have q1133 := HeckeWeil.Money.stepTL _ _ _ q40 (HeckeWeil.Money.flipEq _ _ q43)
      have q1134 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
        (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q3 99))
      have q1135 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1134 (HeckeWeil.Money.NormLemma.rr (P u))
      have q1136 := HeckeWeil.Money.Translate.yes _ _ q1135 (@And.left _ _ (@P_bounds u))
      have q1137 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q1133) q1136
      have q1138 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
      have q1139 := HeckeWeil.Money.NormLemma.tr _ _ _ q1138 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999999)
      have q1140 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) B) q1139
      have q1141 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q72) q1140
      have q1142 := HeckeWeil.Money.Translate.yes _ _ q1141 (D_real u)
      have q1143 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 200000000 q1137) (HeckeWeil.Money.flipEq _ _ q1142)
      have q1144 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q73) (HeckeWeil.Money.DB.evenPos _ 2 q1143)
      have q1145 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 20000000 q1137) (HeckeWeil.Money.DB.mulPP _ _ hs hn)
      have q1146 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q1144 q1145)
      have q1152 := fun (q1147 : 0 < q86) (q1148 : 0 ≤ q69) => have q1151 := (fun (q1149 : @LE.le ℝ _ (Nat.cast j) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1148 q1149) q1147 :);
        (HeckeWeil.Money.refuteLe _ _ q1151 :)
      have q1153 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q61) (HeckeWeil.Money.DB.evenNN (P u) 44000)
      have q1154 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n))
      have q1155 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ hs) q1154
      have q1156 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q48 2) q1155
      have q1157 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 1 q100) (HeckeWeil.Money.DB.mulNN _ _ q1153 q1156)
      have q1158 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q48 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
        (@HeckeWeil.Money.NormLemma.ticomm q4 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q1159 := HeckeWeil.Money.NormLemma.tr _ _ _ q1158 (HeckeWeil.Money.NormLemma.rpnat q48 1)
      have q1160 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) q1159
      have q1161 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q1160
      have q1162 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) q69
      have q1163 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q48 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
        (@HeckeWeil.Money.NormLemma.ticomm q4 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
      have q1164 := HeckeWeil.Money.NormLemma.tr _ _ _ q1163 (HeckeWeil.Money.NormLemma.rpnat q48 3)
      have q1165 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) q1164
      have q1166 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q1165
      have q1167 := HeckeWeil.Money.NormLemma.tr _ _ _ q1166 (HeckeWeil.Money.NormLemma.ticomm s q65)
      have q1168 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n)) q1167
      have q1169 := HeckeWeil.Money.NormLemma.tr _ _ _ q1168 (@HeckeWeil.Money.NormLemma.tr _ _ q98 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass q65 s _))
      have q1170 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
      have q1171 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q1172 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
      have q1173 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q1171 q1172)
      have q1174 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q1173
      have q1175 := HeckeWeil.Money.NormLemma.tr _ _ _ q1174 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
      have q1176 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q1175
      have q1177 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1176)
      have q1178 := HeckeWeil.Money.NormLemma.tr _ _ _ q1177 (HeckeWeil.Money.NormLemma.ti1' q63)
      have q1179 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1169 (HeckeWeil.Money.NormLemma.tr _ _ _ q1170 q1178)
      have q1180 := HeckeWeil.Money.NormLemma.tr _ _ _ q1179 (HeckeWeil.Money.NormLemma.ticomm q98 q63)
      have q1181 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q1182 := HeckeWeil.Money.NormLemma.tr _ _ _ q1181 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
      have q1183 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1180 q1182
      have q1184 := HeckeWeil.Money.NormLemma.ticomm q100 (HeckeWeil.Money.NormLemma.qp 0 1)
      have q1185 := HeckeWeil.Money.Translate.rdiv (Nat.cast n * fundV u s * blurV u) 2
      have q1186 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast n * (s * L u ^ 4) * (1 / P u ^ (44 * A)) * 2⁻¹) _ q1185 (HeckeWeil.Money.NormLemma.tr _ _ _ q1183 q1184)
      have q1187 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q1161 q1162) q1186
      have q1190 := HeckeWeil.Money.Translate.rdiv (s * P u ^ C) (q72 ^ 2)
      have q1191 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 19999999)
      have q1192 := HeckeWeil.Money.NormLemma.tr _ _ _ q1191 (HeckeWeil.Money.NormLemma.rpnat (P u) 19999999)
      have q1193 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 20000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) C) q1192
      have q1194 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q1193
      have q1195 := HeckeWeil.Money.NormLemma.tr _ _ _ q1194 (HeckeWeil.Money.NormLemma.ticomm s q78)
      have q1196 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q72) (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q1197 := HeckeWeil.Money.NormLemma.tr _ _ _ q1196 (HeckeWeil.Money.NormLemma.rpnat q72 1)
      have q1198 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q72 2) q1197
      have q1199 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1195 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1198)
      have q1200 := HeckeWeil.Money.NormLemma.tr _ _ _ q1199 (HeckeWeil.Money.NormLemma.ticomm (q78 * s) q76)
      have q1201 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n)) (HeckeWeil.Money.NormLemma.tr _ _ _ q1190 q1200)
      have q1202 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ q90 (@HeckeWeil.Money.NormLemma.tiass q76 _ _) (@HeckeWeil.Money.NormLemma.co₂ _ q76 q76 _ q82
        (@HeckeWeil.Money.NormLemma.rr q76) (@HeckeWeil.Money.NormLemma.tiass q78 s _)))
      have q1203 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q1201 q1202)
      have q1204 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q1203
      have q1212 := fun (q1207 : 0 < q86) (q1208 : @LE.le ℝ _ 0 (Nat.cast j)) => have q1211 := (fun (q1209 : q69 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1209 q1208) q1207 :);
        (HeckeWeil.Money.refuteLe _ _ q1211 :)
      have q1213 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
      have q1215 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 200000000 q1137) (HeckeWeil.Money.flipEq _ _ q1142)
      have q1216 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q61) (HeckeWeil.Money.DB.evenPos _ 88000 q1137)
      have q1217 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q1133) q1136
      have q1218 := HeckeWeil.Money.DB.logPosLe _ _ q1133 (HeckeWeil.Money.weakenEq _ _ q43)
      have q1219 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
      have q1220 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) (10 ^ 6)
      have q1221 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
      have q1222 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
      have q1223 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
      have q1224 := HeckeWeil.Money.NormLemma.tr _ _ _ q1221 (HeckeWeil.Money.NormLemma.tr _ _ _ q1222 q1223)
      have q1225 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q1224
      have q1226 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1225) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
      have q1227 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q1226
      have q1228 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
      have q1229 := HeckeWeil.Money.NormLemma.tr _ _ _ q1220 (HeckeWeil.Money.NormLemma.tr _ _ _ q1227 q1228)
      have q1230 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q1229
      have q1231 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q48 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
        (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q1230
      have q1232 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) (OfScientific.ofScientific 1000001 true 6)) _ _ (HeckeWeil.Money.NormLemma.rr q58) q1231
      have q1233 := HeckeWeil.Money.Translate.yes _ _ q1232 (@And.right _ _ (@P_bounds u))
      have q1234 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have q1237 := fun (q1 : ¬Nat.cast j * L u ^ 2 ≤ Nat.cast n * fundV u s * blurV u / 2) => have q1188 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1187 q1) :); have q1189 := (HeckeWeil.Money.protectCut _ q1152
        (HeckeWeil.Money.stepLT _ _ _ q1157 q1188) (HeckeWeil.Money.DB.evenNN q48 1) :); have q1205 := (HeckeWeil.Money.stepTL _ _ _ q1189 (HeckeWeil.Money.Translate.yes _ _ q1204 hj) :); have q1206 := (HeckeWeil.Money.DB.mulLogP _ _
        (HeckeWeil.Money.stepLT _ _ _ q1157 q1188) :); have q1214 := (HeckeWeil.Money.protectCut _ q1212 (HeckeWeil.Money.stepLT _ _ _ q1157 q1188) q1213 :); have q1235 := (HeckeWeil.Money.protectCut _ q630
        (HeckeWeil.Money.protectCut _ q659) (HeckeWeil.Money.protectCut _ q675) (HeckeWeil.Money.protectCut _ q706) (HeckeWeil.Money.protectCut _ q1132) q45 q1146 (HeckeWeil.Money.DB.mulLogP _ _ q1205)
        (@HeckeWeil.Money.DB.logPosLe _ _ q1189 (HeckeWeil.Money.Translate.yes _ _ q1204 hj)) q1206 q1214 (HeckeWeil.Money.DB.mulLogP _ _ q1145) q1215 q1216 q1217 q1218 (HeckeWeil.Money.DB.rpLog _ _ _ q38 q39)
        (HeckeWeil.Money.DB.mulPP _ _ hs hn) (@HeckeWeil.Money.DB.logPosLe _ q20 (@Real.exp_pos _) q22) q1219 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
        (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q1233 q1188 (@Real.log_exp _) q1234 (HeckeWeil.Money.DB.powLog (P u) 200000000) (HeckeWeil.Money.DB.powLog q3 100)
        (HeckeWeil.Money.DB.powLog (P u) 20000000) (Real.log_inv q73) (HeckeWeil.Money.DB.powLog q72 2) (HeckeWeil.Money.DB.powLog q48 2) (HeckeWeil.Money.DB.powLog q48 4) (HeckeWeil.Money.DB.mulScale 99 0 q4) (Real.log_inv q61)
        (HeckeWeil.Money.DB.powLog (P u) 88000) HeckeWeil.Money.DB.onePos :); have q1236 := (HeckeWeil.Money.protectCut _ q52 (HeckeWeil.Money.relax _ _ q1235) :); (HeckeWeil.Money.badPair _ _ q46 q1236 :)
      exact q0 (Classical.byContradiction q1237)); intro hj')
  (suffices q0 : r0 / Nat.cast (rowsV u) ≤ blurV u / 2 → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fundV u s * Δ + fundV u s * blurV u) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 : ℝ := Nat.cast (rowsV u)
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q4 : ℝ := Nat.cast (Param.r u.base)
      let q5 := Real.log q4
      have q14 := fun (q6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q7 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q6 :); have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) q7 :); have q13 := (fun (q8 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q11 := (HeckeWeil.Money.stepTL _ _ _ q10 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q8) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q9 q11) :) :);
        (HeckeWeil.Money.refuteLe _ _ q13 :)
      have q15 := HeckeWeil.Money.protectCut _ q14 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q17
      have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ q18 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q19
      let q21 : ℝ := Nat.cast u.base.t
      have q22 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q20) (HeckeWeil.Money.NormLemma.rr q21)
      have q23 := HeckeWeil.Money.Translate.yes _ _ q22 (Param.t_big u.base)
      have q24 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q23
      let q26 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q21)
      let q27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q21
      have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q26) _ (HeckeWeil.Money.payLeaf 0 1 q27)
      have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q30
      have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q27) _ (HeckeWeil.Money.payLeaf 1 1 q26)
      have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q32
      have q38 := fun (q25 : q26 = q27) (q28 : q26 ≤ q5) => have q34 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q33 (HeckeWeil.Money.flipEq _ _ q25) :); have q37 := (fun (q29 : q5 < q27) => have q35 := (HeckeWeil.Money.stepLT _ _ _
        (@HeckeWeil.Money.payLe 1 _ _ _ q26 q5 q33 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q28) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q27 (@HeckeWeil.Money.payLeft 1 _ _ _ q5
        (@HeckeWeil.Money.payLeaf 1 1 q5)) q31 q29) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q34 q35) :) :); (HeckeWeil.Money.refuteLt _ _ q37 :)
      have q39 := HeckeWeil.Money.NormLemma.ticomm q21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q40 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q41 := HeckeWeil.Money.DB.rpPos _ q21 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q21 q21
        (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q21)))
      have q43 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q42
      have q44 := HeckeWeil.Money.Translate.yes _ _ q43 (Param.r_eq u.base)
      have q45 := HeckeWeil.Money.DB.logPosLe _ _ q41 (HeckeWeil.Money.flipEq _ _ q44)
      have q46 := HeckeWeil.Money.protectCut _ q38 (HeckeWeil.Money.DB.rpLog _ _ _ q39 q40) q45
      have q47 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q15 q24) q46
      let q49 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
      have q53 := fun (q48 : q49 ≤ 0) => have q52 := (fun (q50 : 0 < q5) => have q51 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q50 :); (HeckeWeil.Money.absurdLt _ _ q51 q48 :) :);
        (HeckeWeil.Money.refuteLt _ _ q52 :)
      let q55 := HeckeWeil.Money.scale 1 q49
      let q56 := HeckeWeil.Money.scale 100 q5
      let q58 := Real.log (q4 ^ 100)
      let q59 := Real.log (P u)
      let q62 := Real.log q5
      let q63 := Real.log q59
      let q64 := Real.log q27
      let q65 := Real.log q21
      let q66 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q63
      let q69 := P u ^ 88000
      let q70 := q69⁻¹
      let q71 := Real.log (HeckeWeil.Money.NormLemma.qp 0 1 * q70)
      let q72 := q2⁻¹
      let q73 := Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0 * q72)
      let q75 := Real.log q70
      let q77 := Real.log (P u ^ 90000)
      let q78 := Real.log q2
      let q81 := Real.log q72
      let q99 := Real.log q69
      let q102 := HeckeWeil.Money.scale 2048 q75
      have q103 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payLeaf 0 2048 q99)
      let q104 := HeckeWeil.Money.scale 2048 q71
      let q105 := q104 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      let q106 := HeckeWeil.Money.scale 184320000 q59
      let q107 := q106 + (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      have q108 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q103)
      let q109 := HeckeWeil.Money.scale 2048 q81
      let q110 := HeckeWeil.Money.scale 2048 q78
      let q111 := HeckeWeil.Money.scale 2048 q73
      let q112 := q110 + q111
      let q113 := HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + HeckeWeil.Money.scale 2048 q77 + (HeckeWeil.Money.scale 20480 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))
      let q114 := q109 + q112 + q113
      have q115 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 184320000 180224000 q59)
      let q116 := HeckeWeil.Money.scale 0 q99 + q102 + q105
      have q117 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q116 _ q115)
      let q118 := HeckeWeil.Money.scale 364544000 q59 + (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      have q119 := HeckeWeil.Money.payScale 2048 88000 (q107 + q116 + q114) (q118 + q116 + q114) q59 q117
      let q121 := HeckeWeil.Money.scale 2048 q99
      have q122 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payLeaf 2048 2048 q75)
      have q123 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q122)
      have q125 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeaf 0 2048 q81)
      let q126 := HeckeWeil.Money.scale 0 q81
      have q127 := HeckeWeil.Money.payLeft 2048 (q126 + q112) (q109 + q112) q113 q81 q125
      let q128 := q121 + HeckeWeil.Money.scale 4096 q75
      let q129 := q128 + q105
      let q130 := q118 + q129
      have q131 := HeckeWeil.Money.payLeft _ _ _ q111 _ (HeckeWeil.Money.payLeaf 0 2048 q78)
      have q132 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q131)
      have q133 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q130 _ q132)
      let q136 := HeckeWeil.Money.scale 0 q78
      let q137 := q126 + (q136 + q111)
      let q138 := q137 + q113
      have q139 := HeckeWeil.Money.payLeft _ _ _ q138 _ (@HeckeWeil.Money.payLeft 184320000 _ q118 q129 q59 (@HeckeWeil.Money.payLeft 184320000 _ _ _ q59 (@HeckeWeil.Money.payLeaf 180224000 184320000 q59)))
      let q140 := HeckeWeil.Money.scale 180224000 q59
      let q141 := q140 + (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + q129
      have q142 := HeckeWeil.Money.payScale 2048 90000 (q141 + q138) (q130 + q138) q59 q139
      have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 2048 2048 q77)
      have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q143
      have q145 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q144)
      have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 514048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log 1))
      have q148 := HeckeWeil.Money.payLeft _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q147)
      let q149 := HeckeWeil.Money.scale 4096 q77
      let q150 := HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q149
      let q151 := q150 + (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))
      let q152 := q137 + q151
      have q153 := HeckeWeil.Money.payLeaf 512000 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ q153
      have q155 := HeckeWeil.Money.payLeft _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q154)
      have q156 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q152 _ q155)
      have q157 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q152 _ q148) q156
      let q158 := q140 + (HeckeWeil.Money.scale 514048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1))
      have q159 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 2048 q105 _ q128 _ (@HeckeWeil.Money.payRight 2048 _ _ q104 _ (@HeckeWeil.Money.payLeaf 2048 2048 _)))
      have q161 := HeckeWeil.Money.payLeaf 0 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))
      have q162 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _
        (HeckeWeil.Money.payLeft _ _ _ q149 _ q161)
      let q163 := q128 + (q104 + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))
      let q164 := q158 + q163
      have q165 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q162)
      have q166 := HeckeWeil.Money.payLeaf 20480 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have q167 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q166
      let q168 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q149
      have q169 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q167)
      let q170 := q168 + (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))
      let q171 := q137 + q170
      let q172 := q164 + q171
      have q173 := HeckeWeil.Money.payScale 2048 10 (q164 + (q137 + (q168 + (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)))))) q172 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q164 _ q169)
      have q174 := HeckeWeil.Money.payLeaf 2048 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))
      have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q174
      have q176 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q175)
      have q177 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q173 (HeckeWeil.Money.payRight _ _ _ q164 _ q176)
      have q179 := HeckeWeil.Money.payLeaf 514048 53248 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q179
      have q181 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q180)
      have q182 := HeckeWeil.Money.payScale 2048 26 q172 (q140 + (HeckeWeil.Money.scale 567296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + q163 + q171) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q171 _ q181)
      have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log 1))
      have q184 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q183)
      have q185 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q182 (HeckeWeil.Money.payLeft _ _ _ q171 _ q184)
      have q188 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeaf 0 2048 q73)
      have q189 := HeckeWeil.Money.payLeft _ _ _ q170 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q188)
      let q190 := q140 + (HeckeWeil.Money.scale 567296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      let q191 := q190 + q163
      have q192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _
        (HeckeWeil.Money.payLeft _ _ _ q149 _ q161)
      let q193 := HeckeWeil.Money.scale 0 q73
      let q194 := q136 + q193
      have q195 := HeckeWeil.Money.payRight _ _ _ (q126 + q194) _ q192
      have q196 := HeckeWeil.Money.payLeft _ _ _ q194 _ (HeckeWeil.Money.payLeaf 0 2048 q81)
      let q197 := q150 + (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)))
      have q198 := HeckeWeil.Money.payRight _ _ _ q191 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q196)
      have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q191 _ q195) q198
      have q201 := HeckeWeil.Money.payLeaf 2048 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
      let q202 := q121 + q102
      have q203 := HeckeWeil.Money.payRight _ _ _ q202 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q201)
      let q204 := q109 + q194
      let q205 := q204 + q197
      have q206 := HeckeWeil.Money.payLeft _ _ _ q205 _ (HeckeWeil.Money.payRight _ _ _ q190 _ q203)
      have q207 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q206 (@HeckeWeil.Money.payLeft 2048 _ q191 q205 q75 (@HeckeWeil.Money.payRight 2048 _ q163 q190 q75 (@HeckeWeil.Money.payLeft 2048 q202 q128 _ q75 q122)))
      have q208 := HeckeWeil.Money.payRight _ _ _ q190 _ (@HeckeWeil.Money.payRight 2048 q105 _ q202 q71 (@HeckeWeil.Money.payLeft 2048 q104 _ _ q71 (@HeckeWeil.Money.payLeaf 2048 2048 q71)))
      let q210 := q202 + (HeckeWeil.Money.scale 4096 q71 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))
      let q211 := q190 + q210
      let q212 := q204 + q151
      let q213 := q211 + q212
      have q214 := HeckeWeil.Money.payScale 5 4096 q213 (q211 + q205) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 20480 _ q205 _ _ (@HeckeWeil.Money.payRight 20480 q151 q197 q204 _
        (@HeckeWeil.Money.payRight 20480 _ _ q150 _ q167)))
      have q215 := HeckeWeil.Money.payLeaf 567296 95110 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ q215
      have q217 := HeckeWeil.Money.payLeft _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q216)
      let q218 := q140 + (HeckeWeil.Money.scale 662406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      let q219 := q218 + q210
      have q220 := HeckeWeil.Money.payScale 5 19022 q213 (q219 + q212) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q212 _ q217)
      have q222 := HeckeWeil.Money.payRight _ _ _ q219 _ (@HeckeWeil.Money.payLeft 2048 q204 _ q113 q78 (@HeckeWeil.Money.payRight 2048 q194 _ q109 q78 (@HeckeWeil.Money.payLeft 2048 q136 q110 q193 q78
        (HeckeWeil.Money.payLeaf 0 2048 q78))))
      have q224 := HeckeWeil.Money.payRight _ _ _ q218 _ (@HeckeWeil.Money.payRight 2048 q105 _ q202 q71 (@HeckeWeil.Money.payLeft 2048 q104 _ _ q71 (@HeckeWeil.Money.payLeaf 2048 2048 q71)))
      have q225 := HeckeWeil.Money.payLeft _ _ _ (q109 + (q110 + q193) + q113) _ q224
      have q226 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payLeaf 0 2048 q73)
      have q227 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q226)
      let q228 := q202 + q105
      have q229 := HeckeWeil.Money.payRight _ _ _ (q218 + q228) _ q227
      have q231 := HeckeWeil.Money.payLeaf 150406 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ q231
      have q233 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q232)
      have q234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 180224000 4096000 q59)
      have q235 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q234)
      have q236 := HeckeWeil.Money.payScale 512000 8 (q140 + (HeckeWeil.Money.scale 150406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + q228 + q114) (q106 + (HeckeWeil.Money.scale 150406
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + q228 + q114) q59 q235
      have q240 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q59) 3
      have q241 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q244 := fun (q237 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < q66) (q238 : 0 < q59) => have q243 := (fun (q239 : HeckeWeil.Money.scale 8 q59 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
        have q242 := (HeckeWeil.Money.Bridge.cmpLe _ (HeckeWeil.Money.scale 8 q59) _ q240 _ _ _ q241 q238 q239 :); (HeckeWeil.Money.absurdLe _ _ q242 q237 :) :); (HeckeWeil.Money.refuteLe _ _ q243 :)
      have q249 := fun (q245 : 0 < q49) => have q248 := (fun (q246 : q5 ≤ 0) => have q247 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q5) q246 :); (HeckeWeil.Money.absurdLe _ _ q247 q245 :) :);
        (HeckeWeil.Money.refuteLe _ _ q248 :)
      have q256 := HeckeWeil.Money.payLeaf 150406 361594 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ q256
      have q258 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q106 _ q257)
      have q264 := fun (q259 : 0 ≤ q27) (q260 : 0 < q21) => have q263 := (fun (q261 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q261 q260) q259 :);
        (HeckeWeil.Money.refuteLt _ _ q263 :)
      have q271 := fun (q54 : q55 = q56 → q26 = q27 → 0 < q49 → q5 ≤ q26 → 0 < q27) (q57 : q58 = q56 → q55 = q56 → q58 ≤ q59 → 0 < q49 → HeckeWeil.Money.scale 32 q5 ≤ q59)
        (q60 : q58 = q56 → q55 = q56 → q58 ≤ q59 → 0 < q49 → HeckeWeil.Money.scale 64 q5 < q59) (q61 : HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q62 < q63 → q64 ≤ q62 → q64 = Real.log (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q65 → Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q65 → HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → Real.log
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < q66) (q67 : q27 ≤ q5) (q68 : q71 < q73) (q74 : q71 = Real.log (HeckeWeil.Money.NormLemma.qp 0 1) + q75) (q76 : q77 ≤ q78) (q79 : q58 ≤ q59) (q80 : q73 = Real.log
        (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) + q81) (q82 : q5 ≤ q26) (q83 : q26 = q27) (q84 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q65) (q85 : 0 < q21) (q86 : HeckeWeil.Money.scale 4096 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q87 : Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q88 : Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
        (HeckeWeil.Money.NormLemma.qp 67108863 0)) (q89 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q90 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q91 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q92 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q93 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (q94 : q55 = q56) (q95 : q58 = q56) (q96 : q77 = HeckeWeil.Money.scale 90000 q59) (q97 : q81 = -q78) (q98 : q75 = -q99) (q100 : q99 = HeckeWeil.Money.scale 88000 q59) => have q120 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q114 _ q108) q119 (HeckeWeil.Money.weakenEq _ _ q100) :); have q124 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2048 _ _ q99 (@HeckeWeil.Money.payLeft 2048 _ _ q114 q99
        (@HeckeWeil.Money.payRight 2048 q116 _ q118 q99 (HeckeWeil.Money.payLeft _ _ _ q105 _ q103)))) (HeckeWeil.Money.payLeft _ _ _ q114 _ q123) (HeckeWeil.Money.flipEq _ _ q98) :); have q134 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q130 _ q127) q133 (HeckeWeil.Money.weakenEq _ _ q97) :); have q135 := (HeckeWeil.Money.stepLL _ _ _ q120 (HeckeWeil.Money.stepLL _ _ _ q124 q134) :);
        have q146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q142 q145 (HeckeWeil.Money.flipEq _ _ q96) :); have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q157 (HeckeWeil.Money.payLeft _ _ _ q152 _ q159) (@HeckeWeil.Money.flipEq _ _ q89) :);
        have q178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q177 (@HeckeWeil.Money.weakenEq _ _ q88) :); have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q164 _ q176) q185
        (@HeckeWeil.Money.weakenEq _ _ q87) :); have q187 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q146 q160) (HeckeWeil.Money.stepLL _ _ _ q178 q186) :); have q200 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q191 _ q189) q199 (@HeckeWeil.Money.weakenEq q73 _ q80) :); have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q207 (HeckeWeil.Money.payLeft _ _ _ q205 _ q208) (@HeckeWeil.Money.flipEq q71 _ q74) :);
        have q221 := (HeckeWeil.Money.stepLL _ _ _ q209 (HeckeWeil.Money.payLe _ _ _ _ _ _ q214 q220 q86) :); have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048 _ q212 q219 q77
        (@HeckeWeil.Money.payRight 2048 q113 q151 q204 q77 q144)) q222 q76 :); have q230 := (HeckeWeil.Money.stepLT _ _ _ q223 (HeckeWeil.Money.payLt _ _ _ _ _ _ q225 q229 q68) :); have q270 := (fun (q101 : 0 < q49) =>
        have q250 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q62 (HeckeWeil.Money.Bridge.right q5) 6) _ _ _ (HeckeWeil.Money.Bridge.right q59)
        (HeckeWeil.Money.protectCut _ q249 q101) (q60 q95 q94 q79 q101) :); have q251 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q27) _ _ _ (HeckeWeil.Money.Bridge.right q5) (q54 q94 q83 q101 q82) q67 :);
        have q252 := (HeckeWeil.Money.DB.mulLogP _ _ (q54 q94 q83 q101 q82) :); have q253 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q62 (HeckeWeil.Money.Bridge.right q5) 5) _ _ _
        (HeckeWeil.Money.Bridge.right q59) (HeckeWeil.Money.protectCut _ q249 q101) (q57 q95 q94 q79 q101) :); have q254 := (HeckeWeil.Money.protectCut _ q244 (q61 q250 q251 q252 q84 q90 q91 q92 q93) q253 :);
        have q255 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q233) q236 q254 :); have q265 := (HeckeWeil.Money.protectCut _ q264 (HeckeWeil.Money.relax _ _ (q54 q94 q83 q101 q82)) q85 :);
        have q266 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 361594 _) (HeckeWeil.Money.payLeft _ _ _ q114 _ q258) q265 :); have q267 := (HeckeWeil.Money.stepTT _ _ _ q230 (HeckeWeil.Money.stepTL _ _ _ q255 q266) :);
        have q268 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q200 q221) q267 :); have q269 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q135 q187) q268 :); (HeckeWeil.Money.crash _ q269 :) :);
        (HeckeWeil.Money.refuteLt _ _ q270 :)
      let q277 := HeckeWeil.Money.scale 0 q49
      let q278 := HeckeWeil.Money.scale 100 q27
      let q279 := q278 + HeckeWeil.Money.scale 100 q26
      let q280 := q56 + q277 + q279
      have q281 := HeckeWeil.Money.payScale 1 1 q280 (q56 + q55 + q279) q49 (@HeckeWeil.Money.payLeft 1 _ _ _ q49 (@HeckeWeil.Money.payRight 1 _ q55 q56 q49 (@HeckeWeil.Money.payLeaf 0 1 q49)))
      let q282 := HeckeWeil.Money.scale 200 q5 + q277
      have q283 := HeckeWeil.Money.payScale 1 100 q280 (q282 + q279) q5 (@HeckeWeil.Money.payLeft 100 _ _ q279 q5 (@HeckeWeil.Money.payLeft 100 q56 _ q277 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
      have q285 := HeckeWeil.Money.payRight _ _ _ q278 _ (HeckeWeil.Money.payLeaf 0 100 q26)
      let q286 := HeckeWeil.Money.scale 0 q26
      have q287 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeaf 100 100 q27)
      let q289 := HeckeWeil.Money.scale 200 q27 + q286
      have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5) _ (HeckeWeil.Money.payLeaf 0 1 q49)
      have q296 := fun (q272 : q55 = q56) (q273 : q26 = q27) (q274 : 0 < q49) (q275 : q5 ≤ q26) => have q284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q281 q283 (HeckeWeil.Money.weakenEq _ _ q272) :);
        have q288 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q282 _ q285) (HeckeWeil.Money.payRight _ _ _ q282 _ q287) (HeckeWeil.Money.weakenEq _ _ q273) :); have q291 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payZero 1 (q282 + q289)) (HeckeWeil.Money.payLeft _ _ _ q289 _ q290) q274 :); have q292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q56 _ q55 q5
        (@HeckeWeil.Money.payLeaf 100 100 q5))) (@HeckeWeil.Money.payRight 100 _ q279 _ q26 q285) q275 :); have q295 := (fun (q276 : q27 ≤ 0) => have q293 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q27 _
        (@HeckeWeil.Money.payRight 100 _ q289 _ q27 q287) (@HeckeWeil.Money.payZero 100 _) q276) q292 :); have q294 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q284 q288) (HeckeWeil.Money.stepTL _ _ _ q291 q293) :);
        (HeckeWeil.Money.crash _ q294 :) :); (HeckeWeil.Money.refuteLe _ _ q295 :)
      let q302 := HeckeWeil.Money.scale 25 q59
      let q303 := q302 + HeckeWeil.Money.scale 0 q5
      let q304 := HeckeWeil.Money.scale 17 q49
      let q305 := HeckeWeil.Money.scale 25 q58
      let q306 := q304 + q305
      let q307 := q302 + HeckeWeil.Money.scale 2500 q5
      have q308 := HeckeWeil.Money.payScale 25 100 (q303 + q306) (q307 + q306) q5 (@HeckeWeil.Money.payLeft 2500 _ _ _ q5 (@HeckeWeil.Money.payRight 2500 _ _ _ q5 (@HeckeWeil.Money.payLeaf 0 2500 q5)))
      let q310 := HeckeWeil.Money.scale 50 q58
      let q311 := q277 + q310
      let q312 := q303 + q311
      have q313 := HeckeWeil.Money.payScale 17 1 q312 (q303 + (q304 + q310)) q49 (@HeckeWeil.Money.payRight 17 _ _ q303 q49 (@HeckeWeil.Money.payLeft 17 q277 q304 _ q49 (@HeckeWeil.Money.payLeaf 0 17 q49)))
      let q314 := q302 + HeckeWeil.Money.scale 1700 q5
      have q315 := HeckeWeil.Money.payScale 17 100 q312 (q314 + q311) q5 (@HeckeWeil.Money.payLeft 1700 q303 _ q311 q5 (@HeckeWeil.Money.payRight 1700 _ _ q302 q5 (@HeckeWeil.Money.payLeaf 0 1700 q5)))
      let q318 := q277 + q305
      let q319 := q307 + q318
      have q320 := HeckeWeil.Money.payScale 25 32 (q314 + q318) q319 q5 (@HeckeWeil.Money.payLeft 800 q314 q307 _ q5 (@HeckeWeil.Money.payRight 800 _ _ q302 q5 (@HeckeWeil.Money.payLeaf 1700 800 q5)))
      have q322 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeaf 0 17 q49)
      have q327 := fun (q297 : q58 = q56) (q298 : q55 = q56) (q299 : q58 ≤ q59) (q300 : 0 < q49) => have q309 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q308 (@HeckeWeil.Money.payRight 25 q306 _ q303 q58
        (@HeckeWeil.Money.payRight 25 q305 _ q304 q58 (@HeckeWeil.Money.payLeaf 25 25 q58))) (HeckeWeil.Money.flipEq _ _ q297) :); have q316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q315 (HeckeWeil.Money.weakenEq _ _ q298) :);
        have q317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 _ q311 q314 q58 (@HeckeWeil.Money.payRight 25 q305 q310 q277 q58 (@HeckeWeil.Money.payLeaf 25 25 q58))) (@HeckeWeil.Money.payLeft 25 q314 _ _ q59
        (@HeckeWeil.Money.payLeft 25 q302 _ _ q59 (@HeckeWeil.Money.payLeaf 25 25 q59))) q299 :); have q323 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 q319) (HeckeWeil.Money.payRight _ _ _ q307 _ q322) q300 :);
        have q326 := (fun (q301 : q59 < HeckeWeil.Money.scale 32 q5) => have q321 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 q314 _ _ q59 (@HeckeWeil.Money.payLeft 25 q302 _ _ q59
        (@HeckeWeil.Money.payLeaf 25 25 q59))) q320 q301 :); have q324 := (HeckeWeil.Money.stepLT _ _ _ q317 (HeckeWeil.Money.stepTT _ _ _ q321 q323) :); have q325 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q309 q316) q324 :); (HeckeWeil.Money.crash _ q325 :) :); (HeckeWeil.Money.refuteLt _ _ q326 :)
      let q333 := HeckeWeil.Money.scale 9 q49
      let q334 := q333 + q305
      have q335 := HeckeWeil.Money.payScale 25 100 (q303 + q334) (q307 + q334) q5 (@HeckeWeil.Money.payLeft 2500 q303 q307 _ q5 (@HeckeWeil.Money.payRight 2500 _ _ q302 q5 (@HeckeWeil.Money.payLeaf 0 2500 q5)))
      have q337 := HeckeWeil.Money.payScale 9 1 q312 (q303 + (q333 + q310)) q49 (@HeckeWeil.Money.payRight 9 q311 _ q303 q49 (@HeckeWeil.Money.payLeft 9 q277 q333 q310 q49 (@HeckeWeil.Money.payLeaf 0 9 q49)))
      let q338 := q302 + HeckeWeil.Money.scale 900 q5
      have q339 := HeckeWeil.Money.payScale 9 100 q312 (q338 + q311) q5 (@HeckeWeil.Money.payLeft 900 q303 _ q311 q5 (@HeckeWeil.Money.payRight 900 _ _ q302 q5 (@HeckeWeil.Money.payLeaf 0 900 q5)))
      have q341 := HeckeWeil.Money.payRight _ _ _ q277 _ (HeckeWeil.Money.payLeaf 25 25 q58)
      have q343 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeaf 900 1600 q5)
      have q344 := HeckeWeil.Money.payScale 25 64 (q338 + q318) q319 q5 (HeckeWeil.Money.payLeft _ _ _ q318 _ q343)
      have q346 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeaf 0 9 q49)
      have q351 := fun (q328 : q58 = q56) (q329 : q55 = q56) (q330 : q58 ≤ q59) (q331 : 0 < q49) => have q336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q335 (@HeckeWeil.Money.payRight 25 q334 _ q303 q58
        (@HeckeWeil.Money.payRight 25 q305 q310 q333 q58 (@HeckeWeil.Money.payLeaf 25 25 q58))) (HeckeWeil.Money.flipEq _ _ q328) :); have q340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q339 (HeckeWeil.Money.weakenEq _ _ q329) :);
        have q342 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q338 _ q341) (@HeckeWeil.Money.payLeft 25 q338 _ q318 q59 (@HeckeWeil.Money.payLeft 25 q302 _ _ q59 (@HeckeWeil.Money.payLeaf 25 25 q59))) q330 :);
        have q347 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 q319) (HeckeWeil.Money.payRight _ _ _ q307 _ q346) q331 :); have q350 := (fun (q332 : q59 ≤ HeckeWeil.Money.scale 64 q5) =>
        have q345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 q338 _ q318 q59 (@HeckeWeil.Money.payLeft 25 q302 _ _ q59 (@HeckeWeil.Money.payLeaf 25 25 q59))) q344 q332 :);
        have q348 := (HeckeWeil.Money.stepLT _ _ _ q342 (HeckeWeil.Money.stepLT _ _ _ q345 q347) :); have q349 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q336 q340) q348 :); (HeckeWeil.Money.crash _ q349 :) :);
        (HeckeWeil.Money.refuteLe _ _ q350 :)
      have q361 := HeckeWeil.Money.payLeaf 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q361
      let q363 := HeckeWeil.Money.scale 10000 q63
      let q364 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q363
      let q365 := HeckeWeil.Money.scale 10000 q62
      let q366 := q365 + HeckeWeil.Money.scale 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q367 := HeckeWeil.Money.scale 10000 q64
      let q368 := q367 + (HeckeWeil.Money.scale 10000 q65 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
      let q369 := q366 + q368
      have q370 := HeckeWeil.Money.payLeft _ _ _ q369 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q362)
      let q371 := HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q364
      let q372 := q371 + q369
      let q373 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q364
      have q374 := HeckeWeil.Money.payScale 10000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q372 (q373 + q369) 1 q370
      have q375 := HeckeWeil.Money.payLeaf 10000 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1) _ q375
      have q377 := HeckeWeil.Money.payLeft _ _ _ q369 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q376)
      have q378 := HeckeWeil.Money.payScale 10000 1 q372 (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 20000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q364 + q369)
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q377
      have q380 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q65) _ q380
      have q382 := HeckeWeil.Money.payRight _ _ _ q366 _ (HeckeWeil.Money.payRight _ _ _ q367 _ q381)
      have q384 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q385 := q365 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q386 := HeckeWeil.Money.scale 0 q65 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q387 := HeckeWeil.Money.payLeft 10000 q385 q366 (q367 + q386) (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (HeckeWeil.Money.payRight _ _ _ q365 _ q384)
      have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
        (HeckeWeil.Money.payLeaf 0 10000 q65)
      have q389 := HeckeWeil.Money.payRight _ _ _ q366 _ (HeckeWeil.Money.payRight _ _ _ q367 _ q388)
      have q390 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q371 _ q387) (HeckeWeil.Money.payRight _ _ _ q371 _ q389)
      have q391 := HeckeWeil.Money.payLeft _ _ _ q386 _ (HeckeWeil.Money.payLeaf 10000 10000 q64)
      have q392 := HeckeWeil.Money.payRight _ _ _ q371 _ (HeckeWeil.Money.payRight _ _ _ q385 _ q391)
      have q394 := HeckeWeil.Money.payLeaf 0 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1
      have q395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q394
      let q396 := HeckeWeil.Money.scale 20000 q64
      let q397 := q385 + (q396 + q386)
      have q398 := HeckeWeil.Money.payLeft _ _ _ q397 _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q395)
      let q399 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q364 + q397
      have q400 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062388 6931 q399 (q371 + q397) 1 q398
      have q401 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q401)
      let q403 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001247760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q363) + q397
      have q404 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062388 10000 q399 q403 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (HeckeWeil.Money.payLeft _ _ _ q397 _ q402)
      have q407 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623970000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623790000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q408 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q407)
      let q409 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623970000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q363
      let q410 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q409 + q397
      have q411 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062379 10000 q410 q403 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (HeckeWeil.Money.payLeft _ _ _ q397 _ q408)
      have q412 := HeckeWeil.Money.payLeaf 0 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1
      have q413 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q412
      have q414 := HeckeWeil.Money.payLeft _ _ _ q397 _ (HeckeWeil.Money.payLeft _ _ _ q409 _ q413)
      let q415 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q409
      have q416 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062379 6932 q410 (q415 + q397) 1 q414
      have q417 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q65) _ q380
      have q418 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q396 _ q417)
      have q419 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
        (HeckeWeil.Money.payLeaf 0 10000 q65)
      have q420 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q396 _ q419)
      have q423 := HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payLeft 10000 q385 _ q368 q62 (@HeckeWeil.Money.payLeft 10000 q365 _ _ q62 (@HeckeWeil.Money.payLeaf 10000 10000 q62)))
      have q425 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623910000 60000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q426 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q425)
      let q427 := q385 + q368
      let q428 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623910000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q363) + q427
      have q429 := HeckeWeil.Money.payScale 10000 6 q428 (q415 + q427) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q427 _ q426)
      have q430 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623910000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
        (HeckeWeil.Money.payLeaf 10000 10000 q63)
      have q431 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q430
      have q433 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000 30000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q433)
      have q435 := HeckeWeil.Money.payScale 10000 3 (q373 + q427) q428 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q427 _ q434)
      have q436 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q435 (HeckeWeil.Money.payLeft _ _ _ q427 _ q431)
      have q437 := HeckeWeil.Money.payLeft _ _ _ q368 _ (HeckeWeil.Money.payRight _ _ _ q365 _ q384)
      have q442 := fun (q352 : HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q62 < q63) (q353 : q64 ≤ q62) (q354 : q64 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q65) (q355 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q65) (q356 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q357 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q358 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q359 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
        have q379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q374 q378 (@HeckeWeil.Money.flipEq _ _ q359) :); have q383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q377 (HeckeWeil.Money.payRight _ _ _ q371 _ q382)
        (@HeckeWeil.Money.flipEq _ _ q358) :); have q393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q390 q392 (@HeckeWeil.Money.flipEq q64 _ q354) :); have q405 := (HeckeWeil.Money.stepLT _ _ _ q393
        (HeckeWeil.Money.payLt _ _ _ _ _ _ q400 q404 q357) :); have q406 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q379 q383) q405 :); have q421 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q415 _ q418) (HeckeWeil.Money.payRight _ _ _ q415 _ q420) q355 :); have q422 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q411 q416 q356) q421 :);
        have q424 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ q415 q64 (@HeckeWeil.Money.payRight 10000 q368 _ q385 q64 (@HeckeWeil.Money.payLeft 10000 q367 q396 _ q64
        (HeckeWeil.Money.payLeaf 10000 10000 q64)))) q423 q353 :); have q432 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q429 q423) (HeckeWeil.Money.payLeft _ _ _ q427 _ q431) q352 :); have q441 := (fun
        (q360 : q66 ≤ Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q436 (HeckeWeil.Money.payRight _ _ _ q373 _ q437) q360 :); have q439 := (HeckeWeil.Money.stepLT _ _ _ q424
        (HeckeWeil.Money.stepTL _ _ _ q432 q438) :); have q440 := (HeckeWeil.Money.stepTT _ _ _ q406 (HeckeWeil.Money.stepTT _ _ _ q422 q439) :); (HeckeWeil.Money.crash _ q440 :) :); (HeckeWeil.Money.refuteLe _ _ q441 :)
      have q443 := HeckeWeil.Money.stepTL _ _ _ q41 (HeckeWeil.Money.flipEq _ _ q44)
      have q444 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
        (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q4 99))
      have q445 := HeckeWeil.Money.Translate.r_le _ _ _ _ q444 (HeckeWeil.Money.NormLemma.rr (P u))
      have q446 := HeckeWeil.Money.Translate.yes _ _ q445 (@And.left _ _ (@P_bounds u))
      have q447 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q443) q446
      have q448 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q69) (HeckeWeil.Money.DB.evenPos _ 88000 q447)
      have q449 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 1 q70) q448
      have q450 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
      have q451 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
      have q452 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
      have q453 := HeckeWeil.Money.NormLemma.tr _ _ _ q450 (HeckeWeil.Money.NormLemma.tr _ _ _ q451 q452)
      have q454 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q453
      have q455 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q454
      have q456 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
      have q457 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q455 q456)
      have q458 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q457
      have q459 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
      have q460 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q458 q459) (HeckeWeil.Money.NormLemma.rr q72)
      have q461 := HeckeWeil.Money.NormLemma.tr _ (64 * OfScientific.ofScientific 1 false 20 * q72) _ (HeckeWeil.Money.Translate.rdiv r0 q2) q460
      have q462 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
      have q463 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q464 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
      have q465 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q463 q464)
      have q466 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q465
      have q467 := HeckeWeil.Money.NormLemma.tr _ _ _ q466 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
      have q468 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q467
      have q469 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q468)
      have q470 := HeckeWeil.Money.NormLemma.tr _ _ _ q469 (HeckeWeil.Money.NormLemma.ti1' q70)
      have q471 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q472 := HeckeWeil.Money.NormLemma.tr _ _ _ q471 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
      have q473 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q462 q470) q472
      have q474 := HeckeWeil.Money.NormLemma.ticomm q70 (HeckeWeil.Money.NormLemma.qp 0 1)
      have q475 := HeckeWeil.Money.NormLemma.tr _ (1 / P u ^ (44 * A) * 2⁻¹) _ (HeckeWeil.Money.Translate.rdiv (blurV u) 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q473 q474)
      have q478 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q479 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
      have q480 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q478 q479)
      have q481 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q480
      have q482 := HeckeWeil.Money.NormLemma.tr _ _ _ q481 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
      have q483 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q482
      have q484 := HeckeWeil.Money.Translate.r_le _ _ _ _ q483 (HeckeWeil.Money.NormLemma.rr q2)
      have q485 := HeckeWeil.Money.Translate.yes _ _ q484 (@And.left _ _ (@rows_boundsV u))
      have q486 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q447) q485
      have q487 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q443) q446
      have q489 := HeckeWeil.Money.DB.logPosLe _ _ q443 (HeckeWeil.Money.weakenEq _ _ q44)
      have q490 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
      have q491 := HeckeWeil.Money.LogConst.splitLog 67108863 1 26 0 rfl
      have q492 := HeckeWeil.Money.LogConst.splitLog 6399999999999999999999 24 10 67108863 rfl
      have q493 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have q496 := fun (q1 : ¬r0 / q2 ≤ blurV u / 2) => have q476 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q461 q475) q1 :); have q477 := (HeckeWeil.Money.DB.logPosLt _ _ q449
        (HeckeWeil.Money.refuteLe _ _ q476) :); have q488 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn q70 _ (HeckeWeil.Money.DB.scaleSame 0 1 q70) (@HeckeWeil.Money.DB.Same.nn q69 q70 (HeckeWeil.Money.DB.invSame q69)
        (@HeckeWeil.Money.DB.evenNN _ 44000))) (HeckeWeil.Money.refuteLe _ _ q476) :); have q494 := (HeckeWeil.Money.protectCut _ q271 (HeckeWeil.Money.protectCut _ q296) (HeckeWeil.Money.protectCut _ q327)
        (HeckeWeil.Money.protectCut _ q351) (HeckeWeil.Money.protectCut _ q442) q46 q477 (HeckeWeil.Money.DB.mulLogP _ _ q449) q486 q487 (HeckeWeil.Money.DB.mulLogP _ _ q488) q489 (HeckeWeil.Money.DB.rpLog _ _ _ q39 q40)
        (@HeckeWeil.Money.DB.logPosLe _ q21 (@Real.exp_pos _) q23) q24 q490 q491 q492 (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower (@Real.log_exp _) q493
        (HeckeWeil.Money.DB.mulScale 99 0 q5) (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.powLog (P u) 90000) (Real.log_inv q2) (Real.log_inv q69) (HeckeWeil.Money.DB.powLog (P u) 88000) :);
        (HeckeWeil.Money.badPair _ _ q47 (HeckeWeil.Money.protectCut _ q53 q494) :)
      exact q0 (Classical.byContradiction q496)); intro hsmall)
  (suffices q0 : 0 < blurV u → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fundV u s * Δ + fundV u s * blurV u) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
      have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
      have q5 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q4) (Param.r_eq u.base)
      have q6 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q5)
      have q7 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q3 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
      have q8 := HeckeWeil.Money.Translate.r_le _ _ _ _ q7 (HeckeWeil.Money.NormLemma.rr (P u))
      have q9 := HeckeWeil.Money.Translate.yes _ _ q8 (@And.left _ _ (@P_bounds u))
      have q10 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q6) q9
      let q12 := P u ^ 88000
      have q16 := fun (q11 : q12 ≤ 0) => have q15 := (fun (q13 : 0 < P u) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 88000 q13) q11 :); (HeckeWeil.Money.refuteLt _ _ q15 :)
      have q21 := fun (q17 : q12⁻¹ ≤ 0) => have q20 := (fun (q18 : 0 < q12) => have q19 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q12) q18 :); (HeckeWeil.Money.absurdLt _ _ q19 q17 :) :);
        (HeckeWeil.Money.refuteLt _ _ q20 :)
      have q22 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
      have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q24 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
      have q25 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q23 q24)
      have q26 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q25
      have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
      have q28 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q27
      have q29 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q28)
      have q30 := HeckeWeil.Money.NormLemma.tr _ _ _ q29 (HeckeWeil.Money.NormLemma.ti1' (q12⁻¹))
      have q31 := HeckeWeil.Money.Translate.r_lt _ (blurV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q22 q30)
      have q34 := fun (q1 : ¬0 < blurV u) => have q32 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q31 q1) :); have q33 := (HeckeWeil.Money.protectCut _ q16 (HeckeWeil.Money.protectCut _ q21 q32) :);
        (HeckeWeil.Money.badPair _ _ q10 q33 :)
      exact q0 (Classical.byContradiction q34)); intro hb)
  (suffices q0 : 0 < r0 → (Nat.cast j + Y) * L u ^ 2 ≤ Nat.cast n * (fundV u s * Δ + fundV u s * blurV u) from (by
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
  have hb' : Y ≤ (Δ + blurV u / 2) * (n * (s * u.L^2)) := by
    calc
      _ ≤ ((Δ + r0 / rowsV u) * k) / r0 := by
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
  unfold fundV
  exact le_of_eq (by ring)

end Arch

namespace Jets.WorkshopV

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (J : ArchKitV D.arena) (i : Fin u.cap) (axis : Fin u.dim)

/-- Coarse bucket label. -/
def coarseProbe : D.S ⟶ᵢ fixed (Fin (rowsV u)) :=
  icomp (bucket (rowsV u) _) (hpGet W.probe)

set_option maxHeartbeats 4000000 in
private lemma raw_flow_bound (a b : Fin (rowsV u)) (x y : D.S) (g : Hy Gate)
    (hx : W.coarseProbe x = std a) (hy : W.coarseProbe y = std b)
    (h : (W.frameO J i axis).raw.coeff x y g ≠ 0) :
    a ≤ b ∧ Op.archBdd ((W.frameO J i axis).raw.coeff x y g)
      (D.n * std (depthV u s a - depthV u s b + fundV u s * blurV u)) := by
  obtain ⟨ht,hb⟩ := W.frameO_band J i axis x y g h
  clear h
  have hj := (u.j_sized D.large W.pos (some i)).upper
  have hk := (u.k_sized D.large W.pos).upper
  have hn := Op.cast_pos D.large
  unfold coarseProbe at hx hy
  rw [show (a ≤ b) = (Transfer.Use (a ≤ b)) by rfl]
  (suffices q0 : ∀ (capture : ℕ), ∀ (x22 : Type), ∀ (x23 : Port x22 (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))), ∀ (x24 : x22), ∀ (x25 : x22), ((x23.get x24).val ≤ (x23.get x25).val) → ∀ (x27 : Matrix x22 x22 (MonoidAlgebra
     (↥D.K) Gate)), ∀ (x28 : Gate), (∀ (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (x27 x24 x25).coeff x28)‖ ≤ Real.exp ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s (some i))) + Nat.cast (x23.get x25).val - Nat.cast
     (x23.get x24).val) * ParamV.L u ^ 2)) → ((bucketStd (rowsV u) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) ∘ x23.get) x24 = a) → ((bucketStd (rowsV u) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) ∘ x23.get) x25 = b) → (Nat.cast
     (upDy (Nat.cast capture * ParamV.jScale u s (some i))) ≤ Nat.cast (nat_lit 2) * (Nat.cast capture * ParamV.jScale u s (some i))) → (Nat.cast (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) ≤ Nat.cast
     (nat_lit 2) * (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) → (@LT.lt ℝ _ 0 (Nat.cast capture)) → a ≤ b ∧ ∀ (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (x27 x24 x25).coeff x28)‖ ≤ Real.exp
     (Nat.cast capture * (depthV u s a - depthV u s b + fundV u s * blurV u)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := GermKit.U.standard Type
      let q8 := D.S
      let q10 := s * ParamV.L u ^ 2
      let q13 := ParamV.k u q4 s
      let q16 := ProbeV u q4 s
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
      let q67 := (frameO W J i axis).raw
      have q70 := @coeff._proof_1 q8 ↥D.K Gate (IntermediateField.toField D.K) q67 x y g
      let q77 := coeff q67 x y g
      let q79 := ParamV.j u q4 s (some i)
      let q80 : (Hy ℝ) := hnatCast q79
      let q81 : (Hy ℝ) := hnatCast q54
      let q82 := q80 + q81
      let q83 : (Hy ℝ) := hnatCast q47
      let q84 := q82 - q83
      let q85 := std (ParamV.L u ^ 2)
      let q86 := ParamV.jScale u s (some i)
      let q90 := fixed ℝ
      let q118 := fixed (Fin (rowsV u))
      have q119 := instNeZeroNatRowsV u
      let q120 := bucket (rowsV u) q13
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
      let q224 := std (depthV u s a - depthV u s b + fundV u s * blurV u)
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
        ParamV.L u ^ 2) q111 (@Transfer.tr_std q63.stage ℝ (ParamV.L u ^ 2)) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q84 q85) _ q112 :); have q247 := (fun (q68 : ShelfModel.Sample → Gate)
        (q69 : Rep q63.stage g q68) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ g _ q68 q75 q69 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ q77 _ (fun i => DFunLike.coe (q64 i
        (q25 (q27.run (q57.run (q63.run i)))) (q28 (q57.run (q63.run i)))).coeff (q68 i)) (@Transfer.Prog.models_empty q63.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q76) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _
        (q84 * q85) _ (fun i => (Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run i)))))) * q86)) + Nat.cast ((q20 (q24.run (q27.run (q57.run (q63.run i))))).get (q28 (q57.run (q63.run i)))).val - Nat.cast ((q20
        (q24.run (q27.run (q57.run (q63.run i))))).get (q25 (q27.run (q57.run (q63.run i))))).val) * ParamV.L u ^ 2) q78 q113 :); have q115 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (v : Arch ↥D.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q114 :); have q246 := (fun (q116 : Reidx q63.stage) (q117 : ∀ (i : ShelfModel.Sample) (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (q64 (q116.run i) (q25 (q27.run
        (q57.run (q63.run (q116.run i))))) (q28 (q57.run (q63.run (q116.run i))))).coeff (q68 (q116.run i)))‖ ≤ Real.exp ((Nat.cast (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q86)) + Nat.cast ((q20
        (q24.run (q27.run (q57.run (q63.run (q116.run i)))))).get (q28 (q57.run (q63.run (q116.run i))))).val - Nat.cast ((q20 (q24.run (q27.run (q57.run (q63.run (q116.run i)))))).get (q25 (q27.run (q57.run (q63.run
        (q116.run i)))))).val) * ParamV.L u ^ 2)) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) (@Transfer.Prog.models_empty q116.stage)
        (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q59 q63) q116) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rowsV u)) q123 (@Transfer.tr_std q116.stage Type (Fin (rowsV u))) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) (@Transfer.Prog.models_empty q116.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q24) q27) q57) q63) q116) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q125 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10)) (@Transfer.Prog.models_empty q116.stage) q126 :);
        have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q44 _ (fun i => Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run
        (q116.run i))))))) * q10))) q123 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rowsV u)) q129 (@Transfer.tr_std q116.stage Type (Fin (rowsV u))) :);
        have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ q119 q13) _ q127 :); have q133 := (@Transfer.Prog.models_push q116.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120
        (fun i => ⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10))⟩, Fin (rowsV u)⟩) (fun i => bucketStd
        (rowsV u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10))) q130 q131 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q8 q44) _ q23 _ (fun i => q20 (q24.run
        (q27.run (q57.run (q63.run (q116.run i)))))) q129 (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ q37 q57) q63) q116) :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q8 q44 q23) _ q134 :); have q137 := (@Transfer.Prog.models_push q116.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q136 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120) q121 (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run (q116.run i))))))) * q10))⟩, Fin (rowsV u)⟩, bucketStd (rowsV u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10))⟩) (fun i => (q20 (q24.run (q27.run (q57.run
        (q63.run (q116.run i)))))).get) q133 q135 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q8 q44 q118 q120 q121) _ q137 :); have q140 := (@Transfer.Prog.models_push q116.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q139 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q118) q122 (fun i =>
        ⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))⟩, Fin (rowsV u)⟩) (fun i => bucketStd (rowsV u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run i))))))) * q10)) ∘ (q20
        (q24.run (q27.run (q57.run (q63.run (q116.run i)))))).get) q124 q138 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ x _ (fun i => q25 (q27.run (q57.run (q63.run (q116.run i))))) q140
        (@Rep.reidx _ q8 _ x _ q73 q116) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q118 q122 x) _ q141 :); have q143 := (Transfer.tr_eq _ _ (ieval q122 x) _ _ _ q142 (@Transfer.tr_std q116.stage (Fin
        (rowsV u)) a) :); have q245 := (fun (q144 : Reidx q116.stage) (q145 : ∀ (i : ShelfModel.Sample), (bucketStd (rowsV u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10)) ∘ (q20
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))).get) (q25 (q27.run (q57.run (q63.run (q116.run (q144.run i)))))) = a) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q19.run
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) (@Transfer.Prog.models_empty q144.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q59 q63) q116) q144) :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rowsV u)) q146 (@Transfer.tr_std q144.stage Type (Fin (rowsV u))) :); have q148 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q24) q27) q57) q63) q116) q144 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q19.run (q24.run (q27.run (q57.run (q63.run
        (q116.run (q144.run i)))))))) (@Transfer.Prog.models_empty q144.stage) q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10)) (@Transfer.Prog.models_empty q144.stage) q150 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q44 _ (fun i => Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))) q146 q152 :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q118 _ (fun i => Fin (rowsV u)) q153 (@Transfer.tr_std q144.stage Type (Fin (rowsV u))) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _
        (@bucket._proof_1 _ q119 q13) _ q151 :); have q156 := (@Transfer.Prog.models_push q144.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120 (fun i => ⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run
        (q57.run (q63.run (q116.run (q144.run i)))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))⟩, Fin (rowsV u)⟩) (fun i => bucketStd (rowsV u) (upDy (Nat.cast (q2 (q19.run
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))) q154 q155 :); have q157 := (Rep.reidx (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ (@Rep.reidx _ q22 _ q23 _ q37 q57) q63) q116) q144 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q8 q44) _ q23 _ (fun i => q20 (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))) q153 q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q8 q44 q23) _ q158 :); have q160 := (@Transfer.Prog.models_push q144.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q136 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q132 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q44) q118) q120) q121 (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))⟩, Fin (upDy (Nat.cast (q2 (q19.run
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))⟩, Fin (rowsV u)⟩, bucketStd (rowsV u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10))⟩) (fun i => (q20
        (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))).get) q156 q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q8 q44 q118 q120 q121) _ q160 :);
        have q162 := (@Transfer.Prog.models_push q144.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q139 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q7 Transfer.Prog.empty q8) q118) q122 (fun i => ⟨⟨PUnit.unit, q5 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))⟩, Fin (rowsV u)⟩) (fun i => bucketStd (rowsV u) (upDy (Nat.cast (q2 (q19.run (q24.run
        (q27.run (q57.run (q63.run (q116.run (q144.run i)))))))) * q10)) ∘ (q20 (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run i))))))).get) q147 q161 :); have q163 := (Rep.reidx (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y _
        (@Rep.reidx _ q8 _ y q28 q29 q57) q63) q116) q144 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ (fun i => q28 (q57.run (q63.run (q116.run (q144.run i))))) q162 q163 :);
        have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q118 q122 y) _ q164 :); have q166 := (Transfer.tr_eq _ _ (ieval q122 y) _ _ _ q165 (@Transfer.tr_std q144.stage (Fin (rowsV u)) b) :); have q244 := (fun
        (q167 : Reidx q144.stage) (q168 : ∀ (i : ShelfModel.Sample), (bucketStd (rowsV u) (upDy (Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run i))))))))) * q10)) ∘ (q20 (q24.run (q27.run (q57.run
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
        have q229 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q224 _ (fun i => depthV u s a - depthV u s b + fundV u s * blurV u) q228 (@Transfer.tr_std _ ℝ _) :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q173 q224) _ q229 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q231 _ (fun i => Nat.cast (q2 (q19.run (q24.run (q27.run (q57.run (q63.run (q116.run (q144.run (q167.run
        (q185.run (q202.run (q209.run i)))))))))))) * (depthV u s a - depthV u s b + fundV u s * blurV u)) q223 q230 :); have q233 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (v : Arch ↥D.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q232 :); have q234 := (Transfer.tr_and (Transfer.Use (a ≤ b)) (archBdd q77 q231) _ _ (@Transfer.tr_const q209.stage (a ≤ b)) q233 :); have q239 := (fun
        (q235 : ShelfModel.Sample) => let q236 := (q185.run (q202.run (q209.run q235)) :); let q237 := (q144.run (q167.run q236) :); (q0 _ _ _ _ _ (q58 (q63.run (q116.run q237))) _ _ (q117 q237) (q145 (q167.run q236)) (q168 q236) (q186
        (q202.run (q209.run q235))) (q203 (q209.run q235)) (q210 q235) :) :); (Transfer.doneBase q209.stage _ (Transfer.finish _ _ q234 q239) :) :); (Transfer.dischargeProof _ _ _ hn _ q208 q241 :) :);
        (Transfer.dischargeProof _ _ _ hk _ q201 q242 :) :); (Transfer.dischargeProof _ _ _ hj _ q184 q243 :) :); (Transfer.dischargeProof _ _ _ hy _ q166 q244 :) :); (Transfer.dischargeProof _ _ _ hx _ q143 q245 :) :);
        (Transfer.dischargeProof _ _ _ hb _ q115 q246 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63.stage Type Gate) q247 :) :); (Transfer.discharge _ _ q66 _ _ q62 q249 :) :);
        (Transfer.dischargeProof _ _ _ ht _ q56 q250 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q19) q24) q251 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q19) q253 :) :);
        (Transfer.discharge _ _ q22 _ _ q18 q255 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q256 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q258 :)
      exact Transfer.doneClose _ _ q260); clear x y g hx hy ht hb hj hk hn; intro capture capture capture x y ht capture g hb hx hy hj hk hn)
  rw [← hx, ← hy]
  refine ⟨bucketStd_mono ht, fun v => (hb v).trans (Real.exp_le_exp.mpr ?_)⟩
  norm_num at hj hk
  exact priceV W.pos hn hj hk ht

lemma frameO_flow :
    Flow (D := D.script) W.coarseProbe (depthV u s) (fundV u s * blurV u) (W.frameO J i axis).raw :=
  flow_of_coeffV (depth_antiV W.pos) (by (set_option backward.isDefEq.respectTransparency false in
                                          let q3 := (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u.base))) ^ 4
                                          let q4 := q3 * s
                                          have q9 := fun (q2 : q4 < 0) (q5 : 0 ≤ q3) => have q8 := (fun (q6 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q5 q6) q2 :); (HeckeWeil.Money.refuteLe _ _ q8 :)
                                          let q11 := ParamV.P u ^ 88000
                                          have q16 := fun (q10 : q11⁻¹ * q4 < 0) (q12 : 0 ≤ q11⁻¹) => have q15 := (fun (q13 : 0 ≤ q4) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q12 q13) q10 :);
                                            (HeckeWeil.Money.refuteLe _ _ q15 :)
                                          have q17 := HeckeWeil.Money.NormLemma.rr (Real.log (Nat.cast (Param.r u.base)))
                                          have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q17 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                          have q19 := HeckeWeil.Money.NormLemma.ticomm (Real.log (Nat.cast (Param.r u.base))) (HeckeWeil.Money.NormLemma.qp 99 0)
                                          have q20 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q18 q19) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                          have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@HeckeWeil.Money.NormLemma.rpnat _ 3)
                                          have q22 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Real.log (Nat.cast (Param.r u.base)) * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _
                                            (HeckeWeil.Money.Translate.rpowN (ParamV.L u) 4) q21
                                          have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q22
                                          have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (HeckeWeil.Money.NormLemma.ticomm s q3)
                                          have q25 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ (44 * Param.A))
                                          have q26 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (44 * Param.A)
                                          have q27 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                          have q28 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
                                          have q29 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q27 q28)
                                          have q30 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q29
                                          have q31 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 87999
                                          have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31)
                                          have q33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q32)
                                          have q34 := HeckeWeil.Money.NormLemma.tr _ _ _ q33 (HeckeWeil.Money.NormLemma.ti1' (q11⁻¹))
                                          have q35 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q24 (HeckeWeil.Money.NormLemma.tr _ _ _ q25 q34)
                                          have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ q35 (HeckeWeil.Money.NormLemma.ticomm q4 (q11⁻¹))
                                          have q37 := HeckeWeil.Money.Translate.r_le _ (fundV u s * blurV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q36
                                          have q39 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q11) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 44000)
                                          have q42 := fun (q1 : ¬0 ≤ fundV u s * blurV u) => have q38 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q37 q1) :); have q40 := (HeckeWeil.Money.protectCut _ q9
                                            (HeckeWeil.Money.protectCut _ q16 q38 q39) (@HeckeWeil.Money.DB.evenNN _ 2) :); (HeckeWeil.Money.badPair _ _ q40 (HeckeWeil.Money.relax _ _ (@pos u D s W)) :)
                                          exact Classical.byContradiction q42)) (W.frameO_valid J i axis).good
    (W.raw_flow_bound J i axis)

lemma testO_flow {M : Type} (l : LayoutV u M) (β : M → ℤ) :
    Flow W.coarseProbe (depthV u s) (fundV u s * blurV u) (W.testO J l i β axis) := by
  refine flow_of_coeffV (depth_antiV W.pos) (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q3 := (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u.base))) ^ 4
                                                 let q4 := q3 * s
                                                 have q9 := fun (q2 : q4 < 0) (q5 : 0 ≤ q3) => have q8 := (fun (q6 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q5 q6) q2 :); (HeckeWeil.Money.refuteLe _ _ q8 :)
                                                 let q11 := ParamV.P u ^ 88000
                                                 have q16 := fun (q10 : q11⁻¹ * q4 < 0) (q12 : 0 ≤ q11⁻¹) => have q15 := (fun (q13 : 0 ≤ q4) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q12 q13) q10 :);
                                                   (HeckeWeil.Money.refuteLe _ _ q15 :)
                                                 have q17 := HeckeWeil.Money.NormLemma.rr (Real.log (Nat.cast (Param.r u.base)))
                                                 have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q17 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                 have q19 := HeckeWeil.Money.NormLemma.ticomm (Real.log (Nat.cast (Param.r u.base))) (HeckeWeil.Money.NormLemma.qp 99 0)
                                                 have q20 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q18 q19) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                 have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@HeckeWeil.Money.NormLemma.rpnat _ 3)
                                                 have q22 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Real.log (Nat.cast (Param.r u.base)) * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _
                                                   (HeckeWeil.Money.Translate.rpowN (ParamV.L u) 4) q21
                                                 have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q22
                                                 have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (HeckeWeil.Money.NormLemma.ticomm s q3)
                                                 have q25 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ (44 * Param.A))
                                                 have q26 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (44 * Param.A)
                                                 have q27 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                 have q28 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
                                                 have q29 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q27 q28)
                                                 have q30 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q29
                                                 have q31 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 87999
                                                 have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31)
                                                 have q33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q32)
                                                 have q34 := HeckeWeil.Money.NormLemma.tr _ _ _ q33 (HeckeWeil.Money.NormLemma.ti1' (q11⁻¹))
                                                 have q35 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q24 (HeckeWeil.Money.NormLemma.tr _ _ _ q25 q34)
                                                 have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ q35 (HeckeWeil.Money.NormLemma.ticomm q4 (q11⁻¹))
                                                 have q37 := HeckeWeil.Money.Translate.r_le _ (fundV u s * blurV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q36
                                                 have q39 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q11) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 44000)
                                                 have q42 := fun (q1 : ¬0 ≤ fundV u s * blurV u) => have q38 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q37 q1) :); have q40 := (HeckeWeil.Money.protectCut _ q9
                                                   (HeckeWeil.Money.protectCut _ q16 q38 q39) (@HeckeWeil.Money.DB.evenNN _ 2) :); (HeckeWeil.Money.badPair _ _ q40 (HeckeWeil.Money.relax _ _ (@pos u D s W)) :)
                                                 exact Classical.byContradiction q42)) (W.testO_good ..) ?_
  intro a b x y g hx hy
  rw [testO_eq, FrameV.coeff_test]
  exact W.raw_flow_bound J i axis _ _ _ _ _ hx hy

end Jets.WorkshopV
end OAI.NumberTheory.ShaFiniteness
