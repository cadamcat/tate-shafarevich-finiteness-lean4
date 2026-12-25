-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Leaf
public import OAI.NumberTheory.ShaAV.SF.Assembly.Discrepancy

/- Modified from ShaFiniteness.Assembly.Harvest; see also credits in ShaFiniteness. -/

/-!
# Threshold selection on a leaf
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Activation Terminal

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

namespace LeafV
variable (x : LeafV a n k)

def gap (i : Step n k) (b : Bool) (M N : x.scene.Cut) : ℝ :=
  ∑ w ∈ (x.event i b).ev,
    dist (x.scene.dose.bar x.scene.slot w u.P
      ((x.scene.P.vert (Op.gate ((x.event i b).gate w))).map M))
      (x.scene.dose.bar x.scene.slot w u.P N)

def toll (i : Step n k) (b : Bool) (M N : x.scene.Cut) : ℝ :=
  proxyV u x.s a.script.g (x.event i b).ev.card
    (x.scene.dose.cost x.scene.slot M)
    (x.scene.dose.cost x.scene.slot N)
    (x.gap i b M N)

def credit (M : x.scene.Cut) := pair (indic M) (x.scene.showFlag x.signal)

open MeasureTheory

omit [TapeTheory] [FlagTheory] [PriceTheory] in
private lemma window_size : volume.real window ≤ 1e21 := by
  norm_num [window,Real.volume_real_Ioc,ParamV.C0]

variable {J K : x.scene.Flag}

lemma credit_integral (hj : x.scene.Test J) :
    (∫ t in window, x.credit (cut J t)) = pair J (x.scene.showFlag x.signal) := by
  rw [← spread_pair,
    hj.simple.spread_eq (by simp) hj.cap, ind_top, pair_anchor_left,
    (x.S.embed_realize x.scene.slot).len_push, x.len_signal]
  simp only [mul_zero, zero_add]
  rfl

lemma cost_small (hj : x.scene.Test J) :
    SmallIntegral window (fun t => x.scene.dose.cost x.scene.slot (cut J t)) (u.X ^ 52 * x.s) :=
  ⟨hj.simple.integrableOn _, hj.cost.trans
    (by change scale x.scene.q * _ ≤ _ * scale x.scene.q; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 qi2 qi3
                                                           let q2 := scale (scene x).q
                                                           let q3 : ℝ := Nat.cast (Param.r u.base)
                                                           let q4 := q3 ^ 51
                                                           let q5 := HeckeWeil.Money.scale 1 (Real.log q2) + HeckeWeil.Money.scale 1 (Real.log q4)
                                                           let q6 := Real.log (q4 * q2)
                                                           let q7 : ℝ := Nat.cast u.base.t
                                                           let q8 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7))
                                                           let q9 := HeckeWeil.Money.scale 1 q6 + q8
                                                           let q10 := q5 + q9
                                                           let q11 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7)
                                                           let q12 := Real.log (q3 ^ 52)
                                                           let q13 := q11 + HeckeWeil.Money.scale 1 q12
                                                           let q14 := Real.log q3
                                                           let q15 := Real.log (q3 ^ 52 * q2)
                                                           let q16 := HeckeWeil.Money.scale 1 q15
                                                           have q17 := HeckeWeil.Money.payLeft _ _ _ q16 _ (HeckeWeil.Money.payLeaf 0 52 q14)
                                                           have q18 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q17)
                                                           let q19 := HeckeWeil.Money.scale 0 q14 + q16
                                                           let q20 := HeckeWeil.Money.scale 52 q14 + q16
                                                           have q21 := HeckeWeil.Money.payScale 1 52 (q13 + q19 + q10) (q13 + q20 + q10) q14 q18
                                                           have q22 := HeckeWeil.Money.payLeft _ _ _ q10 _ (@HeckeWeil.Money.payLeft 1 q13 _ q19 q12 (@HeckeWeil.Money.payRight 1 _ _ q11 q12 (@HeckeWeil.Money.payLeaf 1 1 q12)))
                                                           have q23 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q3 52)
                                                           let q24 := q11 + HeckeWeil.Money.scale 2 q12
                                                           let q25 := q24 + q19
                                                           have q26 := HeckeWeil.Money.payRight _ _ _ q25 _ (@HeckeWeil.Money.payLeft 1 _ q5 q9 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                           let q27 := HeckeWeil.Money.scale 1 (Real.log q2) + HeckeWeil.Money.scale 0 (Real.log q4) + q9
                                                           have q28 := HeckeWeil.Money.payLeft _ _ _ q27 _ (@HeckeWeil.Money.payRight 51 q19 _ q24 q14 (@HeckeWeil.Money.payLeft 51 _ _ q16 q14 (@HeckeWeil.Money.payLeaf 0 51 q14)))
                                                           let q29 := HeckeWeil.Money.scale 51 q14 + q16
                                                           have q30 := HeckeWeil.Money.payScale 1 51 (q25 + q27) (q24 + q29 + q27) q14 q28
                                                           have q31 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q3 51)
                                                           have q32 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q21 q22 q23) (HeckeWeil.Money.payLe _ _ _ _ _ _ q26 q30 q31)
                                                           have q33 := HeckeWeil.Money.payLeft _ _ _ q27 _ (@HeckeWeil.Money.payLeft 1 _ q24 q29 _ (@HeckeWeil.Money.payLeft 1 _ q11 _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                           let q34 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7)
                                                           let q35 := q34 + HeckeWeil.Money.scale 2 q12 + q29
                                                           have q36 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7) :)
                                                           have q37 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q36
                                                           have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q2) + HeckeWeil.Money.scale 0 (Real.log q4)) _ q37
                                                           have q39 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q7 _ (@HeckeWeil.Money.NormLemma.ticomm q7 _) (@HeckeWeil.Money.relax _ _
                                                             (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                                           have q40 := HeckeWeil.Money.payLe _ _ _ _ _ _ q33 (HeckeWeil.Money.payRight _ _ _ q35 _ q38) q39
                                                           have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)) :) _ (HeckeWeil.Money.payLeaf 0 1 q6)
                                                           have q42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q2) + HeckeWeil.Money.scale 0 (Real.log q4)) _ q41
                                                           let q43 := HeckeWeil.Money.scale 0 q6
                                                           have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q2)) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q4))
                                                           have q45 := HeckeWeil.Money.payLeft _ _ _ (q43 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)) :) _ q44
                                                           have q46 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q4)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q2))
                                                           have q47 := HeckeWeil.Money.payLeft _ _ _ (q43 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)) :) _ q46
                                                           have q48 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q35 _ q45) (HeckeWeil.Money.payRight _ _ _ q35 _ q47)
                                                           have q49 := HeckeWeil.Money.relax _ _ (scale_pos ((scene x).q))
                                                           have q50 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q3 26) q49
                                                           have q51 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 51)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 51)
                                                             (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 50))
                                                             (@HeckeWeil.Money.NormLemma.rpnat q3 50))
                                                           have q52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q51
                                                           have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ q52 (HeckeWeil.Money.NormLemma.ticomm q2 q4)
                                                           have q54 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 52)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 52)
                                                             (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 51))
                                                             (@HeckeWeil.Money.NormLemma.rpnat q3 51))
                                                           have q55 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q54 (HeckeWeil.Money.NormLemma.rr q2)
                                                           let q61 := q5 + (q43 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)))
                                                           have q62 := HeckeWeil.Money.payLeft _ _ _ q61 _ (@HeckeWeil.Money.payLeft 1 _ _ q29 q12 (@HeckeWeil.Money.payRight 1 _ _ q34 q12 (@HeckeWeil.Money.payLeaf 1 1 q12)))
                                                           have q63 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q62 (HeckeWeil.Money.payRight _ _ _ q35 _ q47)
                                                           let q64 := q34 + HeckeWeil.Money.scale 1 q12
                                                           have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51 q14) _ (HeckeWeil.Money.payLeaf 1 1 q15)
                                                           have q66 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payRight _ _ _ q64 _ q65)
                                                           have q67 := HeckeWeil.Money.DB.rpPos _ q7 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                             (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q7)))
                                                           have q69 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q68
                                                           have q70 := HeckeWeil.Money.Translate.yes _ _ q69 (Param.r_eq u.base)
                                                           have q71 := HeckeWeil.Money.stepTL _ _ _ q67 (HeckeWeil.Money.flipEq _ _ q70)
                                                           have q72 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 52 q71) (scale_pos ((scene x).q))
                                                           have q73 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q72)
                                                           let q74 := q5 + (q43 + q8)
                                                           have q75 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q15) _ (HeckeWeil.Money.payLeaf 51 1 q14)
                                                           have q76 := HeckeWeil.Money.payLeft _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q64 _ q75)
                                                           have q77 := HeckeWeil.Money.DB.logPosLe _ _ q67 (HeckeWeil.Money.flipEq _ _ q70)
                                                           have q78 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q61 _ _ (@HeckeWeil.Money.payRight 1 _ _ q5 _ (@HeckeWeil.Money.payRight 1 q8 _ q43 _ q36))) q76 q77
                                                           have q79 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q66 q73) q78
                                                           have q81 := HeckeWeil.Money.payLeft _ _ _ q10 _ (@HeckeWeil.Money.payLeft 1 q64 q13 q20 _ (@HeckeWeil.Money.payLeft 1 q34 q11 _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                           have q90 := fun (q82 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q83 : HeckeWeil.Money.scale 10000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q85 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                             (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q82 :); have q86 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                             (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 0 48045692 _))) q83 :); have q89 := (fun (q84 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q87 := (HeckeWeil.Money.stepTL _ _ _ q86
                                                             (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q84) :);
                                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q85 q87) :) :); (HeckeWeil.Money.refuteLe _ _ q89 :)
                                                           have q91 := HeckeWeil.Money.protectCut _ q90 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                           have q92 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                           have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                           have q94 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q93
                                                           have q95 := HeckeWeil.Money.NormLemma.tr _ _ _ q94 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                           have q96 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q95
                                                           have q97 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q96) (HeckeWeil.Money.NormLemma.rr q7)
                                                           have q98 := HeckeWeil.Money.Translate.yes _ _ q97 (Param.t_big u.base)
                                                           have q99 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q98
                                                           have q100 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q81 (HeckeWeil.Money.DB.mulPP _ _ q91 q99)
                                                           have q103 := fun (q1 : (¬q2 * ParamV.X u ^ 51 ≤ ParamV.X u ^ 52 * q2 :)) => have q56 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q53 q55) q1 :);
                                                             have q57 := (HeckeWeil.Money.stepLT _ _ _ q50 (HeckeWeil.Money.refuteLe _ _ q56) :); have q58 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q57) :);
                                                             have q59 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q35 _ q42) q48 q58 :); have q60 := (HeckeWeil.Money.stepLL _ _ _ q32
                                                             (HeckeWeil.Money.stepLL _ _ _ q40 q59) :); have q80 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q74 q15 (@HeckeWeil.Money.payRight 1 q20 _ q64 q15
                                                             (@HeckeWeil.Money.payRight 1 q16 _ _ q15 (HeckeWeil.Money.payLeaf 1 1 q15)))) (@HeckeWeil.Money.payRight 1 q74 q10 _ q6 (@HeckeWeil.Money.payRight 1 _ q9 q5 q6
                                                             (@HeckeWeil.Money.payLeft 1 q43 _ q8 q6 (HeckeWeil.Money.payLeaf 0 1 q6)))) (@HeckeWeil.Money.DB.logPosLt _ _ q72 (HeckeWeil.Money.refuteLe _ _ q56)) :);
                                                             have q101 := (HeckeWeil.Money.stepLT _ _ _ q79 (HeckeWeil.Money.stepTT _ _ _ q80 q100) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q60 q101) :)
                                                           exact Classical.byContradiction q103))⟩

lemma toll_small (hj : x.scene.Test J) (hk : x.scene.Test K)
    {i} (b) (h : x.scene.Tracks J (x.switch i) K) :
    SmallIntegral window (fun t => x.toll i b (cut J t) (cut K t)) (x.s / (u.Y : ℝ) ^ 15) := by
  refine proxy_smallV window_size x.pos a.script.g_pos (x.event i b).card_pos
    (x.event i b).mass (x.cost_small hj) (x.cost_small hk) ?_
  simp_rw [gap, dist_comm _ (x.scene.dose.bar _ _ _ (cut K _))]
  have t := discrepancyV (x.event i b).ne x.pos window ?_ (h _ _ (x.realizes i b))
  · convert t using 1
    funext w
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [x.scene.cut_screen, x.scene.cut_screen, SceneV.targetFlag, BAction.cut_route]
    rfl
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     have q2 := @ActDataV.nf u a
     have q3 := @ActDataV.gal u a
     let q4 := scene x
     let q5 := (FS.Dose.can (SceneV.dose q4) (SceneV.slot q4) (Square.Stamp.width (SceneV.slot q4).val)).face
     let q7 := s x * ParamV.P u
     have q10 := @WC.cFull (FinPlace (ActDataV.script a).K) (Script.wt (ActDataV.script a)) q4.S.W
     have q11 := @SceneV.Cut._proof_1 qi1 qi2 u a q4
     have q12 := @congrArg _ Prop (total (SceneV.Cut q4)) _ (fun _a => ParamV.P u * _a ≤ q7) (@SceneV.vol qi1 qi2 u a q4)
     have q13 := @congrArg _ Prop _ _ (fun _a => ParamV.P u * _a ≤ q7) (actSlot_width q4.q)
     let q15 := HeckeWeil.Money.NormLemma.qp 0 9 * q7
     let q16 := HeckeWeil.Money.scale 0 q15
     let q17 := HeckeWeil.Money.scale 10 q7 + q16
     let q18 := HeckeWeil.Money.scale 10 q15
     have q19 := HeckeWeil.Money.payScale 1 10 q17 (HeckeWeil.Money.scale 10 q7 + q18) q15 (@HeckeWeil.Money.payRight 10 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10 _))
     have q20 := HeckeWeil.Money.payLeft _ _ _ q16 _ (HeckeWeil.Money.payLeaf 10 1 q7)
     have q21 := HeckeWeil.Money.payScale 1 1 q17 (HeckeWeil.Money.scale 11 q7 + q16) q7 q20
     have q22 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulScale 0 9 q7)
     have q23 := HeckeWeil.Money.payLeft _ _ _ q16 _ (HeckeWeil.Money.payLeaf 1 10 q7)
     have q24 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ (HeckeWeil.Money.payLeaf 0 10 q15)
     have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q26 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
     have q27 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q28 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q29 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q30 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q28 q29
     have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q27 q30)
     have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q31) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q32
     have q34 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have q35 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (HeckeWeil.Money.NormLemma.tr _ _ _ q33 q34)
     have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q35
     have q37 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (s x)) q36
     have q38 := HeckeWeil.Money.NormLemma.ticomm (s x) (HeckeWeil.Money.NormLemma.qp 0 9)
     have q39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.tr _ _ _ q37 q38)
     have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ q39 (@HeckeWeil.Money.NormLemma.tr _ _ q15 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ _ _))
     have q41 := HeckeWeil.Money.Translate.r_le _ _ _ _ q40 (HeckeWeil.Money.NormLemma.rr q7)
     have q43 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payLeaf 1 9 q7)
     have q44 := HeckeWeil.Money.relax _ _ (@pos qi1 qi2 qi3 u a n k x)
     have q45 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
     have q46 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
     have q47 := HeckeWeil.Money.Translate.r_le _ _ _ _ q46 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     have q48 := HeckeWeil.Money.Translate.yes _ _ q47 (@And.left _ _ (@ParamV.P_bounds u))
     have q49 := HeckeWeil.Money.DB.mulNN _ _ q44 (HeckeWeil.Money.stepLL _ _ _ q45 q48)
     have q50 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 1 q7 + q18)
     have q53 := fun (q14 : ¬ParamV.P u * (s x * 0.1) ≤ q7) => have q42 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q41 q14) :); have q51 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q23 q24 q42) (HeckeWeil.Money.payLe _ _ _ _ _ _ q50 q43 q49) :); have q52 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q19 q21 q22) q51 :); (HeckeWeil.Money.crash _ q52 :)
     have q54 := Eq.mpr (id q13) (id (Classical.byContradiction q53))
     have q55 := @id (ParamV.P u * total (Stage.Obj.Cut q5.obj) ≤ q7) (Eq.mpr (id q12) q54)
     exact fun (q1 : FinEmb (ActDataV.script a).K a.arena.p) => have q6 := (@instFThOfFlagTheory (Stage.Obj.Cut (WC.Contour.bar q5 ⟨a.arena.p, q1⟩ (ParamV.P u))) qi2 :); have q8 := (@congrArg _ Prop _ _ (fun _a => _a ≤ q7)
       (@rate_F _ _ q6) :); have q9 := (@congrArg _ Prop _ _ (fun _a => _a ≤ q7) (Grade.total_eq (@SceneV.grade qi1 qi2 u a q4 q1)) :); (Eq.mpr (id q8) (Eq.mpr (id q9) q55) :))

/-- One threshold (hence one base mask) pays all tests. -/
lemma harvest (h : x.scene.Active) :
    ∃ (M : x.scene.Cut) (N : Step n k → x.scene.Cut),
      x.scene.S.Mask x.scene.slot M ∧ (∀ i, x.scene.S.Mask x.scene.slot (N i)) ∧
      AheadV (targetV u) x.s (x.credit M) (fun i b => x.toll i b M (N i)) := by
  obtain ⟨J,hj,sig,tr⟩ := h
  choose K hk track using (fun i => tr (x.switch i))
  obtain ⟨t,-,good⟩ := aheadV measurableSet_Ioc window_size x.dim x.pos
    (hj.simple.integrableOn x.credit)
    (by
      have nn : 0 ≤ shrinkV u := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : ℝ := Nat.cast u.Y
                                     have q3 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                     have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ q3 (HeckeWeil.Money.NormLemma.rpnat q2 3)
                                     have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 4) q4
                                     have q6 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q5)
                                     have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q6 (HeckeWeil.Money.NormLemma.ti1' ((q2 ^ 4)⁻¹ :))
                                     have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q2 ^ 4 :)) q7
                                     have q9 := HeckeWeil.Money.Translate.r_le _ (shrinkV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q8
                                     have q11 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (q2 ^ 4 :)) (HeckeWeil.Money.DB.evenNN q2 2)
                                     have q12 := fun (q1 : ¬0 ≤ shrinkV u) => have q10 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q9 q1) :); (HeckeWeil.Money.badPair _ _ q10 q11 :)
                                     exact Classical.byContradiction q12)
      rw [x.credit_integral hj, x.show_signal, pair_dil_right nn]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left sig nn)
      change x.s / _ ≤ shrinkV u * (x.s / _)
      rw [shrinkV, div_mul_div_comm, one_mul, ← pow_add])
    (fun i b => x.toll_small hj (hk i) b (track i))
  exact ⟨_, _, hj.mask t, fun i => (hk i).mask t, good⟩

end LeafV
end Assembly
end OAI.NumberTheory.ShaFiniteness
