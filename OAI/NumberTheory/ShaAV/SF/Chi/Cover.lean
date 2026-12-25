-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Chi.Walk
public import OAI.NumberTheory.ShaAV.SF.Chi.Rebate
public import OAI.NumberTheory.ShaFiniteness.Chi.Cover

/- Modified from ShaFiniteness.Chi.Cover; see also credits in ShaFiniteness. -/

/-!
# Fixed shield and leakage bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.SceneV
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

/-- Depth on the old bar, large enough to see every weight. -/
def dive : ℝ := max 0 (- (actSlot c.q).lo d.arena.p (- (3*c.cash)))

lemma dive_nn : 0 ≤ c.dive := le_max_left ..

variable (w : FinEmb d.K d.arena.p)

def wind (a) := warpIso ((c.day w).see (d.script.gates (c.ripple w a)))

lemma wind_safe (a σ) : c.ripple w a σ ∈ (c.day w).safe :=
  fun z => c.l.mark_shift _ z

lemma wind_iris (a x) :
    (c.day w).iris (c.P.route (c.ripple w a) x) =
      push (c.wind w a) ((c.day w).iris x) :=
  (c.day w).iris_route (c.wind_safe w a) x

abbrev cover (x : ℝ) := (c.day w).film (c.R w x)

lemma cover_fixed (a x) : c.wind w a (c.cover w x) = c.cover w x := by
  have h := (c.day w).sees_gates (c.wind_safe w a)
  have k := (c.day w).valid_gates (c.wind_safe w a)
  rw [wind, warpIso, dif_pos h, Stage.Obj.Hom.rIso_apply]
  refine Stage.Obj.Hom.Stable.map_eq ?_ h.1
  refine (c.day w).map_film_le k ?_
  have sends := c.full.sends_base_unram k.rat d.arena.unram k.integral
  intro y hy
  rw [R, c.P.mem_shift, ← Tower.Hom.mul_apply,
    ← (c.P.hot_commute_power _ k.rat _).eq, Tower.Hom.mul_apply]
  exact sends hy

namespace Duo
variable {c} {w} {m : c.Duo} {t x : ℝ}

lemma Sampler.gap_le (h : m.Sampler w t x) :
    gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive_nn w t := by
  have bot : (c.L w).down c.dive ≤ c.R w x := by
    refine ((c.L w).down_anti ?_).trans (c.P.shift_hi _ x)
    exact (neg_le_neg ((actSlot _).lo_mono _ (neg_le_neg h.bound))).trans (le_max_right _ _)
  rw [← m.col_dest]
  exact Chi.leak_long h.weighted (m.shrink w) bot _ (B := m.B w t)
    (c.P.paid_pair ((m.destination w).compl t) (m.calA w t) (m.calB w t) _ h.nonneg)

lemma Sampler.miss (h : m.Sampler w t x) {y}
    (k : m.Sampler w (t + 10/u.L) y) :
    (c.day w).trace (cut (m.fst w) (t + 10/u.L)) ⊓ c.cover w x = ⊥ := by
  suffices c.R w x ≤ (c.R w y).down u.P from k.weighted.shield u.P this
  have z : 8 * scale c.q * u.P ≤ x-y := by
    have e : 10/u.L * Chi.multV u c.q = 10 * scale c.q * u.P := by
      have := u.L_pos.ne'
      unfold Chi.multV; field_simp
    linarith only [h.lo,k.hi,e,show scale c.q ≤ 2 * scale c.q * u.P by (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2
                                                                        let q2 := scale c.q
                                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q4 : ℝ := Nat.cast (Param.r u.base)
                                                                        let q5 := Real.log q4
                                                                        have q6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ (HeckeWeil.Money.payLeaf 0 1000000 q5)
                                                                        let q7 := Real.log (ParamV.P u)
                                                                        let q8 := HeckeWeil.Money.scale 10000 q7
                                                                        let q9 : ℝ := Nat.cast u.base.t
                                                                        let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
                                                                        let q11 := q8 + (HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1000000 q10)
                                                                        let q12 := ParamV.P u * q2
                                                                        let q13 := HeckeWeil.Money.scale 10000 (Real.log q12)
                                                                        let q14 := Real.log q2
                                                                        let q15 := q13 + HeckeWeil.Money.scale 10000 q14
                                                                        let q16 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * q12)
                                                                        let q17 := HeckeWeil.Money.scale 10000 q16
                                                                        let q18 := HeckeWeil.Money.scale 1000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9))
                                                                        let q19 := HeckeWeil.Money.scale 10000 (Real.log (q4 ^ 100)) + q18
                                                                        let q20 := q15 + (q17 + q19)
                                                                        have q21 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q6)
                                                                        let q22 := HeckeWeil.Money.scale 0 q5
                                                                        let q23 := HeckeWeil.Money.scale 48045692 1 + q22
                                                                        let q24 := q23 + q11
                                                                        let q25 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 1000000 q5
                                                                        have q26 := HeckeWeil.Money.payScale 10000 100 (q24 + q20) (q25 + q11 + q20) q5 q21
                                                                        have q27 := HeckeWeil.Money.payRight _ _ _ q15 _ (@HeckeWeil.Money.payRight 10000 q19 _ q17 _ (@HeckeWeil.Money.payLeft 10000 _ _ q18 _
                                                                          (@HeckeWeil.Money.payLeaf 10000 10000 _)))
                                                                        have q28 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
                                                                        have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ q26 (HeckeWeil.Money.payRight _ _ _ q24 _ q27) q28
                                                                        let q30 := HeckeWeil.Money.scale 0 q10
                                                                        have q31 := HeckeWeil.Money.payRight 1000000 q30 (HeckeWeil.Money.scale 1000000 q10) (HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q10
                                                                          (HeckeWeil.Money.payLeaf 0 1000000 q10)
                                                                        have q32 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q31)
                                                                        let q33 := HeckeWeil.Money.scale 20000 (Real.log (q4 ^ 100))
                                                                        let q34 := q33 + q18
                                                                        have q35 := HeckeWeil.Money.payLeft _ _ _ (q15 + (q17 + q34)) _ q32
                                                                        have q36 := HeckeWeil.Money.payRight _ _ _ q15 _ (@HeckeWeil.Money.payRight 1000000 q34 _ q17 _ (@HeckeWeil.Money.payRight 1000000 q18 _ q33 _
                                                                          (@HeckeWeil.Money.payLeaf 1000000 1000000 _)))
                                                                        let q37 := HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q30
                                                                        let q38 := q8 + q37
                                                                        let q39 := q23 + q38
                                                                        have q40 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                        have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                        have q42 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41)
                                                                        have q43 := HeckeWeil.Money.payLe _ _ _ _ _ _ q35 (HeckeWeil.Money.payRight _ _ _ q39 _ q36) q42
                                                                        let q44 := q13 + HeckeWeil.Money.scale 0 q14
                                                                        let q45 := q33 + HeckeWeil.Money.scale 2000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9))
                                                                        let q46 := q17 + q45
                                                                        let q47 := q44 + q46
                                                                        have q48 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payRight 10000 _ q38 q23 q7 (@HeckeWeil.Money.payLeft 10000 _ q8 q37 q7
                                                                          (@HeckeWeil.Money.payLeaf 0 10000 q7)))
                                                                        have q49 := HeckeWeil.Money.payRight _ _ _ q13 _ (HeckeWeil.Money.payLeaf 0 10000 q14)
                                                                        have q50 := HeckeWeil.Money.payRight 10000 q47 (q15 + q46) q39 q14 (HeckeWeil.Money.payLeft _ _ _ q46 _ q49)
                                                                        have q51 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log q12)
                                                                        have q52 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q14) _ q51
                                                                        let q53 := HeckeWeil.Money.scale 0 q7
                                                                        let q54 := q53 + q37
                                                                        let q55 := q23 + q54
                                                                        have q56 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q52)
                                                                        have q57 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                        have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                          (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q9 q9 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q9)))
                                                                        have q59 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q58
                                                                        have q60 := HeckeWeil.Money.Translate.yes _ _ q59 (Param.r_eq u.base)
                                                                        have q61 := HeckeWeil.Money.stepTL _ _ _ q57 (HeckeWeil.Money.flipEq _ _ q60)
                                                                        have q62 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                                                          (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                          (@HeckeWeil.Money.NormLemma.rpnat q4 99))
                                                                        have q63 := HeckeWeil.Money.Translate.r_le _ _ _ _ q62 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                        have q64 := HeckeWeil.Money.Translate.yes _ _ q63 (@And.left _ _ (@ParamV.P_bounds u))
                                                                        have q65 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q61) q64
                                                                        have q66 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q65 (scale_pos c.q))
                                                                        have q67 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q48 q50) q56 (HeckeWeil.Money.flipEq _ _ q66)
                                                                        have q68 := HeckeWeil.Money.payLeaf 69310000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                        have q69 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q68)
                                                                        have q70 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q69)
                                                                        let q71 := q53 + (HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q30)
                                                                        let q72 := q23 + q71
                                                                        have q73 := HeckeWeil.Money.payRight _ _ _ q72 _ (@HeckeWeil.Money.payRight 10000 q46 _ q44 q16 (@HeckeWeil.Money.payLeft 10000 q17 _ q45 q16
                                                                          (@HeckeWeil.Money.payLeaf 10000 10000 q16)))
                                                                        have q74 := HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q12 _ (@HeckeWeil.Money.DB.scaleSame 1 0 q12) (HeckeWeil.Money.DB.mulPP _ _ q65
                                                                          (scale_pos c.q)))
                                                                        have q75 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q70 q56) q73 (HeckeWeil.Money.flipEq _ _ q74)
                                                                        let q76 := HeckeWeil.Money.scale 20000 q16
                                                                        let q77 := q44 + (q76 + q45)
                                                                        have q78 := HeckeWeil.Money.payLeft _ _ _ q77 _ (@HeckeWeil.Money.payLeft 48045692 _ q23 q71 _ (@HeckeWeil.Money.payLeft 48045692 _ _ q22 _
                                                                          (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                        let q79 := HeckeWeil.Money.scale 0 1 + q22
                                                                        let q80 := q79 + q71 + q77
                                                                        have q81 := HeckeWeil.Money.payScale 6932 6931 q80 (q72 + q77) 1 q78
                                                                        have q82 := HeckeWeil.Money.payLeaf 69310000 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                        have q83 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q82)
                                                                        have q84 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q79 _ q83)
                                                                        let q85 := q79 + (q53 + (HeckeWeil.Money.scale 138630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q30)) + q77
                                                                        have q86 := HeckeWeil.Money.payScale 6932 10000 q80 q85 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q84
                                                                        have q87 := HeckeWeil.Money.payLt _ _ _ _ _ _ q81 q86 HeckeWeil.Money.LogConst.lower
                                                                        have q88 := HeckeWeil.Money.stepLT _ _ _ q67 (HeckeWeil.Money.stepLT _ _ _ q75 q87)
                                                                        have q89 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q29 q43) q88
                                                                        have q90 := HeckeWeil.Money.payLeaf 69320000 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                        have q91 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q90)
                                                                        have q92 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q79 _ q91)
                                                                        let q93 := q79 + q54 + q77
                                                                        have q94 := HeckeWeil.Money.payScale 6931 10000 q93 q85 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q92
                                                                        have q95 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payLeaf 0 48045692 1)
                                                                        have q96 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q95)
                                                                        have q97 := HeckeWeil.Money.payScale 6931 6932 q93 (q55 + q77) 1 q96
                                                                        have q98 := HeckeWeil.Money.payLt _ _ _ _ _ _ q94 q97 HeckeWeil.Money.LogConst.upper
                                                                        have q99 := HeckeWeil.Money.payRight _ _ _ q44 _ (@HeckeWeil.Money.payRight 1000000 q34 q45 q76 _ (@HeckeWeil.Money.payRight 1000000 q18 _ q33 _
                                                                          (@HeckeWeil.Money.payLeaf 1000000 1000000 _)))
                                                                        have q100 := HeckeWeil.Money.DB.logPosLe _ _ q57 (HeckeWeil.Money.flipEq _ _ q60)
                                                                        have q101 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q55 _ q99) (@HeckeWeil.Money.payLeft 1000000 q55 _ _ q5
                                                                          (@HeckeWeil.Money.payLeft 1000000 q23 q25 q54 q5 q6)) q100
                                                                        have q102 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payLeft 10000 _ q33 q18 _ (@HeckeWeil.Money.payLeaf 10000 10000 _))
                                                                        have q103 := HeckeWeil.Money.payRight _ _ _ (q25 + q54) _ (HeckeWeil.Money.payRight _ _ _ q44 _ q102)
                                                                        have q104 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeaf 0 10000 q7)
                                                                        have q105 := HeckeWeil.Money.payLeft _ _ _ (q44 + (q76 + q19)) _ (HeckeWeil.Money.payRight _ _ _ q25 _ q104)
                                                                        have q106 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q61) q64
                                                                        let q107 := q25 + q38
                                                                        have q108 := HeckeWeil.Money.payRight _ _ _ q107 _ (@HeckeWeil.Money.payRight 10000 _ _ q44 q16 (@HeckeWeil.Money.payLeft 10000 q17 q76 q19 q16
                                                                          (@HeckeWeil.Money.payLeaf 10000 10000 q16)))
                                                                        have q109 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q2)
                                                                        have q110 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q109 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                        have q111 := HeckeWeil.Money.NormLemma.tr _ _ _ q110 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q2 _)
                                                                          (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q12 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q2 _)))
                                                                        have q112 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q111
                                                                        have q124 := fun (q116 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q117 : HeckeWeil.Money.scale 10000
                                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q119 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                          (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1)))
                                                                          (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q116 :);
                                                                          have q120 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                          (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                          (HeckeWeil.Money.payLeaf 0 48045692 1))) q117 :); have q123 := (fun (q118 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                          have q121 := (HeckeWeil.Money.stepTL _ _ _ q120 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                          (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q118) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q119 q121) :) :);
                                                                          (HeckeWeil.Money.refuteLe _ _ q123 :)
                                                                        have q125 := HeckeWeil.Money.protectCut _ q124 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                        have q126 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                        have q127 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                          (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                        have q128 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q127
                                                                        have q129 := HeckeWeil.Money.NormLemma.tr _ _ _ q128 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                        have q130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q129
                                                                        have q131 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q130) (HeckeWeil.Money.NormLemma.rr q9)
                                                                        have q132 := HeckeWeil.Money.Translate.yes _ _ q131 (Param.t_big u.base)
                                                                        have q133 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q132
                                                                        have q134 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1000000 _) (@HeckeWeil.Money.payLeft 1000000 q107 _ q20 q10
                                                                          (@HeckeWeil.Money.payRight 1000000 q38 q11 q25 q10 (HeckeWeil.Money.payRight _ _ _ q8 _ q31))) (HeckeWeil.Money.DB.mulPP _ _ q125 q133)
                                                                        have q138 := fun (q1 : ¬q2 ≤ 2 * q2 * ParamV.P u) => have q113 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q112 q1) :);
                                                                          have q114 := (HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.Same.pos q12 _ (@HeckeWeil.Money.DB.scaleSame 1 0 q12) (HeckeWeil.Money.DB.mulPP _ _ q65
                                                                          (scale_pos c.q))) q113 :); have q115 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q108 (@HeckeWeil.Money.payRight 10000 _ q20 q107 q14
                                                                          (@HeckeWeil.Money.payLeft 10000 q44 q15 _ q14 q49)) q114 :); have q135 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q103 q105 q106)
                                                                          (HeckeWeil.Money.stepTT _ _ _ q115 q134) :); have q136 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q98 q101) q135 :);
                                                                          (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q89 q136) :)
                                                                        exact Classical.byContradiction q138)]
  unfold R
  rw [← c.P.shift_down, show x = y+(x-y) by ring, c.P.shift_add]
  exact c.P.shift_mono _ _ ((c.P.shift_lo ..).trans ((c.L w).down_anti (lo_large c.q z)))

end Duo

lemma rate_flag : rate c.Flag = scale c.q * 0.1 := by
  rw [c.embed.toGrade.rate_eq (X := c.S.State) (Y := c.Flag), c.S.rate_state, mul_one,
    actSlot_width]

lemma bar_rate_le : rate (F (c.day w).bar.Cut) ≤ scale c.q * u.P := by
  rw [(c.day w).grade.rate_eq (X := c.Flag), c.rate_flag,
    show (c.day w).depth = u.P from rfl]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := scale c.q
   let q3 := q2 * ParamV.P u
   let q4 := HeckeWeil.Money.scale 10 q3
   let q5 := HeckeWeil.Money.NormLemma.qp 0 9 * q3
   let q6 := HeckeWeil.Money.scale 0 q5
   let q7 := q4 + q6
   let q8 := HeckeWeil.Money.scale 10 q5
   have q9 := HeckeWeil.Money.payScale 1 10 q7 (q4 + q8) q5 (@HeckeWeil.Money.payRight 10 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10 _))
   have q10 := HeckeWeil.Money.payScale 1 1 q7 (HeckeWeil.Money.scale 11 q3 + q6) q3 (@HeckeWeil.Money.payLeft 1 q4 _ q6 q3 (@HeckeWeil.Money.payLeaf 10 1 q3))
   have q11 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulScale 0 9 q3)
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q13 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
   have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q15 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q16 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q17 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q15 q16
   have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q14 q17)
   have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q18) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q19
   have q21 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q13 (HeckeWeil.Money.NormLemma.tr _ _ _ q20 q21)
   have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q22
   have q24 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q23
   have q25 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
   have q26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.tr _ _ _ q24 q25)
   have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ q2 _))
   have q28 := HeckeWeil.Money.Translate.r_le _ _ _ _ q27 (HeckeWeil.Money.NormLemma.rr q3)
   have q31 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
   have q32 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
   have q33 := HeckeWeil.Money.Translate.r_le _ _ _ _ q32 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q34 := HeckeWeil.Money.Translate.yes _ _ q33 (@And.left _ _ (@ParamV.P_bounds u))
   have q35 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos c.q)) (HeckeWeil.Money.stepLL _ _ _ q31 q34)
   have q36 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 1 q3 + q8)
   have q37 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payLeaf 1 9 q3)
   have q40 := fun (q1 : ¬ParamV.P u * (q2 * 0.1) ≤ q3) => have q29 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q28 q1) :); have q30 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10 _ _ q6 q3
     (@HeckeWeil.Money.payLeaf 1 10 q3)) (@HeckeWeil.Money.payRight 10 q6 q8 _ q5 (@HeckeWeil.Money.payLeaf 0 10 q5)) q29 :); have q38 := (HeckeWeil.Money.stepTL _ _ _ q30 (HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q37 q35) :);
     have q39 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q10 q11) q38 :); (HeckeWeil.Money.crash _ q39 :)
   exact Classical.byContradiction q40)

namespace Duo
variable {c} (m : c.Duo)

set_option maxHeartbeats 4000000 in
lemma shield (t : ℝ) (ht : t ∈ band u.base) :
    ∃ x, gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive_nn w t ∧
      len ((c.day w).trace (cut (m.fst w) t) ⊓ c.cover w x)
        ≤ scale c.q * u.P / u.L ^ (0.9:ℝ) := by
  obtain ⟨x,h⟩ := m.sample w (t := t) ⟨by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := -ParamV.P u
                                           let q3 : ℝ := Nat.cast (Param.r u.base)
                                           let q4 := Real.log q3
                                           have q5 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                           have q15 := fun (q6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q7 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q6 :); have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q7 :);
                                             have q14 := (fun (q8 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                             (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q11 q8 :); have q13 := (HeckeWeil.Money.stepTT _ _ _ q9 (HeckeWeil.Money.stepTT _ _ _ q10 q12) :);
                                             (HeckeWeil.Money.crash _ q13 :) :); (HeckeWeil.Money.refuteLt _ _ q14 :)
                                           have q16 := HeckeWeil.Money.protectCut _ q15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q17 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                             (HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2) HeckeWeil.Money.DB.onePos q16
                                           have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                           have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q19
                                           have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@HeckeWeil.Money.NormLemma.ti1' _)
                                           have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q21
                                           let q23 : ℝ := Nat.cast u.base.t
                                           have q24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q22) (HeckeWeil.Money.NormLemma.rr q23)
                                           have q25 := HeckeWeil.Money.Translate.yes _ _ q24 (Param.t_big u.base)
                                           have q26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q25
                                           let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q23)
                                           let q29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q23
                                           have q32 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q28) _ (HeckeWeil.Money.payLeaf 0 1 q29)
                                           have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q32
                                           have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 1 1 q28)
                                           have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q34
                                           have q40 := fun (q27 : q28 = q29) (q30 : q28 ≤ q4) => have q36 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q35 (HeckeWeil.Money.flipEq _ _ q27) :); have q39 := (fun (q31 : q4 < q29) =>
                                             have q37 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q28 q4 q35 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q30)
                                             (@HeckeWeil.Money.payLt 0 _ _ _ q4 q29 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q33 q31) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q36 q37) :) :);
                                             (HeckeWeil.Money.refuteLt _ _ q39 :)
                                           have q41 := HeckeWeil.Money.NormLemma.ticomm q23 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q42 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q43 := HeckeWeil.Money.DB.rpPos _ q23 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                             (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q23 q23 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q23)))
                                           have q45 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q44
                                           have q46 := HeckeWeil.Money.Translate.yes _ _ q45 (Param.r_eq u.base)
                                           have q47 := HeckeWeil.Money.DB.logPosLe _ _ q43 (HeckeWeil.Money.flipEq _ _ q46)
                                           have q48 := HeckeWeil.Money.protectCut _ q40 (HeckeWeil.Money.DB.rpLog _ _ _ q41 q42) q47
                                           have q49 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q17 q26) q48
                                           let q51 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                           have q55 := fun (q50 : q51 ≤ 0) => have q54 := (fun (q52 : 0 < q4) => have q53 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q4) q52 :);
                                             (HeckeWeil.Money.absurdLt _ _ q53 q50 :) :); (HeckeWeil.Money.refuteLt _ _ q54 :)
                                           let q57 := HeckeWeil.Money.scale 1 q51
                                           let q58 := HeckeWeil.Money.scale 100 q4
                                           let q60 := Real.log (ParamV.P u)
                                           let q61 := q51 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                           let q62 := Real.log q61
                                           let q68 := q3 ^ 100
                                           let q69 := Real.log q68
                                           let q73 := Real.log q23
                                           have q86 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1) _
                                             (HeckeWeil.Money.payLeaf 0 7098368000 q4)
                                           let q87 := HeckeWeil.Money.scale 70983680 q60 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                           let q88 := Real.log q4
                                           let q89 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q88
                                           let q90 := Real.log q51
                                           let q91 := HeckeWeil.Money.scale 7098368 q90
                                           let q92 := q89 + q91
                                           let q93 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log 1) + q92
                                           have q94 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q86)
                                           let q95 := HeckeWeil.Money.scale 70983680 q62
                                           let q96 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q95
                                           let q97 := HeckeWeil.Money.scale 70983680 q69
                                           let q98 := q97 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q99 := q96 + q98
                                           let q100 := Real.log q29
                                           let q101 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q100
                                           let q102 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q73
                                           let q103 := q101 + q102
                                           let q104 := q103 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           let q105 := q99 + q104
                                           let q106 := HeckeWeil.Money.scale 0 q4
                                           let q107 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q106
                                           let q108 := q107 + q87 + q93
                                           let q109 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + HeckeWeil.Money.scale 7098368000 q4
                                           let q110 := q109 + q87
                                           let q111 := q110 + q93 + q105
                                           have q112 := HeckeWeil.Money.payScale 70983680 100 (q108 + q105) q111 q4 (HeckeWeil.Money.payLeft _ _ _ q105 _ q94)
                                           have q113 := HeckeWeil.Money.payLeft _ _ _ q104 _ (@HeckeWeil.Money.payRight 70983680 q98 _ q96 q69 (@HeckeWeil.Money.payLeft 70983680 q97 _ _ q69 (@HeckeWeil.Money.payLeaf 70983680 70983680 q69)))
                                           have q115 := HeckeWeil.Money.payLeft _ _ _ q93 _
                                             (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q107 q87 _
                                             (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q106 _
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                           let q116 := HeckeWeil.Money.scale 141967360 q69
                                           let q117 := q116 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q118 := q96 + q117
                                           let q119 := q118 + q104
                                           let q120 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 1 + q106
                                           let q121 := q120 + q87
                                           let q122 := q121 + q93
                                           let q123 := q122 + q119
                                           have q124 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q123
                                             (q108 + q119) 1 (HeckeWeil.Money.payLeft _ _ _ q119 _ q115)
                                           have q125 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q87 _ q120 _
                                             (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 _)))
                                           have q126 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 1 q123
                                             (q120 + (HeckeWeil.Money.scale 70983680 q60 + HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q93 + q119)
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q119 _ q125)
                                           have q128 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                           have q129 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q128
                                           have q130 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q129)
                                           have q132 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 2415449464315848119017587485406225655616489611264
                                             (Real.log 1)
                                           have q133 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q132
                                           have q134 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q133)
                                           let q135 := q103 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           have q136 := HeckeWeil.Money.payLeft _ _ _ (q118 + q135) _ q134
                                           have q139 := HeckeWeil.Money.payLeft _ _ _ q135 _ (@HeckeWeil.Money.payLeft 7098368 _ q96 q117 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q95 _ (@HeckeWeil.Money.payLeaf 0 7098368 _)))
                                           let q140 := q121 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402
                                             (Real.log 1) + q92)
                                           have q141 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                           have q142 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q141
                                           have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q142
                                           let q144 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q95 + q117
                                           have q145 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q143)
                                           let q146 := q103 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           let q147 := q144 + q146
                                           let q148 := q140 + q147
                                           have q149 := HeckeWeil.Money.payScale 7098368 1 (q140 + (q144 + q135)) q148 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q140 _ q145)
                                           have q150 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                           have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q150
                                           have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q151
                                           have q153 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q152)
                                           have q154 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q149 (HeckeWeil.Money.payRight _ _ _ q140 _ q153)
                                           have q156 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 14196736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q157 := HeckeWeil.Money.payLeft _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402 (Real.log 1)) _ q156
                                           have q158 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q157)
                                           have q159 := HeckeWeil.Money.payScale 7098368 2 q148
                                             (q121 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402
                                             (Real.log 1) + q92) + q147) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q147 _ q158)
                                           have q160 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402 7098368
                                             (Real.log 1)
                                           have q161 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q160
                                           have q162 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q161)
                                           have q163 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 (HeckeWeil.Money.payLeft _ _ _ q147 _ q162)
                                           have q165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 70983680 q62)
                                           have q166 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q165)
                                           let q167 := q121 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                             (Real.log 1) + q92)
                                           let q168 := HeckeWeil.Money.scale 0 q62
                                           let q169 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q168 + q117 + q146
                                           let q170 := q167 + q169
                                           have q171 := HeckeWeil.Money.payScale 7098368 10 q170 (q167 + q147) q62 (HeckeWeil.Money.payRight _ _ _ q167 _ q166)
                                           have q172 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                             (Real.log 1)) _ (@HeckeWeil.Money.payRight 7098368 q91 _ q89 q90 (@HeckeWeil.Money.payLeaf 7098368 7098368 q90))
                                           have q173 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q172)
                                           have q174 := HeckeWeil.Money.payScale 7098368 1 q170
                                             (q121 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                             (Real.log 1) + (q89 + HeckeWeil.Money.scale 14196736 q90)) + q169) q90 q173
                                           have q176 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                           have q177 := HeckeWeil.Money.payLeft _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q168 _ q176)
                                           have q178 := HeckeWeil.Money.payRight _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q177)
                                           have q179 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                             (Real.log 1)) _ (@HeckeWeil.Money.payLeft 7098368 q89 _ q91 q88 (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 7098368 q88))
                                           let q180 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q168
                                           let q181 := q180 + q117
                                           have q182 := HeckeWeil.Money.payLeft _ _ _ (q181 + q146) _ (HeckeWeil.Money.payRight _ _ _ q121 _ q179)
                                           have q189 := fun (q183 : 0 < q61) (q184 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q185 : 0 ≤ q51) => have q188 := (fun (q186 : q51 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                             (HeckeWeil.Money.DB.rpZeroPos _ _ q184 q185 q186) q183 :); (HeckeWeil.Money.refuteLe _ _ q188 :)
                                           let q192 := HeckeWeil.Money.scale 0 q73
                                           have q193 := HeckeWeil.Money.payLeft _ _ _ (q101 + q192 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                             (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q117 q180 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ _ q116 _
                                             (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 2415449464315848119017587485406225655616496709632 _)))
                                           let q194 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616510906368 q88 + q91
                                           let q195 := q121 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                             (Real.log 1) + q194)
                                           have q196 := HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616496709632 q73
                                           have q197 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q101 _ q196)
                                           have q198 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q181 _ q197)
                                           have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q195 _ q193) q198
                                           have q200 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 q100
                                           have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q200)
                                           let q202 := q180 + (q116 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                           have q203 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q202 _ q201)
                                           have q208 := HeckeWeil.Money.payLeaf 14196736 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q209 := HeckeWeil.Money.payLeft _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770 (Real.log 1)) _ q208
                                           have q210 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q194 _ q209)
                                           let q211 := HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 q100
                                           let q212 := q211 + q192
                                           let q213 := q202 + (q212 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                           let q214 := HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                             (Real.log 1) + q194
                                           let q215 := q121 + q214 + q213
                                           have q216 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 10000 q215
                                             (q195 + q213) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q213 _ q210)
                                           have q217 := HeckeWeil.Money.payLeft _ _ _ q214 _
                                             (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 q120 _ q87 _
                                             (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 _ _ q106 _
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 _)))
                                           let q218 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000004830898928631696238035174970812451311233007616000 1 + q106
                                           let q219 := q218 + q87 + q214
                                           have q220 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 6932 q215
                                             (q219 + q213) 1 (HeckeWeil.Money.payLeft _ _ _ q213 _ q217)
                                           have q221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q128
                                           have q222 := HeckeWeil.Money.payRight _ _ _ q202 _ (HeckeWeil.Money.payRight _ _ _ q212 _ q221)
                                           have q223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q211 _ q196)
                                           have q224 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payRight _ _ _ q202 _ q223)
                                           have q227 := HeckeWeil.Money.payLeft _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 (Real.log (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 70983680 70983680 q69)
                                           let q228 := q211 + q102 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           have q229 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q227)
                                           have q230 := HeckeWeil.Money.payLeft _ _ _ q214 _ (@HeckeWeil.Money.payRight 70983680 q87 _ q218 q60 (@HeckeWeil.Money.payLeft 70983680 _ _ _ q60 (@HeckeWeil.Money.payLeaf 70983680 70983680 q60)))
                                           have q231 := HeckeWeil.Money.payLeft _ _ _
                                             (q180 + (q97 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q228) _ q230
                                           have q233 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           have q234 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q233)
                                           let q235 := HeckeWeil.Money.scale 141967360 q60 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                           let q236 := q218 + q235
                                           have q237 := HeckeWeil.Money.payRight _ _ _ (q236 + q214) _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q234)
                                           have q238 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                             (Real.log 1)
                                           have q239 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q238
                                           have q240 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payLeft _ _ _ q194 _ q239)
                                           let q241 := q180 + (q97 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                           have q242 := HeckeWeil.Money.payLeft _ _ _ (q241 + q228) _ q240
                                           have q248 := fun (q243 : 0 < q29) (q244 : 0 ≤ q23) => have q247 := (fun (q245 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                             (HeckeWeil.Money.DB.mulBN _ _ q245 q244) q243 :); (HeckeWeil.Money.refuteLe _ _ q247 :)
                                           have q251 := HeckeWeil.Money.payRight _ _ _ (q236 + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                             (Real.log 1) + q194)) _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q228 q241 q100
                                             (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 q103 _ _ q100 (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 q101 q211 q102 q100 q200)))
                                           have q252 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                             (Real.log 1)) _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ q91 q88
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616510906368 2415449464315848119017587485406225655616496709632 q88))
                                           let q253 := q103 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           let q254 := q241 + q253
                                           have q255 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q236 _ q252)
                                           have q257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                             (Real.log 1)) _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808000 q89 _ q91 q88
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 q88))
                                           let q258 := q107 + q235
                                           have q259 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q257)
                                           have q260 := HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 1
                                           have q261 := HeckeWeil.Money.payLeft _ _ _ q235 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q260)
                                           let q262 := HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616000 q88 + q91
                                           let q263 := HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                             (Real.log 1) + q262
                                           have q264 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q261)
                                           have q265 := HeckeWeil.Money.payLeaf 14196736 309177531432428559234251198131996883918912487424000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q266 := HeckeWeil.Money.payLeft _ _ _
                                             (HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276 (Real.log 1)) _ q265
                                           have q267 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payLeft _ _ _ q262 _ q266)
                                           let q268 := q236 + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                             (Real.log 1) + q262) + q254
                                           have q269 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808000 128 q268 (q236 + q263 + q254) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             (HeckeWeil.Money.payLeft _ _ _ q254 _ q267)
                                           have q270 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q259 q264) (HeckeWeil.Money.payNeg _ _ _ _ q269)
                                           let q271 := HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                             (Real.log 1) + q92
                                           have q272 := HeckeWeil.Money.payScale 7098368000 340282366920938463463374607431768211456 (q258 + q271 + q254) q268 (q88 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) q270
                                           have q277 := fun (q273 : 0 < q51) => have q276 := (fun (q274 : q4 ≤ 0) => have q275 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q4) q274 :);
                                             (HeckeWeil.Money.absurdLe _ _ q275 q273 :) :); (HeckeWeil.Money.refuteLe _ _ q276 :)
                                           have q281 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log 1)
                                           have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q281
                                           let q283 := q109 + q235
                                           have q284 := HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q282)
                                           have q285 := HeckeWeil.Money.payLeaf 309177531432428559234251198131996883918912501620736 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q286 := HeckeWeil.Money.payLeft _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 (Real.log 1)) _ q285
                                           have q287 := HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q286)
                                           let q288 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log 1) + q92
                                           let q289 := q283 + q288
                                           have q290 := HeckeWeil.Money.payScale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 1
                                             (q283 + (HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log 1) + q92) + q254) (q289 + q254) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q254 _ q287)
                                           have q291 := HeckeWeil.Money.payLeft _ _ _ q253 _
                                             (@HeckeWeil.Money.payRight 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ q98 q180 _
                                             (@HeckeWeil.Money.payRight 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ _ q97 _
                                             (@HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _)))
                                           have q292 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q290 (HeckeWeil.Money.payRight _ _ _ q289 _ q291)
                                           have q294 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 70983680 70983680 q60)
                                           have q295 := HeckeWeil.Money.payLeft _ _ _ q288 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q294)
                                           have q296 := HeckeWeil.Money.payLeft _ _ _ (q180 + q98 + q253) _ q295
                                           let q297 := q110 + q288
                                           have q298 := HeckeWeil.Money.payRight _ _ _ q297 _ (@HeckeWeil.Money.payLeft 70983680 _ q99 q253 q62 (@HeckeWeil.Money.payLeft 70983680 q180 q96 q98 q62
                                             (@HeckeWeil.Money.payRight 70983680 q168 q95 _ q62 (HeckeWeil.Money.payLeaf 0 70983680 q62))))
                                           have q299 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q142
                                           have q300 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q299)
                                           let q301 := q297 + q105
                                           have q302 := HeckeWeil.Money.payScale 1733 4096 q301 (q297 + (q99 + q253)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q297 _ q300)
                                           have q303 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874 32965126
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q304 := HeckeWeil.Money.payLeft _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 (Real.log 1)) _ q303
                                           have q305 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q304)
                                           have q306 := HeckeWeil.Money.payScale 1733 19022 q301 q111 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q105 _ q305)
                                           have q312 := fun (q56 : q57 = q58 → q28 = q29 → 0 < q51 → q4 ≤ q28 → 0 < q29) (q59 : q60 ≤ q62) (q63 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q64 : q29 ≤ q4) (q65 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q66 : 0 < q61) (q67 : q69 ≤ q60) (q70 : q4 ≤ q28) (q71 : q28 = q29)
                                             (q72 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q73)
                                             (q74 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q75 : Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q76 : Real.log
                                             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q77 : HeckeWeil.Money.scale 10000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q78 : Real.log 1 = 0) (q79 : 0 ≤ q23) (q80 : Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                             (q81 : HeckeWeil.Money.scale 1
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                             (q82 : q69 = q58) (q83 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q84 : q57 = q58) => have q114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q112 (HeckeWeil.Money.payRight _ _ _ q108 _ q113)
                                             (HeckeWeil.Money.flipEq _ _ q82) :); have q127 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q124 q126 (@HeckeWeil.Money.flipEq _ _ q81) :); have q131 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (HeckeWeil.Money.payLeft _ _ _ q119 _ q125) (HeckeWeil.Money.payRight _ _ _ q122 _ q130) (@HeckeWeil.Money.flipEq _ _ q80) :); have q137 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (@HeckeWeil.Money.payZero 2415449464315848119017587485406225655616489611264 _) q136 (HeckeWeil.Money.flipEq _ _ q78) :); have q138 := (HeckeWeil.Money.stepLL _ _ _
                                             (HeckeWeil.Money.stepLL _ _ _ q114 q127) (HeckeWeil.Money.stepLL _ _ _ q131 q137) :); have q155 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q140 _ q139) q154
                                             (@HeckeWeil.Money.weakenEq _ _ q76) :); have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q140 _ q153) q163 (@HeckeWeil.Money.weakenEq _ _ q75) :);
                                             have q225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q219 _ q222) q224 q72 :); have q226 := (HeckeWeil.Money.stepTL _ _ _
                                             (HeckeWeil.Money.payLt _ _ _ _ _ _ q216 q220 q77) q225 :); have q232 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q219 _ q229) q231 q67 :);
                                             have q293 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q284) q292 q63 :); have q307 := (HeckeWeil.Money.stepLL _ _ _
                                             (HeckeWeil.Money.payLe _ _ _ _ _ _ q296 q298 q59) (HeckeWeil.Money.payLe _ _ _ _ _ _ q302 q306 q74) :); have q311 := (fun (q85 : 0 ≤ q51) =>
                                             have q175 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q171 q174 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q51 0 9 q85)) :); have q190 := (HeckeWeil.Money.DB.mulLogP _ _
                                             (HeckeWeil.Money.protectCut _ q189 q66 q83 q85) :); have q191 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q173 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q178 q182) (HeckeWeil.Money.weakenEq _ _ q190) :);
                                             have q204 := (q56 q84 q71 (HeckeWeil.Money.protectCut _ q189 q66 q83 q85) q70 :); have q205 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q204) :);
                                             have q206 := (HeckeWeil.Money.stepLL _ _ _ q191 (HeckeWeil.Money.payLe _ _ _ _ _ _ q199 q203 q205) :); have q207 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q155 q164)
                                             (HeckeWeil.Money.stepLL _ _ _ q175 q206) :); have q249 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q5 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q248 q204 q79) q65 :);
                                             have q250 := (HeckeWeil.Money.stepLT _ _ _ q232 (HeckeWeil.Money.payLt _ _ _ _ _ _ q237 q242 q249) :); have q256 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q251 q255
                                             (@HeckeWeil.Money.Bridge.cmpLe _ q29 q100 (@HeckeWeil.Money.Bridge.right q29) _ q4 q88 (HeckeWeil.Money.Bridge.right q4) q204 q64) :); have q278 := (HeckeWeil.Money.protectCut _ q277
                                             (HeckeWeil.Money.protectCut _ q189 q66 q83 q85) :); have q279 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q4) 128 q278 :);
                                             have q280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q272 (@HeckeWeil.Money.payLeft 7098368000 _ _ q254 q4 (@HeckeWeil.Money.payLeft 7098368000 q258 _ q271 q4
                                             (@HeckeWeil.Money.payLeft 7098368000 q107 q109 q235 q4 q86))) q279 :); have q308 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q256 q280)
                                             (HeckeWeil.Money.stepTL _ _ _ q293 q307) :); have q309 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q226 q250) q308 :); have q310 := (HeckeWeil.Money.stepLT _ _ _
                                             (HeckeWeil.Money.stepLL _ _ _ q138 q207) q309 :); (HeckeWeil.Money.crash _ q310 :) :); (HeckeWeil.Money.refuteLe _ _ q311 :)
                                           let q318 := HeckeWeil.Money.scale 0 q51
                                           let q319 := HeckeWeil.Money.scale 100 q29
                                           let q320 := q319 + HeckeWeil.Money.scale 100 q28
                                           let q321 := q58 + q318 + q320
                                           have q322 := HeckeWeil.Money.payScale 1 1 q321 (q58 + q57 + q320) q51 (@HeckeWeil.Money.payLeft 1 _ _ _ q51 (@HeckeWeil.Money.payRight 1 _ q57 q58 q51 (@HeckeWeil.Money.payLeaf 0 1 q51)))
                                           let q323 := HeckeWeil.Money.scale 200 q4 + q318
                                           have q324 := HeckeWeil.Money.payScale 1 100 q321 (q323 + q320) q4 (@HeckeWeil.Money.payLeft 100 _ _ q320 q4 (@HeckeWeil.Money.payLeft 100 q58 _ q318 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
                                           have q326 := HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payLeaf 0 100 q28)
                                           let q327 := HeckeWeil.Money.scale 0 q28
                                           have q328 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeaf 100 100 q29)
                                           let q330 := HeckeWeil.Money.scale 200 q29 + q327
                                           have q331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4) _ (HeckeWeil.Money.payLeaf 0 1 q51)
                                           have q337 := fun (q313 : q57 = q58) (q314 : q28 = q29) (q315 : 0 < q51) (q316 : q4 ≤ q28) => have q325 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q324 (HeckeWeil.Money.weakenEq _ _ q313) :);
                                             have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q323 _ q326) (HeckeWeil.Money.payRight _ _ _ q323 _ q328) (HeckeWeil.Money.weakenEq _ _ q314) :);
                                             have q332 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q323 + q330)) (HeckeWeil.Money.payLeft _ _ _ q330 _ q331) q315 :); have q333 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 q58 _ q57 q4 (@HeckeWeil.Money.payLeaf 100 100 q4))) (@HeckeWeil.Money.payRight 100 _ q320 _ q28 q326) q316 :);
                                             have q336 := (fun (q317 : q29 ≤ 0) => have q334 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q29 _ (@HeckeWeil.Money.payRight 100 _ q330 _ q29 q328)
                                             (@HeckeWeil.Money.payZero 100 _) q317) q333 :); have q335 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q325 q329) (HeckeWeil.Money.stepTL _ _ _ q332 q334) :);
                                             (HeckeWeil.Money.crash _ q335 :) :); (HeckeWeil.Money.refuteLe _ _ q336 :)
                                           have q338 := HeckeWeil.Money.stepTL _ _ _ q43 (HeckeWeil.Money.flipEq _ _ q46)
                                           have q339 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                             (@HeckeWeil.Money.NormLemma.tr _ _ q68 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                             (@HeckeWeil.Money.NormLemma.rpnat q3 99))
                                           have q340 := HeckeWeil.Money.Translate.r_le _ _ _ _ q339 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                           have q341 := HeckeWeil.Money.Translate.yes _ _ q340 (@And.left _ _ (@ParamV.P_bounds u))
                                           have q342 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q338) q341
                                           let q345 := -q61
                                           let q349 := HeckeWeil.Money.scale 0 q2
                                           have q350 := HeckeWeil.Money.payLeft _ _ _ q349 _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u))
                                           let q351 := HeckeWeil.Money.scale 1 t
                                           let q352 := HeckeWeil.Money.scale 1 q61
                                           let q353 := HeckeWeil.Money.scale 1 q345
                                           have q354 := HeckeWeil.Money.payLeft _ _ _ (q351 + (q352 + q353)) _ q350
                                           have q356 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payLeaf 1 1 q61)
                                           let q357 := HeckeWeil.Money.scale 0 (ParamV.P u)
                                           let q358 := q357 + q349
                                           have q359 := HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payRight _ _ _ q351 _ q356)
                                           let q360 := HeckeWeil.Money.scale 2 q61
                                           have q361 := HeckeWeil.Money.payRight _ _ _ q360 _ (HeckeWeil.Money.payLeaf 1 1 q345)
                                           have q362 := HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payRight _ _ _ q351 _ q361)
                                           let q364 := HeckeWeil.Money.scale 2 q345
                                           let q365 := q360 + q364
                                           have q366 := HeckeWeil.Money.payLeft _ _ _ q365 _ (HeckeWeil.Money.payLeaf 0 1 t)
                                           have q367 := HeckeWeil.Money.payRight _ _ _ q357 _ (HeckeWeil.Money.payLeaf 0 1 q2)
                                           have q368 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 t + q365) _ q367
                                           have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 t) _ q361
                                           let q371 := HeckeWeil.Money.scale 1 q2
                                           let q372 := q357 + q371
                                           have q373 := HeckeWeil.Money.payLeft _ _ _ (q360 + q353) _ (HeckeWeil.Money.payLeaf 0 1 t)
                                           have q379 := fun (q343 : q2 = q2) (q344 : q345 = q345) (q346 : t < q2) (q347 : q345 ≤ t) => have q355 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q2
                                             (@HeckeWeil.Money.payRight 1 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 1 q2))) (HeckeWeil.Money.payNeg _ _ _ _ q354) (HeckeWeil.Money.weakenEq _ _ q343) :);
                                             have q363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q359) q362 (HeckeWeil.Money.flipEq _ _ q344) :); have q369 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                             (HeckeWeil.Money.payRight _ _ _ q358 _ q366) q368 q346 :); have q374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q372 _ q370)
                                             (HeckeWeil.Money.payRight _ _ _ q372 _ q373) q347 :); have q378 := (fun (q348 : q61 < ParamV.P u) => have q375 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q372 q61
                                             (HeckeWeil.Money.payRight _ _ _ q351 _ q356)) (@HeckeWeil.Money.payLeft 1 q372 _ _ _ (@HeckeWeil.Money.payLeft 1 q357 _ q371 _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u)))) q348 :);
                                             have q376 := (HeckeWeil.Money.stepTT _ _ _ q369 (HeckeWeil.Money.stepLT _ _ _ q374 q375) :); have q377 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q355 q363) q376 :);
                                             (HeckeWeil.Money.crash _ q377 :) :); (HeckeWeil.Money.refuteLt _ _ q378 :)
                                           have q380 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                           have q381 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                           have q382 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                           have q383 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                           have q384 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q382 q383
                                           have q385 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q381 q384)
                                           have q386 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q385) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                           have q387 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q386
                                           have q388 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                           have q389 := HeckeWeil.Money.NormLemma.tr _ _ _ q380 (HeckeWeil.Money.NormLemma.tr _ _ _ q387 q388)
                                           have q390 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q389
                                           have q391 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q51 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q390
                                           have q392 := HeckeWeil.Money.Translate.r_le (-scope u.base) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q391) (HeckeWeil.Money.NormLemma.rr t)
                                           have q393 := HeckeWeil.Money.Translate.yes _ _ q392 (And.left ht)
                                           have q401 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                           have q405 := fun (q396 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q397 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q399 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q396 :); have q400 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q397 :);
                                             have q404 := (fun (q398 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q402 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _
                                             (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q401 q398 :); have q403 := (HeckeWeil.Money.stepTT _ _ _ q399 (HeckeWeil.Money.stepTL _ _ _ q400 q402) :);
                                             (HeckeWeil.Money.crash _ q403 :) :); (HeckeWeil.Money.refuteLe _ _ q404 :)
                                           have q406 := HeckeWeil.Money.protectCut _ q405 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q407 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                             (HeckeWeil.Money.Bridge.dyadic _ _ _ q5 1) HeckeWeil.Money.DB.onePos q406
                                           have q416 := fun (q408 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q409 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q411 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q408 :); have q412 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q409 :);
                                             have q415 := (fun (q410 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q413 := (HeckeWeil.Money.stepTL _ _ _ q412 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                             (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q410) :);
                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q411 q413) :) :); (HeckeWeil.Money.refuteLe _ _ q415 :)
                                           have q417 := HeckeWeil.Money.protectCut _ q416 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q425 := HeckeWeil.Money.payLeft _ _ _ q351 _ (HeckeWeil.Money.payLeaf 0 1 q2)
                                           have q426 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (ParamV.P u)) _ q425
                                           let q427 := q353 + HeckeWeil.Money.scale 1 q68
                                           let q428 := q352 + q427
                                           have q429 := HeckeWeil.Money.payLeft _ _ _ (q349 + q351) _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u))
                                           have q430 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q428 _ q429)
                                           have q432 := HeckeWeil.Money.payLeft _ _ _ q427 _ (HeckeWeil.Money.payLeaf 1 1 q61)
                                           let q433 := q357 + (q349 + q351)
                                           have q434 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q433 _ q432)
                                           have q435 := HeckeWeil.Money.payRight _ _ _ q433 _ (@HeckeWeil.Money.payRight 1 q427 _ q360 q345 (@HeckeWeil.Money.payLeft 1 q353 q364 _ q345 (HeckeWeil.Money.payLeaf 1 1 q345)))
                                           have q437 := HeckeWeil.Money.payRight _ _ _ q349 _ (HeckeWeil.Money.payLeaf 0 1 t)
                                           let q438 := q360 + (q364 + HeckeWeil.Money.scale 1 q68)
                                           have q439 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q357 _ q437)
                                           have q440 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 t) _ (HeckeWeil.Money.payLeaf 0 1 q2)
                                           have q441 := HeckeWeil.Money.payLeft _ _ _ q438 _ (HeckeWeil.Money.payRight _ _ _ q357 _ q440)
                                           have q444 := HeckeWeil.Money.payRight _ _ _ (q357 + (q371 + q351)) _ (@HeckeWeil.Money.payRight 1 _ q427 q360 q68 (@HeckeWeil.Money.payRight 1 _ _ q353 q68 (@HeckeWeil.Money.payLeaf 0 1 q68)))
                                           have q446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (ParamV.P u) + (q371 + q351)) _ (@HeckeWeil.Money.payRight 1 _ q427 q360 q68 (@HeckeWeil.Money.payRight 1 _ _ q353 q68
                                             (@HeckeWeil.Money.payLeaf 0 1 q68)))
                                           have q452 := fun (q418 : q2 = q2) (q419 : q345 = q345) (q420 : t < q2) (q421 : q345 ≤ t) (q422 : q68 ≤ ParamV.P u) (q423 : 0 < q68) => have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (HeckeWeil.Money.payLeft _ _ _ q428 _ q426) q430 (HeckeWeil.Money.weakenEq _ _ q418) :); have q436 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q434 q435 (HeckeWeil.Money.flipEq _ _ q419) :);
                                             have q442 := (HeckeWeil.Money.stepLT _ _ _ q436 (HeckeWeil.Money.payLt _ _ _ _ _ _ q439 q441 q420) :); have q443 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q438 _ q345
                                             (@HeckeWeil.Money.payRight 1 q427 _ q360 q345 (@HeckeWeil.Money.payLeft 1 q353 q364 _ q345 (HeckeWeil.Money.payLeaf 1 1 q345)))) (@HeckeWeil.Money.payLeft 1 _ _ _ t
                                             (@HeckeWeil.Money.payRight 1 _ _ q357 t (@HeckeWeil.Money.payRight 1 _ q351 q371 t (HeckeWeil.Money.payLeaf 0 1 t)))) q421 :); have q445 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q444
                                             (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q357 _ _ _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u)))) q422 :); have q447 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                             (@HeckeWeil.Money.payZero 1 _) q446 q423 :); have q451 := (fun (q424 : q61 ≤ 0) => have q448 := (HeckeWeil.Money.stepTL _ _ _ q447 (@HeckeWeil.Money.payLe 1 _ _ _ q61 _
                                             (@HeckeWeil.Money.payRight 1 q428 _ _ q61 q432) (@HeckeWeil.Money.payZero 1 _) q424) :); have q449 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q443 q445) q448 :);
                                             have q450 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q431 q442) q449 :); (HeckeWeil.Money.crash _ q450 :) :); (HeckeWeil.Money.refuteLe _ _ q451 :)
                                           have q454 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q338) q341
                                           have q455 := HeckeWeil.Money.DB.logPosLe _ _ q338 (HeckeWeil.Money.weakenEq _ _ q46)
                                           have q456 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                           have q457 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q23)
                                           have q458 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                           have q461 := fun (q1 : ¬q2 ≤ t) => have q394 := (HeckeWeil.Money.protectCut _ q379 (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.rr q345) (HeckeWeil.Money.refuteLe _ _ q1) q393 :);
                                             have q395 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (ParamV.P u)) _ _ _ (HeckeWeil.Money.Bridge.right q61) q342 q394 :); have q453 := (HeckeWeil.Money.protectCut _ q452
                                             (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.rr q345) (HeckeWeil.Money.refuteLe _ _ q1) q393 q341 (HeckeWeil.Money.DB.evenPos _ 100 q338) :);
                                             have q459 := (HeckeWeil.Money.protectCut _ q312 (HeckeWeil.Money.protectCut _ q337) q395 q407 q48 q417 q453 q454 q455 (HeckeWeil.Money.DB.rpLog _ _ _ q41 q42) (@HeckeWeil.Money.DB.logPosLe _ q23
                                             (@Real.exp_pos _) q25) q456 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q457
                                             (@Real.log_exp _) q458 (HeckeWeil.Money.DB.powLog q3 100) (HeckeWeil.Money.NormLemma.qp_pos 0 9) (HeckeWeil.Money.DB.mulScale 99 0 q4) :); have q460 := (HeckeWeil.Money.protectCut _ q55
                                             (HeckeWeil.Money.relax _ _ q459) :); (HeckeWeil.Money.badPair _ _ q49 q460 :)
                                           exact Classical.byContradiction q461), by (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 : ℝ := Nat.cast (Param.r u.base)
                                                                                      let q3 := Real.log q2
                                                                                      have q4 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q10 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                        (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                                      have q14 := fun (q5 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                        (q6 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                        have q8 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q5 :); have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q6 :); have q13 := (fun (q7 : HeckeWeil.Money.scale 4 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q10 q7 :); have q12 := (HeckeWeil.Money.stepTT _ _ _ q8
                                                                                        (HeckeWeil.Money.stepTT _ _ _ q9 q11) :); (HeckeWeil.Money.crash _ q12 :) :); (HeckeWeil.Money.refuteLt _ _ q13 :)
                                                                                      have q15 := HeckeWeil.Money.protectCut _ q14 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                      have q16 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q4 2) HeckeWeil.Money.DB.onePos q15
                                                                                      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                      have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                        (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                      have q19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q18
                                                                                      have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ q19 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                                      have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q20
                                                                                      let q22 : ℝ := Nat.cast u.base.t
                                                                                      have q23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q21) (HeckeWeil.Money.NormLemma.rr q22)
                                                                                      have q24 := HeckeWeil.Money.Translate.yes _ _ q23 (Param.t_big u.base)
                                                                                      have q25 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q24
                                                                                      let q27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q22)
                                                                                      let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q22
                                                                                      have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q27) _ (HeckeWeil.Money.payLeaf 0 1 q28)
                                                                                      have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q31
                                                                                      have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q28) _ (HeckeWeil.Money.payLeaf 1 1 q27)
                                                                                      have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q33
                                                                                      have q39 := fun (q26 : q27 = q28) (q29 : q27 ≤ q3) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q26) :);
                                                                                        have q38 := (fun (q30 : q3 < q28) => have q36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q27 q3 q34
                                                                                        (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q3 q28 (@HeckeWeil.Money.payLeft 1 _ _ _ q3
                                                                                        (@HeckeWeil.Money.payLeaf 1 1 q3)) q32 q30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :);
                                                                                        (HeckeWeil.Money.refuteLt _ _ q38 :)
                                                                                      have q40 := HeckeWeil.Money.NormLemma.ticomm q22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                      have q42 := HeckeWeil.Money.DB.rpPos _ q22 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                      have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                        (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q22 q22 (@HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                                        (HeckeWeil.Money.NormLemma.rr q22)))
                                                                                      have q44 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q43
                                                                                      have q45 := HeckeWeil.Money.Translate.yes _ _ q44 (Param.r_eq u.base)
                                                                                      have q46 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
                                                                                      have q47 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q46
                                                                                      have q48 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q3)
                                                                                        (HeckeWeil.Money.DB.mulPP _ _ q16 q25) q47
                                                                                      let q50 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                                                      have q54 := fun (q49 : q50 ≤ 0) => have q53 := (fun (q51 : 0 < q3) => have q52 := (HeckeWeil.Money.DB.Same.pos
                                                                                        (HeckeWeil.Money.DB.scaleSame 99 0 q3) q51 :); (HeckeWeil.Money.absurdLt _ _ q52 q49 :) :); (HeckeWeil.Money.refuteLt _ _ q53 :)
                                                                                      let q56 := HeckeWeil.Money.scale 1 q50
                                                                                      let q57 := HeckeWeil.Money.scale 100 q3
                                                                                      let q59 := Real.log (ParamV.P u)
                                                                                      let q60 := q50 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                                                      let q61 := Real.log q60
                                                                                      let q66 := Real.log (q2 ^ 100)
                                                                                      let q71 := Real.log q22
                                                                                      have q84 := HeckeWeil.Money.payRight _ _ _
                                                                                        (HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1) _
                                                                                        (HeckeWeil.Money.payLeaf 0 7098368000 q3)
                                                                                      let q85 := HeckeWeil.Money.scale 70983680 q59 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                      let q86 := Real.log q3
                                                                                      let q87 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q86
                                                                                      let q88 := Real.log q50
                                                                                      let q89 := HeckeWeil.Money.scale 7098368 q88
                                                                                      let q90 := q87 + q89
                                                                                      let q91 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1) + q90
                                                                                      have q92 := HeckeWeil.Money.payLeft _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q84)
                                                                                      let q93 := HeckeWeil.Money.scale 70983680 q61
                                                                                      let q94 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93
                                                                                      let q95 := HeckeWeil.Money.scale 70983680 q66
                                                                                      let q96 := q95 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      let q97 := q94 + q96
                                                                                      let q98 := Real.log q28
                                                                                      let q99 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q98
                                                                                      let q100 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q71
                                                                                      let q101 := q99 + q100
                                                                                      let q102 := q101 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                      let q103 := q97 + q102
                                                                                      let q104 := HeckeWeil.Money.scale 0 q3
                                                                                      let q105 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q104
                                                                                      let q106 := q105 + q85 + q91
                                                                                      let q107 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + HeckeWeil.Money.scale 7098368000 q3
                                                                                      let q108 := q107 + q85
                                                                                      let q109 := q108 + q91 + q103
                                                                                      have q110 := HeckeWeil.Money.payScale 70983680 100 (q106 + q103) q109 q3 (HeckeWeil.Money.payLeft _ _ _ q103 _ q92)
                                                                                      have q111 := HeckeWeil.Money.payLeft _ _ _ q102 _ (@HeckeWeil.Money.payRight 70983680 q96 _ q94 q66 (@HeckeWeil.Money.payLeft 70983680 q95 _ _ q66
                                                                                        (@HeckeWeil.Money.payLeaf 70983680 70983680 q66)))
                                                                                      have q113 := HeckeWeil.Money.payLeft _ _ _ q91 _
                                                                                        (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q105 q85 _
                                                                                        (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q104 _
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                                                      let q114 := HeckeWeil.Money.scale 141967360 q66
                                                                                      let q115 := q114 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      let q116 := q94 + q115
                                                                                      let q117 := q116 + q102
                                                                                      let q118 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 1 + q104
                                                                                      let q119 := q118 + q85
                                                                                      let q120 := q119 + q91
                                                                                      let q121 := q120 + q117
                                                                                      have q122 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q121
                                                                                        (q106 + q117) 1 (HeckeWeil.Money.payLeft _ _ _ q117 _ q113)
                                                                                      have q123 := HeckeWeil.Money.payLeft _ _ _ q91 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q85 _ q118 _
                                                                                        (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 _)))
                                                                                      have q124 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 1 q121
                                                                                        (q118 + (HeckeWeil.Money.scale 70983680 q59 + HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q91 + q117)
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q117 _ q123)
                                                                                      have q126 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 (Real.log
                                                                                        (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                      have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q126
                                                                                      have q128 := HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q127)
                                                                                      have q130 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 2415449464315848119017587485406225655616489611264
                                                                                        (Real.log 1)
                                                                                      have q131 := HeckeWeil.Money.payRight _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q130
                                                                                      have q132 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q131)
                                                                                      let q133 := q101 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                      have q134 := HeckeWeil.Money.payLeft _ _ _ (q116 + q133) _ q132
                                                                                      have q137 := HeckeWeil.Money.payLeft _ _ _ q133 _ (@HeckeWeil.Money.payLeft 7098368 _ q94 q115 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q93 _
                                                                                        (@HeckeWeil.Money.payLeaf 0 7098368 _)))
                                                                                      let q138 := q119 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402
                                                                                        (Real.log 1) + q90)
                                                                                      have q139 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                      have q140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q139
                                                                                      have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q140
                                                                                      let q142 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93 + q115
                                                                                      have q143 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q141)
                                                                                      let q144 := q101 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                      let q145 := q142 + q144
                                                                                      let q146 := q138 + q145
                                                                                      have q147 := HeckeWeil.Money.payScale 7098368 1 (q138 + (q142 + q133)) q146 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                        (HeckeWeil.Money.payRight _ _ _ q138 _ q143)
                                                                                      have q148 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                      have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q148
                                                                                      have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q149
                                                                                      have q151 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q150)
                                                                                      have q152 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q147 (HeckeWeil.Money.payRight _ _ _ q138 _ q151)
                                                                                      have q154 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q155 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402
                                                                                        (Real.log 1)) _ q154
                                                                                      have q156 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q155)
                                                                                      have q157 := HeckeWeil.Money.payScale 7098368 2 q146
                                                                                        (q119 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402
                                                                                        (Real.log 1) + q90) + q145) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q145 _ q156)
                                                                                      have q158 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402 7098368
                                                                                        (Real.log 1)
                                                                                      have q159 := HeckeWeil.Money.payRight _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q158
                                                                                      have q160 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q159)
                                                                                      have q161 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q157 (HeckeWeil.Money.payLeft _ _ _ q145 _ q160)
                                                                                      have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                        (HeckeWeil.Money.payLeaf 0 70983680 q61)
                                                                                      have q164 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q163)
                                                                                      let q165 := q119 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1) + q90)
                                                                                      let q166 := HeckeWeil.Money.scale 0 q61
                                                                                      let q167 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q166 + q115 + q144
                                                                                      let q168 := q165 + q167
                                                                                      have q169 := HeckeWeil.Money.payScale 7098368 10 q168 (q165 + q145) q61 (HeckeWeil.Money.payRight _ _ _ q165 _ q164)
                                                                                      have q170 := HeckeWeil.Money.payRight _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1)) _ (@HeckeWeil.Money.payRight 7098368 q89 _ q87 q88 (@HeckeWeil.Money.payLeaf 7098368 7098368 q88))
                                                                                      have q171 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q170)
                                                                                      have q172 := HeckeWeil.Money.payScale 7098368 1 q168
                                                                                        (q119 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1) + (q87 + HeckeWeil.Money.scale 14196736 q88)) + q167) q88 q171
                                                                                      have q174 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                      have q175 := HeckeWeil.Money.payLeft _ _ _ q115 _ (HeckeWeil.Money.payLeft _ _ _ q166 _ q174)
                                                                                      have q176 := HeckeWeil.Money.payRight _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q175)
                                                                                      have q177 := HeckeWeil.Money.payRight _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1)) _ (@HeckeWeil.Money.payLeft 7098368 q87 _ q89 q86
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 7098368 q86))
                                                                                      let q178 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q166
                                                                                      let q179 := q178 + q115
                                                                                      have q180 := HeckeWeil.Money.payLeft _ _ _ (q179 + q144) _ (HeckeWeil.Money.payRight _ _ _ q119 _ q177)
                                                                                      have q187 := fun (q181 : 0 < q60) (q182 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q183 : 0 ≤ q50) => have q186 := (fun (q184 : q50 ≤ 0) =>
                                                                                        HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q182 q183 q184) q181 :); (HeckeWeil.Money.refuteLe _ _ q186 :)
                                                                                      let q190 := HeckeWeil.Money.scale 0 q71
                                                                                      have q191 := HeckeWeil.Money.payLeft _ _ _ (q99 + q190 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                                                        (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q115 q178 _
                                                                                        (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ _ q114 _
                                                                                        (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 2415449464315848119017587485406225655616496709632 _)))
                                                                                      let q192 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616510906368 q86 + q89
                                                                                      let q193 := q119 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1) + q192)
                                                                                      have q194 := HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616496709632 q71
                                                                                      have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                        (HeckeWeil.Money.payRight _ _ _ q99 _ q194)
                                                                                      have q196 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q195)
                                                                                      have q197 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q193 _ q191) q196
                                                                                      have q198 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 q98
                                                                                      have q199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q190 _ q198)
                                                                                      let q200 := q178 + (q114 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                      have q201 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q199)
                                                                                      have q206 := HeckeWeil.Money.payLeaf 14196736 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q207 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1)) _ q206
                                                                                      have q208 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q207)
                                                                                      let q209 := HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 q98
                                                                                      let q210 := q209 + q190
                                                                                      let q211 := q200 + (q210 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                      let q212 := HeckeWeil.Money.scale 14196736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1) + q192
                                                                                      let q213 := q119 + q212 + q211
                                                                                      have q214 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 10000 q213
                                                                                        (q193 + q211) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q211 _ q208)
                                                                                      have q215 := HeckeWeil.Money.payLeft _ _ _ q212 _
                                                                                        (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 q118 _ q85 _
                                                                                        (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 _ _ q104 _
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 _)))
                                                                                      let q216 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000004830898928631696238035174970812451311233007616000 1 + q104
                                                                                      let q217 := q216 + q85 + q212
                                                                                      have q218 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 6932 q213
                                                                                        (q217 + q211) 1 (HeckeWeil.Money.payLeft _ _ _ q211 _ q215)
                                                                                      have q219 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q126
                                                                                      have q220 := HeckeWeil.Money.payRight _ _ _ q200 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q219)
                                                                                      have q221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                        (HeckeWeil.Money.payRight _ _ _ q209 _ q194)
                                                                                      have q222 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q221)
                                                                                      have q225 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 70983680 70983680 q66)
                                                                                      let q226 := q209 + q100 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                      have q227 := HeckeWeil.Money.payLeft _ _ _ q226 _ (HeckeWeil.Money.payRight _ _ _ q178 _ q225)
                                                                                      have q228 := HeckeWeil.Money.payLeft _ _ _ q212 _ (@HeckeWeil.Money.payRight 70983680 q85 _ q216 q59 (@HeckeWeil.Money.payLeft 70983680 _ _ _ q59
                                                                                        (@HeckeWeil.Money.payLeaf 70983680 70983680 q59)))
                                                                                      have q229 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (q178 + (q95 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q226) _ q228
                                                                                      have q231 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      have q232 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q231)
                                                                                      let q233 := HeckeWeil.Money.scale 141967360 q59 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                      let q234 := q216 + q233
                                                                                      have q235 := HeckeWeil.Money.payRight _ _ _ (q234 + q212) _ (HeckeWeil.Money.payLeft _ _ _ q226 _ q232)
                                                                                      have q236 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log 1)
                                                                                      have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q236
                                                                                      have q238 := HeckeWeil.Money.payRight _ _ _ q234 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q237)
                                                                                      let q239 := q178 + (q95 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                      have q240 := HeckeWeil.Money.payLeft _ _ _ (q239 + q226) _ q238
                                                                                      have q246 := fun (q241 : 0 < q28) (q242 : 0 ≤ q22) => have q245 := (fun (q243 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                                        HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q243 q242) q241 :); (HeckeWeil.Money.refuteLe _ _ q245 :)
                                                                                      have q249 := HeckeWeil.Money.payRight _ _ _ (q234 + (HeckeWeil.Money.scale 14196736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1) + q192)) _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q226 q239 q98
                                                                                        (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 q101 _ _ q98
                                                                                        (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 q99 q209 q100 q98 q198)))
                                                                                      have q250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1)) _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ q89 q86
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616510906368 2415449464315848119017587485406225655616496709632 q86))
                                                                                      let q251 := q101 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                      let q252 := q239 + q251
                                                                                      have q253 := HeckeWeil.Money.payLeft _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q234 _ q250)
                                                                                      have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1)) _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808000 q87 _ q89 q86
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 q86))
                                                                                      let q256 := q105 + q233
                                                                                      have q257 := HeckeWeil.Money.payLeft _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q255)
                                                                                      have q258 := HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 1
                                                                                      have q259 := HeckeWeil.Money.payLeft _ _ _ q233 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q258)
                                                                                      let q260 := HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616000 q86 + q89
                                                                                      let q261 := HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1) + q260
                                                                                      have q262 := HeckeWeil.Money.payLeft _ _ _ q252 _ (HeckeWeil.Money.payLeft _ _ _ q261 _ q259)
                                                                                      have q263 := HeckeWeil.Money.payLeaf 14196736 309177531432428559234251198131996883918912487424000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q264 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1)) _ q263
                                                                                      have q265 := HeckeWeil.Money.payRight _ _ _ q234 _ (HeckeWeil.Money.payLeft _ _ _ q260 _ q264)
                                                                                      let q266 := q234 + (HeckeWeil.Money.scale 14196736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1) + q260) + q252
                                                                                      have q267 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808000 128 q266 (q234 + q261 + q252) (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q252 _ q265)
                                                                                      have q268 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q257 q262) (HeckeWeil.Money.payNeg _ _ _ _ q267)
                                                                                      let q269 := HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1) + q90
                                                                                      have q270 := HeckeWeil.Money.payScale 7098368000 340282366920938463463374607431768211456 (q256 + q269 + q252) q266 (q86 + 1 + -HeckeWeil.Money.scale 128
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q268
                                                                                      have q275 := fun (q271 : 0 < q50) => have q274 := (fun (q272 : q3 ≤ 0) => have q273 := (HeckeWeil.Money.DB.Same.np
                                                                                        (HeckeWeil.Money.DB.scaleSame 99 0 q3) q272 :); (HeckeWeil.Money.absurdLe _ _ q273 q271 :) :); (HeckeWeil.Money.refuteLe _ _ q274 :)
                                                                                      have q279 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1)
                                                                                      have q280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q279
                                                                                      let q281 := q107 + q233
                                                                                      have q282 := HeckeWeil.Money.payRight _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q280)
                                                                                      have q283 := HeckeWeil.Money.payLeaf 309177531432428559234251198131996883918912501620736 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q284 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1)) _ q283
                                                                                      have q285 := HeckeWeil.Money.payRight _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q284)
                                                                                      let q286 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1) + q90
                                                                                      let q287 := q281 + q286
                                                                                      have q288 := HeckeWeil.Money.payScale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 1
                                                                                        (q281 + (HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1) + q90) + q252) (q287 + q252) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q252 _ q285)
                                                                                      have q289 := HeckeWeil.Money.payLeft _ _ _ q251 _
                                                                                        (@HeckeWeil.Money.payRight 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ q96 q178 _
                                                                                        (@HeckeWeil.Money.payRight 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ _ q95 _
                                                                                        (@HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _)))
                                                                                      have q290 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q288 (HeckeWeil.Money.payRight _ _ _ q287 _ q289)
                                                                                      have q292 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                                        (HeckeWeil.Money.payLeaf 70983680 70983680 q59)
                                                                                      have q293 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q292)
                                                                                      have q294 := HeckeWeil.Money.payLeft _ _ _ (q178 + q96 + q251) _ q293
                                                                                      let q295 := q108 + q286
                                                                                      have q296 := HeckeWeil.Money.payRight _ _ _ q295 _ (@HeckeWeil.Money.payLeft 70983680 _ q97 q251 q61 (@HeckeWeil.Money.payLeft 70983680 q178 q94 q96 q61
                                                                                        (@HeckeWeil.Money.payRight 70983680 q166 q93 _ q61 (HeckeWeil.Money.payLeaf 0 70983680 q61))))
                                                                                      have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q140
                                                                                      have q298 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q297)
                                                                                      let q299 := q295 + q103
                                                                                      have q300 := HeckeWeil.Money.payScale 1733 4096 q299 (q295 + (q97 + q251)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                        (HeckeWeil.Money.payRight _ _ _ q295 _ q298)
                                                                                      have q301 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874 32965126
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q302 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1)) _ q301
                                                                                      have q303 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q302)
                                                                                      have q304 := HeckeWeil.Money.payScale 1733 19022 q299 q109 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q103 _ q303)
                                                                                      have q310 := fun (q55 : q56 = q57 → q27 = q28 → 0 < q50 → q3 ≤ q27 → 0 < q28) (q58 : q59 ≤ q61) (q62 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q63 : q28 ≤ q3) (q64 : Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q65 : q66 ≤ q59) (q67 : q3 ≤ q27) (q68 : q27 = q28) (q69 : 0 < q60) (q70 : Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q71)
                                                                                        (q72 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) (q73 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q74 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q75 : HeckeWeil.Money.scale 10000 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q76 : Real.log 1 = 0) (q77 : 0 ≤ q22) (q78 : Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                        (q79 : HeckeWeil.Money.scale 1
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                                        (q80 : q66 = q57) (q81 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q82 : q56 = q57) => have q112 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q110
                                                                                        (HeckeWeil.Money.payRight _ _ _ q106 _ q111) (HeckeWeil.Money.flipEq _ _ q80) :); have q125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q124
                                                                                        (@HeckeWeil.Money.flipEq _ _ q79) :); have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q123)
                                                                                        (HeckeWeil.Money.payRight _ _ _ q120 _ q128) (@HeckeWeil.Money.flipEq _ _ q78) :); have q135 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                        (@HeckeWeil.Money.payZero 2415449464315848119017587485406225655616489611264 _) q134 (HeckeWeil.Money.flipEq _ _ q76) :);
                                                                                        have q136 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q112 q125) (HeckeWeil.Money.stepLL _ _ _ q129 q135) :);
                                                                                        have q153 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q138 _ q137) q152 (@HeckeWeil.Money.weakenEq _ _ q74) :);
                                                                                        have q162 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q138 _ q151) q161 (@HeckeWeil.Money.weakenEq _ _ q73) :);
                                                                                        have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q217 _ q220) q222 q70 :); have q224 := (HeckeWeil.Money.stepTL _ _ _
                                                                                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q214 q218 q75) q223 :); have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                        (HeckeWeil.Money.payRight _ _ _ q217 _ q227) q229 q65 :); have q291 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q252 _ q282) q290 q62 :); have q305 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q294 q296 q58)
                                                                                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q300 q304 q72) :); have q309 := (fun (q83 : 0 ≤ q50) => have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q172
                                                                                        (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q50 0 9 q83)) :); have q188 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                                        (HeckeWeil.Money.protectCut _ q187 q69 q81 q83) :); have q189 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q171 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 q180)
                                                                                        (HeckeWeil.Money.weakenEq _ _ q188) :); have q202 := (q55 q82 q68 (HeckeWeil.Money.protectCut _ q187 q69 q81 q83) q67 :);
                                                                                        have q203 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q202) :); have q204 := (HeckeWeil.Money.stepLL _ _ _ q189
                                                                                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q197 q201 q203) :); have q205 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q153 q162)
                                                                                        (HeckeWeil.Money.stepLL _ _ _ q173 q204) :); have q247 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q4 _ _ _ (HeckeWeil.Money.Bridge.right 1)
                                                                                        (HeckeWeil.Money.protectCut _ q246 q202 q77) q64 :); have q248 := (HeckeWeil.Money.stepLT _ _ _ q230
                                                                                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q235 q240 q247) :); have q254 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q253
                                                                                        (@HeckeWeil.Money.Bridge.cmpLe _ q28 q98 (@HeckeWeil.Money.Bridge.right q28) _ q3 q86 (HeckeWeil.Money.Bridge.right q3) q202 q63) :);
                                                                                        have q276 := (HeckeWeil.Money.protectCut _ q275 (HeckeWeil.Money.protectCut _ q187 q69 q81 q83) :); have q277 := (HeckeWeil.Money.Bridge.tangent _ _ _
                                                                                        (HeckeWeil.Money.Bridge.right q3) 128 q276 :); have q278 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q270 (@HeckeWeil.Money.payLeft 7098368000 _ _ q252 q3
                                                                                        (@HeckeWeil.Money.payLeft 7098368000 q256 _ q269 q3 (@HeckeWeil.Money.payLeft 7098368000 q105 q107 q233 q3 q84))) q277 :);
                                                                                        have q306 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q254 q278) (HeckeWeil.Money.stepTL _ _ _ q291 q305) :);
                                                                                        have q307 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q224 q248) q306 :); have q308 := (HeckeWeil.Money.stepLT _ _ _
                                                                                        (HeckeWeil.Money.stepLL _ _ _ q136 q205) q307 :); (HeckeWeil.Money.crash _ q308 :) :); (HeckeWeil.Money.refuteLe _ _ q309 :)
                                                                                      let q316 := HeckeWeil.Money.scale 0 q50
                                                                                      let q317 := HeckeWeil.Money.scale 100 q28
                                                                                      let q318 := q317 + HeckeWeil.Money.scale 100 q27
                                                                                      let q319 := q57 + q316 + q318
                                                                                      have q320 := HeckeWeil.Money.payScale 1 1 q319 (q57 + q56 + q318) q50 (@HeckeWeil.Money.payLeft 1 _ _ _ q50 (@HeckeWeil.Money.payRight 1 _ q56 q57 q50
                                                                                        (@HeckeWeil.Money.payLeaf 0 1 q50)))
                                                                                      let q321 := HeckeWeil.Money.scale 200 q3 + q316
                                                                                      have q322 := HeckeWeil.Money.payScale 1 100 q319 (q321 + q318) q3 (@HeckeWeil.Money.payLeft 100 _ _ q318 q3 (@HeckeWeil.Money.payLeft 100 q57 _ q316 q3
                                                                                        (@HeckeWeil.Money.payLeaf 100 100 q3)))
                                                                                      have q324 := HeckeWeil.Money.payRight _ _ _ q317 _ (HeckeWeil.Money.payLeaf 0 100 q27)
                                                                                      let q325 := HeckeWeil.Money.scale 0 q27
                                                                                      have q326 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payLeaf 100 100 q28)
                                                                                      let q328 := HeckeWeil.Money.scale 200 q28 + q325
                                                                                      have q329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3) _ (HeckeWeil.Money.payLeaf 0 1 q50)
                                                                                      have q335 := fun (q311 : q56 = q57) (q312 : q27 = q28) (q313 : 0 < q50) (q314 : q3 ≤ q27) => have q323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q320 q322
                                                                                        (HeckeWeil.Money.weakenEq _ _ q311) :); have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q321 _ q324)
                                                                                        (HeckeWeil.Money.payRight _ _ _ q321 _ q326) (HeckeWeil.Money.weakenEq _ _ q312) :); have q330 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                        (HeckeWeil.Money.payZero 1 (q321 + q328)) (HeckeWeil.Money.payLeft _ _ _ q328 _ q329) q313 :); have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 q57 _ q56 q3 (@HeckeWeil.Money.payLeaf 100 100 q3)))
                                                                                        (@HeckeWeil.Money.payRight 100 _ q318 _ q27 q324) q314 :); have q334 := (fun (q315 : q28 ≤ 0) => have q332 := (HeckeWeil.Money.stepLL _ _ _
                                                                                        (@HeckeWeil.Money.payLe 100 _ _ _ q28 _ (@HeckeWeil.Money.payRight 100 _ q328 _ q28 q326) (@HeckeWeil.Money.payZero 100 _) q315) q331 :);
                                                                                        have q333 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q323 q327) (HeckeWeil.Money.stepTL _ _ _ q330 q332) :);
                                                                                        (HeckeWeil.Money.crash _ q333 :) :); (HeckeWeil.Money.refuteLe _ _ q334 :)
                                                                                      have q336 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
                                                                                      have q337 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                                        (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                                                        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q2 99))
                                                                                      have q338 := HeckeWeil.Money.Translate.r_le _ _ _ _ q337 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                                      have q339 := HeckeWeil.Money.Translate.yes _ _ q338 (@And.left _ _ (@ParamV.P_bounds u))
                                                                                      have q340 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q336) q339
                                                                                      let q344 := HeckeWeil.Money.scale 1 q60
                                                                                      have q345 := HeckeWeil.Money.payLeft _ _ _ q344 _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u))
                                                                                      have q346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 t) _ q345
                                                                                      have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (ParamV.P u) + q344) _ (HeckeWeil.Money.payLeaf 1 1 t)
                                                                                      have q352 := fun (q341 : ParamV.P u < t) (q342 : t ≤ q60) => have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q347 (@HeckeWeil.Money.payRight 1 _ _ _ q60
                                                                                        (@HeckeWeil.Money.payRight 1 q344 _ _ q60 (@HeckeWeil.Money.payLeaf 1 1 q60))) q342 :); have q351 := (fun (q343 : q60 < ParamV.P u) =>
                                                                                        have q349 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q60 (@HeckeWeil.Money.payRight 1 q344 _ _ q60
                                                                                        (@HeckeWeil.Money.payLeaf 1 1 q60))) q346 q343 :); have q350 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q346 q347 q341)
                                                                                        (HeckeWeil.Money.stepLT _ _ _ q348 q349) :); (HeckeWeil.Money.crash _ q350 :) :); (HeckeWeil.Money.refuteLt _ _ q351 :)
                                                                                      have q353 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                                                                      have q354 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                                                      have q355 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                                                      have q356 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                                                      have q357 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q355 q356
                                                                                      have q358 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q354 q357)
                                                                                      have q359 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q358) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                                      have q360 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q359
                                                                                      have q361 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                                      have q362 := HeckeWeil.Money.NormLemma.tr _ _ _ q353 (HeckeWeil.Money.NormLemma.tr _ _ _ q360 q361)
                                                                                      have q363 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q362
                                                                                      have q364 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
                                                                                        (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q363
                                                                                      have q365 := HeckeWeil.Money.Translate.r_le _ (scope u.base) _ _ (HeckeWeil.Money.NormLemma.rr t) q364
                                                                                      have q366 := HeckeWeil.Money.Translate.yes _ _ q365 (And.right ht)
                                                                                      have q374 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                        (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                                                      have q378 := fun (q369 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                        (q370 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                        have q372 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q369 :); have q373 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q370 :); have q377 := (fun (q371 : HeckeWeil.Money.scale 2
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q375 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q374 q371 :); have q376 := (HeckeWeil.Money.stepTT _ _ _ q372
                                                                                        (HeckeWeil.Money.stepTL _ _ _ q373 q375) :); (HeckeWeil.Money.crash _ q376 :) :); (HeckeWeil.Money.refuteLe _ _ q377 :)
                                                                                      have q379 := HeckeWeil.Money.protectCut _ q378 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                      have q380 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q4 1) HeckeWeil.Money.DB.onePos q379
                                                                                      have q389 := fun (q381 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                        (q382 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                        have q384 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q381 :); have q385 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q382 :); have q388 := (fun (q383 : 1 ≤ Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) => have q386 := (HeckeWeil.Money.stepTL _ _ _ q385 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q383) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q384 q386) :) :);
                                                                                        (HeckeWeil.Money.refuteLe _ _ q388 :)
                                                                                      have q390 := HeckeWeil.Money.protectCut _ q389 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                      have q391 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q336) q339
                                                                                      have q392 := HeckeWeil.Money.DB.logPosLe _ _ q336 (HeckeWeil.Money.weakenEq _ _ q45)
                                                                                      have q393 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q2 50) q339
                                                                                      have q395 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                                                      have q396 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q22)
                                                                                      have q397 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                                      have q400 := fun (q1 : ¬t ≤ ParamV.P u) => have q367 := (HeckeWeil.Money.protectCut _ q352 (HeckeWeil.Money.refuteLe _ _ q1) q366 :);
                                                                                        have q368 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (ParamV.P u)) _ _ _ (HeckeWeil.Money.Bridge.right q60) q340 q367 :);
                                                                                        have q394 := (HeckeWeil.Money.stepLT _ _ _ q393 (HeckeWeil.Money.refuteLe _ _ q1) :); have q398 := (HeckeWeil.Money.protectCut _ q310
                                                                                        (HeckeWeil.Money.protectCut _ q335) q368 q380 q47 q390 q391 q392 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) (HeckeWeil.Money.stepTL _ _ _ q394 q366)
                                                                                        (@HeckeWeil.Money.DB.logPosLe _ q22 (@Real.exp_pos _) q24) q395 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                                                        (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q396 (@Real.log_exp _) q397
                                                                                        (HeckeWeil.Money.DB.powLog q2 100) (HeckeWeil.Money.NormLemma.qp_pos 0 9) (HeckeWeil.Money.DB.mulScale 99 0 q3) :);
                                                                                        have q399 := (HeckeWeil.Money.protectCut _ q54 (HeckeWeil.Money.relax _ _ q398) :); (HeckeWeil.Money.badPair _ _ q48 q399 :)
                                                                                      exact Classical.byContradiction q400)⟩
  obtain ⟨y,k⟩ := m.sample w (t := t + 10/u.L) ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := -ParamV.P u
                                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                    let q4 : ℝ := Nat.cast (Param.r u.base)
                                                    let q5 := Real.log q4
                                                    have q6 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1) _
                                                      (HeckeWeil.Money.payLeaf 0 3549184000 q5)
                                                    let q7 := HeckeWeil.Money.scale 35491840 (Real.log (ParamV.P u)) + HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                    let q8 := Real.log q5
                                                    let q9 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 q8
                                                    let q10 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
                                                    let q11 := Real.log q10
                                                    let q12 := HeckeWeil.Money.scale 3549184 q11
                                                    let q13 := q9 + q12
                                                    let q14 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1) + q13
                                                    have q15 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q6)
                                                    let q16 := q10 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                    let q17 := Real.log q16
                                                    let q18 := HeckeWeil.Money.scale 35491840 q17
                                                    let q19 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q18
                                                    let q20 := q4 ^ 100
                                                    let q21 := HeckeWeil.Money.scale 35491840 (Real.log q20)
                                                    let q22 := q21 + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    let q23 := q19 + q22
                                                    let q24 : ℝ := Nat.cast u.base.t
                                                    let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q24
                                                    let q26 := Real.log q25
                                                    let q27 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 q26
                                                    let q28 := Real.log q24
                                                    let q29 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 q28
                                                    let q30 := q27 + q29
                                                    let q31 := q30 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                    let q32 := q23 + q31
                                                    let q33 := HeckeWeil.Money.scale 0 q5
                                                    let q34 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + q33
                                                    let q35 := q34 + q7 + q14
                                                    let q36 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + HeckeWeil.Money.scale 3549184000 q5
                                                    let q37 := q36 + q7
                                                    let q38 := q37 + q14 + q32
                                                    have q39 := HeckeWeil.Money.payScale 35491840 100 (q35 + q32) q38 q5 (HeckeWeil.Money.payLeft _ _ _ q32 _ q15)
                                                    have q40 := HeckeWeil.Money.payLeft _ _ _ q31 _ (@HeckeWeil.Money.payRight 35491840 q22 _ q19 _ (@HeckeWeil.Money.payLeft 35491840 q21 _ _ _
                                                      (@HeckeWeil.Money.payLeaf 35491840 35491840 _)))
                                                    have q41 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
                                                    have q42 := HeckeWeil.Money.payLe _ _ _ _ _ _ q39 (HeckeWeil.Money.payRight _ _ _ q35 _ q40) q41
                                                    have q43 := HeckeWeil.Money.payLeft _ _ _ q14 _
                                                      (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q34 q7 _
                                                      (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q33 _
                                                      (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                    let q44 := HeckeWeil.Money.scale 70983680 (Real.log q20)
                                                    let q45 := q44 + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    let q46 := q19 + q45
                                                    let q47 := q46 + q31
                                                    let q48 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 1 + q33
                                                    let q49 := q48 + q7
                                                    let q50 := q49 + q14
                                                    let q51 := q50 + q47
                                                    have q52 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q51
                                                      (q35 + q47) 1 (HeckeWeil.Money.payLeft _ _ _ q47 _ q43)
                                                    have q53 := HeckeWeil.Money.payLeft _ _ _ q14 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 q7 _ q48 _
                                                      (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 _)))
                                                    have q54 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 1 q51 (q48 + (HeckeWeil.Money.scale 35491840 (Real.log
                                                      (ParamV.P u)) + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q14 + q47)
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q47 _ q53)
                                                    have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q54 (@HeckeWeil.Money.flipEq _ _
                                                      (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                    have q56 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                    have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 3 0))) _ q56
                                                    have q58 := HeckeWeil.Money.payRight _ _ _ q46 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q57)
                                                    have q59 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q53) (HeckeWeil.Money.payRight _ _ _ q50 _ q58) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                    have q60 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1207724732157924059508793742703112827808244805632
                                                      (Real.log 1)
                                                    have q61 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) _ q60
                                                    have q62 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q61)
                                                    let q63 := q30 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                    have q64 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1207724732157924059508793742703112827808244805632 _) (HeckeWeil.Money.payLeft _ _ _ (q46 + q63) _ q62)
                                                      (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                    have q65 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q42 q55) (HeckeWeil.Money.stepLL _ _ _ q59 q64)
                                                    have q66 := HeckeWeil.Money.payLeft _ _ _ q63 _ (@HeckeWeil.Money.payLeft 3549184 _ q19 q45 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q18 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
                                                    let q67 := q49 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                      (Real.log 1) + q13)
                                                    have q68 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                    have q69 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q68
                                                    have q70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q69
                                                    let q71 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q18
                                                    let q72 := q71 + q45
                                                    have q73 := HeckeWeil.Money.payRight _ _ _ q72 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q70)
                                                    let q74 := q72 + (q30 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                    let q75 := q67 + q74
                                                    have q76 := HeckeWeil.Money.payScale 3549184 2 (q67 + (q72 + q63)) q75 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q67 _ q73)
                                                    have q77 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                    have q78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q77
                                                    have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q78
                                                    have q80 := HeckeWeil.Money.payRight _ _ _ q72 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q79)
                                                    have q81 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q76 (HeckeWeil.Money.payRight _ _ _ q67 _ q80)
                                                    have q82 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q67 _ q66) q81 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl))
                                                    have q83 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000 7098368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q84 := HeckeWeil.Money.payLeft _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                      (Real.log 1)) _ q83
                                                    have q85 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q84)
                                                    have q86 := HeckeWeil.Money.payScale 3549184 2 q75
                                                      (q49 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                      (Real.log 1) + q13) + q74) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q74 _ q85)
                                                    have q87 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861 3549184
                                                      (Real.log 1)
                                                    have q88 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) _ q87
                                                    have q89 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q88)
                                                    have q90 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q86 (HeckeWeil.Money.payLeft _ _ _ q74 _ q89)
                                                    have q91 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q67 _ q80) q90 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                    let q92 := HeckeWeil.Money.scale 0 q28
                                                    have q93 := HeckeWeil.Money.payLeft _ _ _ (q27 + q92 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                      (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q45 q71 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ q44 _
                                                      (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 1207724732157924059508793742703112827808248354816 _)))
                                                    let q94 := q49 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1) + q13)
                                                    have q95 := HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827808248354816 q28
                                                    have q96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q27 _ q95)
                                                    have q97 := HeckeWeil.Money.payRight _ _ _ q94 _ (HeckeWeil.Money.payRight _ _ _ q72 _ q96)
                                                    have q98 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q94 _ q93) q97
                                                    have q99 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 q26
                                                    have q100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q99)
                                                    let q101 := q44 + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    let q102 := q71 + q101
                                                    have q103 := HeckeWeil.Money.payRight _ _ _ q94 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q100)
                                                    have q112 := fun (q104 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q105 : HeckeWeil.Money.scale 10000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q107 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                      (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q104 :); have q108 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                      (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 0 48045692 _))) q105 :); have q111 := (fun (q106 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q109 := (HeckeWeil.Money.stepTL _ _ _ q108
                                                      (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q106) :);
                                                      (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q107 q109) :) :); (HeckeWeil.Money.refuteLe _ _ q111 :)
                                                    have q113 := HeckeWeil.Money.protectCut _ q112 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                    have q114 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                      (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                      (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                    have q115 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q114
                                                    have q116 := HeckeWeil.Money.NormLemma.tr _ _ _ q115 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                    have q117 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q116
                                                    have q118 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q117) (HeckeWeil.Money.NormLemma.rr q24)
                                                    have q119 := HeckeWeil.Money.Translate.yes _ _ q118 (Param.t_big u.base)
                                                    have q120 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q119
                                                    have q121 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q113 q120)
                                                    have q122 := HeckeWeil.Money.payLe _ _ _ _ _ _ q98 q103 (HeckeWeil.Money.flipEq _ _ q121)
                                                    let q123 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q26
                                                    let q124 := q123 + q92 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                    have q125 := HeckeWeil.Money.payLeft _ _ _ q124 _ (@HeckeWeil.Money.payLeft 35491840 _ q71 q101 q17 (@HeckeWeil.Money.payRight 35491840 _ q18 _ q17
                                                      (@HeckeWeil.Money.payLeaf 0 35491840 q17)))
                                                    let q126 := HeckeWeil.Money.scale 0 q17
                                                    let q127 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q126 + q101 + q124
                                                    let q128 := q94 + q127
                                                    have q129 := HeckeWeil.Money.payScale 3549184 10 q128 (q94 + (q102 + q124)) q17 (HeckeWeil.Money.payRight _ _ _ q94 _ q125)
                                                    have q130 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1)) _ (@HeckeWeil.Money.payRight 3549184 q12 _ q9 q11 (@HeckeWeil.Money.payLeaf 3549184 3549184 q11))
                                                    have q131 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q130)
                                                    have q132 := HeckeWeil.Money.payScale 3549184 1 q128
                                                      (q49 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1) + (q9 + HeckeWeil.Money.scale 7098368 q11)) + q127) q11 q131
                                                    let q135 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q24)
                                                    let q138 := HeckeWeil.Money.scale 1 q10
                                                    let q139 := HeckeWeil.Money.scale 100 q5
                                                    let q141 := HeckeWeil.Money.scale 100 q135
                                                    let q142 := HeckeWeil.Money.scale 100 q25 + q141
                                                    let q143 := q33 + q138 + q142
                                                    let q144 := q139 + q138
                                                    have q145 := HeckeWeil.Money.payScale 1 100 q143 (q144 + q142) q5 (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q33 q139 q138 q5
                                                      (@HeckeWeil.Money.payLeaf 0 100 q5)))
                                                    let q146 := q33 + HeckeWeil.Money.scale 2 q10
                                                    have q147 := HeckeWeil.Money.payScale 1 1 q143 (q146 + q142) q10 (@HeckeWeil.Money.payLeft 1 _ _ q142 q10 (@HeckeWeil.Money.payRight 1 q138 _ q33 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
                                                    have q149 := HeckeWeil.Money.payLeft _ _ _ q141 _ (HeckeWeil.Money.payLeaf 0 100 q25)
                                                    let q150 := HeckeWeil.Money.scale 0 q25
                                                    have q151 := HeckeWeil.Money.payRight _ _ _ q150 _ (HeckeWeil.Money.payLeaf 100 100 q135)
                                                    let q154 := q150 + q141
                                                    have q155 := HeckeWeil.Money.payLeft _ _ _ q154 _ (@HeckeWeil.Money.payRight 1 q138 _ q139 q10 (@HeckeWeil.Money.payLeaf 1 1 q10))
                                                    have q160 := fun (q133 : 0 < q25) (q134 : q135 ≤ q5) (q136 : q135 = q25) (q137 : q138 = q139) => have q148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q145 q147
                                                      (HeckeWeil.Money.flipEq _ _ q137) :); have q152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q146 _ q149) (HeckeWeil.Money.payRight _ _ _ q146 _ q151)
                                                      (HeckeWeil.Money.flipEq _ _ q136) :); have q153 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q146 _ q151) (@HeckeWeil.Money.payLeft 100 q146 _ _ q5
                                                      (@HeckeWeil.Money.payLeft 100 q33 q139 _ q5 (@HeckeWeil.Money.payLeaf 0 100 q5))) q134 :); have q159 := (fun (q140 : q10 < 0) => have q156 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q155
                                                      (HeckeWeil.Money.payZero 1 (q144 + q154)) q140 :); have q157 := (HeckeWeil.Money.stepTT _ _ _ q156 (@HeckeWeil.Money.payLt 99 _ _ _ _ q25 (@HeckeWeil.Money.payZero 100 _)
                                                      (@HeckeWeil.Money.payRight 100 q154 q142 q144 q25 q149) q133) :); have q158 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q148 q152)
                                                      (HeckeWeil.Money.stepLT _ _ _ q153 q157) :); (HeckeWeil.Money.crash _ q158 :) :); (HeckeWeil.Money.refuteLt _ _ q159 :)
                                                    have q161 := HeckeWeil.Money.DB.rpPos _ q24 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                    have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                      (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q24 q24 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q24)))
                                                    have q163 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q162
                                                    have q164 := HeckeWeil.Money.Translate.yes _ _ q163 (Param.r_eq u.base)
                                                    have q165 := HeckeWeil.Money.DB.logPosLe _ _ q161 (HeckeWeil.Money.flipEq _ _ q164)
                                                    have q166 := HeckeWeil.Money.NormLemma.ticomm q24 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q167 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                    have q168 := HeckeWeil.Money.protectCut _ q160 (HeckeWeil.Money.DB.mulPP _ _ q113 q120) q165 (HeckeWeil.Money.DB.rpLog _ _ _ q166 q167) (HeckeWeil.Money.DB.mulScale 99 0 q5)
                                                    have q169 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 9 q168)
                                                    have q170 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                    have q171 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q126 _ q170)
                                                    have q172 := HeckeWeil.Money.payRight _ _ _ q94 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q171)
                                                    have q173 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1)) _ (@HeckeWeil.Money.payLeft 3549184 q9 _ q12 q8 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 3549184 q8))
                                                    let q174 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q126
                                                    let q175 := q174 + q101
                                                    let q176 := q175 + q124
                                                    have q177 := HeckeWeil.Money.payLeft _ _ _ q176 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q173)
                                                    have q188 := fun (q178 : q138 = q139) (q179 : q135 = q25) (q180 : q135 ≤ q5) (q181 : 0 < q25) => have q183 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                      (HeckeWeil.Money.payRight _ _ _ q146 _ q151) (@HeckeWeil.Money.payLeft 100 q146 _ q154 q5 (@HeckeWeil.Money.payLeft 100 q33 q139 _ q5 (@HeckeWeil.Money.payLeaf 0 100 q5))) q180 :);
                                                      have q187 := (fun (q182 : q10 ≤ 0) => have q184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q144 _ q142 q10 (@HeckeWeil.Money.payRight 1 q138 _ q139 q10
                                                      (@HeckeWeil.Money.payLeaf 1 1 q10))) (@HeckeWeil.Money.payZero 1 _) q182 :); have q185 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q25
                                                      (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 q154 q142 _ q25 q149) q181) q184 :); have q186 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                                                      (@HeckeWeil.Money.payLe 1 _ q143 _ q139 q138 q145 q147 (@HeckeWeil.Money.flipEq q138 q139 q178)) (@HeckeWeil.Money.payLe 100 _ _ _ q25 q135 (HeckeWeil.Money.payRight _ _ _ q146 _ q149)
                                                      (HeckeWeil.Money.payRight _ _ _ q146 _ q151) (@HeckeWeil.Money.flipEq q135 q25 q179))) (HeckeWeil.Money.stepLT _ _ _ q183 q185) :); (HeckeWeil.Money.crash _ q186 :) :);
                                                      (HeckeWeil.Money.refuteLe _ _ q187 :)
                                                    have q189 := HeckeWeil.Money.protectCut _ q188 (HeckeWeil.Money.DB.mulScale 99 0 q5) (HeckeWeil.Money.DB.rpLog _ _ _ q166 q167) q165 (HeckeWeil.Money.DB.mulPP _ _ q113 q120)
                                                    have q190 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q189)
                                                    have q191 := HeckeWeil.Money.payLe _ _ _ _ _ _ q131 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q172 q177) q190
                                                    have q192 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q132 q169) q191
                                                    have q193 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q82 q91) (HeckeWeil.Money.stepLL _ _ _ q122 q192)
                                                    have q194 := HeckeWeil.Money.payLeaf 7098368 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q195 := HeckeWeil.Money.payLeft _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1)) _ q194
                                                    let q196 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808255453184 q8 + q12
                                                    have q197 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q195)
                                                    let q198 := HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1) + q196
                                                    let q199 := q49 + q198 + q176
                                                    have q200 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 10000 q199
                                                      (q49 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1) + q196) + q176) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q176 _ q197)
                                                    have q201 := HeckeWeil.Money.payLeft _ _ _ q198 _
                                                      (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 q48 _ q7 _
                                                      (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 _ _ q33 _
                                                      (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 _)))
                                                    let q202 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q33
                                                    let q203 := q202 + q7 + q198
                                                    have q204 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 6932 q199
                                                      (q203 + q176) 1 (HeckeWeil.Money.payLeft _ _ _ q176 _ q201)
                                                    have q205 := HeckeWeil.Money.payLt _ _ _ _ _ _ q200 q204 HeckeWeil.Money.LogConst.upper
                                                    have q206 := HeckeWeil.Money.payRight _ _ _ q203 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q124 q175 _
                                                      (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ _ _ (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ _ _ q56)))
                                                    have q207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q123 _ q95)
                                                    have q208 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q175 _ q207)
                                                    have q209 := HeckeWeil.Money.payLe _ _ _ _ _ _ q206 q208 (@HeckeWeil.Money.DB.logPosLe _ q24 (@Real.exp_pos _) q119)
                                                    let q210 := q123 + q29 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                    have q211 := HeckeWeil.Money.payLeft _ _ _ q210 _ (@HeckeWeil.Money.payRight 35491840 _ q101 q174 _ (@HeckeWeil.Money.payLeft 35491840 q21 q44 _ _
                                                      (@HeckeWeil.Money.payLeaf 35491840 35491840 _)))
                                                    have q212 := HeckeWeil.Money.payLeft _ _ _ q198 _ (@HeckeWeil.Money.payRight 35491840 q7 _ q202 _ (@HeckeWeil.Money.payLeft 35491840 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 35491840 35491840 _)))
                                                    have q213 := HeckeWeil.Money.payLeft _ _ _
                                                      (q174 + (q21 + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q210) _ q212
                                                    have q214 := HeckeWeil.Money.stepTL _ _ _ q161 (HeckeWeil.Money.flipEq _ _ q164)
                                                    have q215 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                                      (@HeckeWeil.Money.NormLemma.tr _ _ q20 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                      (@HeckeWeil.Money.NormLemma.rpnat q4 99))
                                                    have q216 := HeckeWeil.Money.Translate.r_le _ _ _ _ q215 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                    have q217 := HeckeWeil.Money.Translate.yes _ _ q216 (@And.left _ _ (@ParamV.P_bounds u))
                                                    have q218 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q214) q217
                                                    have q219 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q203 _ q211) q213 q218
                                                    have q220 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    have q221 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payRight _ _ _ q21 _ q220)
                                                    let q222 := HeckeWeil.Money.scale 70983680 (Real.log (ParamV.P u)) + HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                    let q223 := q202 + q222
                                                    have q224 := HeckeWeil.Money.payRight _ _ _ (q223 + q198) _ (HeckeWeil.Money.payLeft _ _ _ q210 _ q221)
                                                    have q225 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                      (Real.log 1)
                                                    have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q225
                                                    have q227 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q226)
                                                    let q228 := q174 + (q21 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                    have q229 := HeckeWeil.Money.payLeft _ _ _ (q228 + q210) _ q227
                                                    have q230 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q239 := fun (q231 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q232 : HeckeWeil.Money.scale 10000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q234 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                                      (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q231 :); have q235 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
                                                      (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q232 :); have q238 := (fun (q233 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q236 := (HeckeWeil.Money.stepTL _ _ _ q235
                                                      (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q233) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q234 q236) :) :); (HeckeWeil.Money.refuteLe _ _ q238 :)
                                                    have q240 := HeckeWeil.Money.protectCut _ q239 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                    have q241 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q230 _ _ _ (HeckeWeil.Money.Bridge.right 1) q113 q240
                                                    have q242 := HeckeWeil.Money.stepLT _ _ _ q219 (HeckeWeil.Money.payLt _ _ _ _ _ _ q224 q229 q241)
                                                    have q243 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q205 q209) q242
                                                    have q244 := HeckeWeil.Money.payRight _ _ _ (q223 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1) + q196)) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q210 q228 q26
                                                      (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 q30 _ _ q26
                                                      (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 q27 q123 q29 q26 q99)))
                                                    have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ q12 q8
                                                      (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808255453184 1207724732157924059508793742703112827808248354816 q8))
                                                    let q246 := q30 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                    let q247 := q228 + q246
                                                    have q248 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q245)
                                                    have q252 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q135) _ (HeckeWeil.Money.payLeaf 0 1 q25)
                                                    have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q252
                                                    have q254 := HeckeWeil.Money.payRight _ _ _ q150 _ (HeckeWeil.Money.payLeaf 1 1 q135)
                                                    have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q254
                                                    have q260 := fun (q249 : q135 = q25) (q250 : q135 ≤ q5) => have q256 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q253 q255 (HeckeWeil.Money.flipEq _ _ q249) :); have q259 := (fun
                                                      (q251 : q5 < q25) => have q257 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q135 q5 q255 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q250)
                                                      (@HeckeWeil.Money.payLt 0 _ _ _ q5 q25 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q253 q251) :); (HeckeWeil.Money.crash _
                                                      (HeckeWeil.Money.stepLT _ _ _ q256 q257) :) :); (HeckeWeil.Money.refuteLt _ _ q259 :)
                                                    have q261 := HeckeWeil.Money.protectCut _ q260 (HeckeWeil.Money.DB.rpLog _ _ _ q166 q167) q165
                                                    have q262 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q25) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q113 q120) q261
                                                    have q263 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808251904000 q9 _ q12 q8
                                                      (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 q8))
                                                    let q264 := q34 + q222
                                                    have q265 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payRight _ _ _ q264 _ q263)
                                                    have q266 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 1
                                                    have q267 := HeckeWeil.Money.payLeft _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q266)
                                                    let q268 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q8 + q12
                                                    let q269 := HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1) + q268
                                                    have q270 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q269 _ q267)
                                                    have q271 := HeckeWeil.Money.payLeaf 7098368 154588765716214279617125599065998441959456243712000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q272 := HeckeWeil.Money.payLeft _ _ _
                                                      (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1)) _ q271
                                                    have q273 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q272)
                                                    let q274 := q223 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1) + q268) + q247
                                                    have q275 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808251904000 128 q274 (q223 + q269 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      (HeckeWeil.Money.payLeft _ _ _ q247 _ q273)
                                                    have q276 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q265 q270) (HeckeWeil.Money.payNeg _ _ _ _ q275)
                                                    let q277 := HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1) + q13
                                                    have q278 := HeckeWeil.Money.payScale 3549184000 340282366920938463463374607431768211456 (q264 + q277 + q247) q274 (q8 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) q276
                                                    have q283 := fun (q279 : 0 < q10) => have q282 := (fun (q280 : q5 ≤ 0) => have q281 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q5) q280 :);
                                                      (HeckeWeil.Money.absurdLe _ _ q281 q279 :) :); (HeckeWeil.Money.refuteLe _ _ q282 :)
                                                    have q284 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q5) 128 (HeckeWeil.Money.protectCut _ q283 q189)
                                                    have q285 := HeckeWeil.Money.payLe _ _ _ _ _ _ q278 (@HeckeWeil.Money.payLeft 3549184000 _ _ q247 q5 (@HeckeWeil.Money.payLeft 3549184000 q264 _ q277 q5
                                                      (@HeckeWeil.Money.payLeft 3549184000 q34 q36 q222 q5 q6))) q284
                                                    have q286 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q248 q262) q285
                                                    have q287 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1)
                                                    have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q287
                                                    let q289 := q36 + q222
                                                    have q290 := HeckeWeil.Money.payRight _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q288)
                                                    have q291 := HeckeWeil.Money.payLeaf 154588765716214279617125599065998441959456250810368 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q292 := HeckeWeil.Money.payLeft _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1)) _ q291
                                                    have q293 := HeckeWeil.Money.payRight _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q292)
                                                    let q294 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1) + q13
                                                    let q295 := q289 + q294
                                                    have q296 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1
                                                      (q289 + (HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1) + q13) + q247) (q295 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q247 _ q293)
                                                    have q297 := HeckeWeil.Money.payLeft _ _ _ q246 _
                                                      (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ q22 q174 _
                                                      (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ _ q21 _
                                                      (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _)))
                                                    have q298 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q296 (HeckeWeil.Money.payRight _ _ _ q295 _ q297)
                                                    have q304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                    have q308 := fun (q299 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q300 : HeckeWeil.Money.scale 10000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q302 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                                      (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q299 :); have q303 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                      (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 0 13385692 _))) q300 :); have q307 := (fun (q301 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                      have q305 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q304 q301 :); have q306 := (HeckeWeil.Money.stepTT _ _ _ q302 (HeckeWeil.Money.stepTL _ _ _ q303 q305) :);
                                                      (HeckeWeil.Money.crash _ q306 :) :); (HeckeWeil.Money.refuteLe _ _ q307 :)
                                                    have q309 := HeckeWeil.Money.protectCut _ q308 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                    have q310 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                      (HeckeWeil.Money.Bridge.dyadic _ _ _ q230 1) HeckeWeil.Money.DB.onePos q309
                                                    have q311 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q290) q298 q310
                                                    have q312 := HeckeWeil.Money.payLeaf 35491840 35491840 (Real.log (ParamV.P u))
                                                    have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q312
                                                    have q314 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q313)
                                                    let q315 := q174 + q22 + q246
                                                    have q316 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597 35491840
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q317 := HeckeWeil.Money.payLeft _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1)) _ q316
                                                    have q318 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q317)
                                                    let q319 := q37 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1) + q13)
                                                    have q320 := HeckeWeil.Money.payScale 35491840 1 (q37 + q294 + q315) (q319 + q315) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q315 _ q318)
                                                    have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 35491840 q17)
                                                    have q322 := HeckeWeil.Money.payLeft _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q321)
                                                    have q323 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q320 (HeckeWeil.Money.payRight _ _ _ q319 _ q322)
                                                    have q324 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q214) q217
                                                    let q326 := q10⁻¹
                                                    let q327 := HeckeWeil.Money.NormLemma.qp 9 0 * q326
                                                    let q329 := t + q327
                                                    let q332 := -q16
                                                    let q339 := HeckeWeil.Money.scale 2 q16
                                                    have q340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 t) _ (HeckeWeil.Money.payLeaf 0 20 q326)
                                                    let q341 := HeckeWeil.Money.scale 2 (ParamV.P u) + HeckeWeil.Money.scale 2 q2
                                                    let q342 := HeckeWeil.Money.scale 2 q327
                                                    let q343 := HeckeWeil.Money.scale 2 q329
                                                    let q344 := q342 + q343
                                                    let q345 := HeckeWeil.Money.scale 2 q332
                                                    let q346 := HeckeWeil.Money.scale 1 q20
                                                    let q347 := q345 + q346
                                                    let q348 := q339 + q347
                                                    let q349 := q344 + q348
                                                    have q350 := HeckeWeil.Money.payLeft _ _ _ q349 _ (HeckeWeil.Money.payRight _ _ _ q341 _ q340)
                                                    let q351 := HeckeWeil.Money.scale 0 q326
                                                    let q352 := HeckeWeil.Money.scale 2 t + q351
                                                    let q353 := q341 + q352
                                                    let q354 := q353 + q349
                                                    let q355 := HeckeWeil.Money.scale 2 t + HeckeWeil.Money.scale 20 q326
                                                    have q356 := HeckeWeil.Money.payScale 2 10 q354 (q341 + q355 + q349) q326 q350
                                                    have q357 := HeckeWeil.Money.payRight _ _ _ q353 _ (@HeckeWeil.Money.payLeft 2 q344 _ q348 q327 (@HeckeWeil.Money.payLeft 2 q342 _ q343 q327 (@HeckeWeil.Money.payLeaf 2 2 q327)))
                                                    have q358 := HeckeWeil.Money.payScale 2 1 q354 (q353 + (HeckeWeil.Money.scale 4 q327 + q343 + q348)) q327 q357
                                                    have q360 := HeckeWeil.Money.payLeft _ _ _ q349 _ (@HeckeWeil.Money.payRight 2 _ q352 q341 t (@HeckeWeil.Money.payLeft 2 _ _ q351 t (@HeckeWeil.Money.payLeaf 0 2 t)))
                                                    let q361 := HeckeWeil.Money.scale 0 t + q351
                                                    have q362 := HeckeWeil.Money.payRight _ _ _ (q341 + q361) _ (@HeckeWeil.Money.payLeft 2 q344 _ q348 q329 (@HeckeWeil.Money.payRight 2 q343 _ q342 q329 (@HeckeWeil.Money.payLeaf 2 2 q329)))
                                                    let q364 := q342 + HeckeWeil.Money.scale 4 q329
                                                    let q365 := q364 + q348
                                                    have q366 := HeckeWeil.Money.payLeft _ _ _ q365 _ (@HeckeWeil.Money.payLeft 2 _ q341 q361 q2 (@HeckeWeil.Money.payRight 2 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 2 q2)))
                                                    have q367 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q2) _ (HeckeWeil.Money.payLeaf 0 2 (ParamV.P u))
                                                    have q368 := HeckeWeil.Money.payLeft _ _ _ q365 _ (HeckeWeil.Money.payLeft _ _ _ q361 _ q367)
                                                    let q370 := HeckeWeil.Money.scale 0 (ParamV.P u) + HeckeWeil.Money.scale 0 q2 + q361
                                                    have q371 := HeckeWeil.Money.payRight _ _ _ q370 _ (@HeckeWeil.Money.payRight 2 q348 _ q364 q16 (@HeckeWeil.Money.payLeft 2 q339 _ q347 q16 (@HeckeWeil.Money.payLeaf 2 2 q16)))
                                                    have q372 := HeckeWeil.Money.payLeft _ _ _ q346 _ (HeckeWeil.Money.payLeaf 2 2 q332)
                                                    let q373 := HeckeWeil.Money.scale 4 q16
                                                    have q374 := HeckeWeil.Money.payRight _ _ _ q364 _ (HeckeWeil.Money.payRight _ _ _ q373 _ q372)
                                                    let q376 := q373 + (HeckeWeil.Money.scale 4 q332 + q346)
                                                    have q377 := HeckeWeil.Money.payLeft _ _ _ q376 _ (@HeckeWeil.Money.payRight 2 q343 _ q342 q329 (@HeckeWeil.Money.payLeaf 2 2 q329))
                                                    have q378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (ParamV.P u)) _ (HeckeWeil.Money.payLeaf 0 2 q2)
                                                    have q379 := HeckeWeil.Money.payLeft _ _ _ (q344 + q376) _ (HeckeWeil.Money.payLeft _ _ _ q361 _ q378)
                                                    have q383 := HeckeWeil.Money.payLeft _ _ _ q351 _ (HeckeWeil.Money.payLeaf 0 2 t)
                                                    let q384 := HeckeWeil.Money.scale 0 (ParamV.P u) + HeckeWeil.Money.scale 2 q2
                                                    let q385 := q344 + (q373 + q347)
                                                    have q386 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q384 _ q383)
                                                    have q388 := HeckeWeil.Money.payRight _ _ _ q344 _ (@HeckeWeil.Money.payRight 1 _ q347 q373 q20 (@HeckeWeil.Money.payRight 1 _ q346 q345 q20 (@HeckeWeil.Money.payLeaf 0 1 q20)))
                                                    have q389 := HeckeWeil.Money.payRight _ _ _ (q384 + q352) _ q388
                                                    have q390 := HeckeWeil.Money.payLeft _ _ _ (q344 + (q373 + (q345 + HeckeWeil.Money.scale 0 q20))) _ (@HeckeWeil.Money.payLeft 1 q384 _ q352 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                    let q392 := HeckeWeil.Money.scale 1 (ParamV.P u) + HeckeWeil.Money.scale 2 q2 + q355
                                                    have q393 := HeckeWeil.Money.payRight _ _ _ q392 _ (@HeckeWeil.Money.payRight 2 q348 _ q344 q16 (@HeckeWeil.Money.payLeft 2 q339 q373 q347 q16 (@HeckeWeil.Money.payLeaf 2 2 q16)))
                                                    have q394 := HeckeWeil.Money.payScale 1 2 (q392 + q349) (q392 + q385) q16 q393
                                                    have q395 := HeckeWeil.Money.payLeft _ _ _ q349 _ (@HeckeWeil.Money.payLeft 1 _ q341 q355 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                    have q400 := fun (q325 : HeckeWeil.Money.scale 1 q327 = HeckeWeil.Money.scale 10 q326) (q328 : q329 = q329) (q330 : q2 = q2) (q331 : q332 = q332) (q333 : q329 < q2) (q334 : q332 ≤ t)
                                                      (q335 : q20 ≤ ParamV.P u) (q336 : 0 < q20) (q337 : 0 < q326) => have q359 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q356 q358 (@HeckeWeil.Money.flipEq _ _ q325) :);
                                                      have q363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q360 q357) q362 (HeckeWeil.Money.flipEq _ _ q328) :);
                                                      have q369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q366 (HeckeWeil.Money.payNeg _ _ _ _ q368) (HeckeWeil.Money.weakenEq _ _ q330) :); have q375 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                      (HeckeWeil.Money.payNeg _ _ _ _ q371) (HeckeWeil.Money.payRight _ _ _ q370 _ q374) (HeckeWeil.Money.flipEq _ _ q331) :); have q380 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                      (HeckeWeil.Money.payRight _ _ _ q370 _ q377) q379 q333 :); have q381 := (HeckeWeil.Money.stepLT _ _ _ q369 (HeckeWeil.Money.stepLT _ _ _ q375 q380) :);
                                                      have q382 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q359 q363) q381 :); have q387 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q332
                                                      (@HeckeWeil.Money.payRight 2 _ q376 q344 q332 (HeckeWeil.Money.payRight _ _ _ q373 _ q372))) q386 q334 :); have q391 := (HeckeWeil.Money.stepLL _ _ _ q387
                                                      (HeckeWeil.Money.payLe _ _ _ _ _ _ q389 q390 q335) :); have q399 := (fun (q338 : q339 < ParamV.P u) => have q396 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 19 _ _ _ _ q326
                                                      (@HeckeWeil.Money.payZero 20 _) (@HeckeWeil.Money.payLeft 20 _ _ q385 q326 (@HeckeWeil.Money.payRight 20 q352 q355 _ q326 q340)) q337)
                                                      (HeckeWeil.Money.payLt _ _ _ _ _ _ q394 q395 q338) :); have q397 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q20 (@HeckeWeil.Money.payZero 1 _)
                                                      (@HeckeWeil.Money.payRight 1 _ q385 _ q20 q388) q336) q396 :); have q398 := (HeckeWeil.Money.stepTT _ _ _ q382 (HeckeWeil.Money.stepLT _ _ _ q391 q397) :);
                                                      (HeckeWeil.Money.crash _ q398 :) :); (HeckeWeil.Money.refuteLt _ _ q399 :)
                                                    have q401 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                                      (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _))
                                                    have q402 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q401
                                                    have q403 := HeckeWeil.Money.NormLemma.tr _ (10 * (q5 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (ParamV.L u)) q402
                                                    have q404 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q403
                                                    have q405 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q404
                                                    have q407 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                                    have q408 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                    have q409 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                    have q410 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                    have q411 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q409 q410
                                                    have q412 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q408 q411)
                                                    have q413 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q412) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                    have q414 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q413
                                                    have q415 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                    have q416 := HeckeWeil.Money.NormLemma.tr _ _ _ q407 (HeckeWeil.Money.NormLemma.tr _ _ _ q414 q415)
                                                    have q417 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q416
                                                    have q418 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                                      (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _)) q417
                                                    have q419 := HeckeWeil.Money.Translate.r_le (-scope u.base) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q418) (HeckeWeil.Money.NormLemma.rr t)
                                                    have q420 := HeckeWeil.Money.Translate.yes _ _ q419 (And.left ht)
                                                    have q421 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q10) q189
                                                    have q425 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q69
                                                    have q426 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q425)
                                                    let q427 := q319 + q32
                                                    have q428 := HeckeWeil.Money.payScale 1733 4096 q427 (q319 + (q23 + q246)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q319 _ q426)
                                                    have q429 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437 16482563
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q430 := HeckeWeil.Money.payLeft _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1)) _ q429
                                                    have q431 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q430)
                                                    have q432 := HeckeWeil.Money.payScale 1733 9511 q427 q38 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q32 _ q431)
                                                    have q433 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
                                                    have q437 := fun (q1 : ¬q2 ≤ t + 10 / ParamV.L u) => have q406 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q405 q1) :);
                                                      have q422 := (HeckeWeil.Money.protectCut _ q400 (HeckeWeil.Money.DB.mulScale 9 0 q326) (HeckeWeil.Money.NormLemma.rr q329) (HeckeWeil.Money.NormLemma.rr q2)
                                                      (HeckeWeil.Money.NormLemma.rr q332) q406 q420 q217 (HeckeWeil.Money.DB.evenPos _ 100 q214) q421 :); have q423 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right
                                                      (ParamV.P u)) _ q339 _ (@HeckeWeil.Money.Bridge.dyadic _ q16 q17 (@HeckeWeil.Money.Bridge.right q16) 1) q324 q422 :); have q424 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                      (HeckeWeil.Money.payLeft _ _ _ q315 _ q314) q323 q423 :); have q434 := (HeckeWeil.Money.stepLL _ _ _ q424 (HeckeWeil.Money.payLe _ _ _ _ _ _ q428 q432 q433) :);
                                                      have q435 := (HeckeWeil.Money.stepLT _ _ _ q286 (HeckeWeil.Money.stepTL _ _ _ q311 q434) :); have q436 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q65 q193)
                                                      (HeckeWeil.Money.stepTT _ _ _ q243 q435) :); (HeckeWeil.Money.crash _ q436 :)
                                                    exact Classical.byContradiction q437), by (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                               let q3 : ℝ := Nat.cast (Param.r u.base)
                                                                                               let q4 := Real.log q3
                                                                                               have q5 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                                               have q15 := fun (q6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                 (q7 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                 have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q6 :); have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                                                                                                 (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q7 :);
                                                                                                 have q14 := (fun (q8 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                                                                 have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q11 q8 :); have q13 := (HeckeWeil.Money.stepTT _ _ _ q9
                                                                                                 (HeckeWeil.Money.stepTT _ _ _ q10 q12) :); (HeckeWeil.Money.crash _ q13 :) :); (HeckeWeil.Money.refuteLt _ _ q14 :)
                                                                                               have q16 := HeckeWeil.Money.protectCut _ q15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                               have q17 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2) HeckeWeil.Money.DB.onePos q16
                                                                                               have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                               have q19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q18
                                                                                               have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ q19 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                                               have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q20
                                                                                               let q22 : ℝ := Nat.cast u.base.t
                                                                                               have q23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q21) (HeckeWeil.Money.NormLemma.rr q22)
                                                                                               have q24 := HeckeWeil.Money.Translate.yes _ _ q23 (Param.t_big u.base)
                                                                                               have q25 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q24
                                                                                               let q27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q22)
                                                                                               let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q22
                                                                                               have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q27) _ (HeckeWeil.Money.payLeaf 0 1 q28)
                                                                                               have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q31
                                                                                               have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q28) _ (HeckeWeil.Money.payLeaf 1 1 q27)
                                                                                               have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q33
                                                                                               have q39 := fun (q26 : q27 = q28) (q29 : q27 ≤ q4) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q26) :);
                                                                                                 have q38 := (fun (q30 : q4 < q28) => have q36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q27 q4 q34
                                                                                                 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q4 q28
                                                                                                 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q32 q30) :); (HeckeWeil.Money.crash _
                                                                                                 (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :); (HeckeWeil.Money.refuteLt _ _ q38 :)
                                                                                               have q40 := HeckeWeil.Money.NormLemma.ticomm q22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                               have q42 := HeckeWeil.Money.DB.rpPos _ q22 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                               have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                 (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q22 q22 (@HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                                                 (HeckeWeil.Money.NormLemma.rr q22)))
                                                                                               have q44 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q43
                                                                                               have q45 := HeckeWeil.Money.Translate.yes _ _ q44 (Param.r_eq u.base)
                                                                                               have q46 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
                                                                                               have q47 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q46
                                                                                               have q48 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q4)
                                                                                                 (HeckeWeil.Money.DB.mulPP _ _ q17 q25) q47
                                                                                               let q50 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                                                                               have q54 := fun (q49 : q50 ≤ 0) => have q53 := (fun (q51 : 0 < q4) => have q52 := (HeckeWeil.Money.DB.Same.pos
                                                                                                 (HeckeWeil.Money.DB.scaleSame 99 0 q4) q51 :); (HeckeWeil.Money.absurdLt _ _ q52 q49 :) :); (HeckeWeil.Money.refuteLt _ _ q53 :)
                                                                                               let q56 := q50⁻¹
                                                                                               have q60 := fun (q55 : q56 ≤ 0) => have q59 := (fun (q57 : 0 < q50) => have q58 := (HeckeWeil.Money.DB.Same.pos
                                                                                                 (HeckeWeil.Money.DB.invSame q50) q57 :); (HeckeWeil.Money.absurdLt _ _ q58 q55 :) :); (HeckeWeil.Money.refuteLt _ _ q59 :)
                                                                                               let q62 := HeckeWeil.Money.scale 1 q50
                                                                                               let q63 := HeckeWeil.Money.scale 100 q4
                                                                                               let q65 := Real.log q4
                                                                                               let q66 := q65 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               let q67 := Real.log q28
                                                                                               let q68 := Real.log q22
                                                                                               let q69 := HeckeWeil.Money.NormLemma.qp 9 0 * q56
                                                                                               let q70 := Real.log q69
                                                                                               let q71 := Real.log q56
                                                                                               let q72 := Real.log q50
                                                                                               let q73 := Real.log (q3 ^ 100)
                                                                                               let q74 := Real.log (ParamV.P u)
                                                                                               let q75 := -q72
                                                                                               let q76 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q70
                                                                                               let q78 := t + q69
                                                                                               let q79 := q50 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                                                               let q80 := HeckeWeil.Money.scale 2 q69
                                                                                               let q81 := HeckeWeil.Money.scale 2 q79
                                                                                               have q107 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 3549184000 q4)
                                                                                               let q108 := HeckeWeil.Money.scale 35491840 q74 + HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                               let q109 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 q65
                                                                                               let q110 := HeckeWeil.Money.scale 3549184 q72
                                                                                               let q111 := q109 + q110
                                                                                               let q112 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1) + q111
                                                                                               have q113 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q108 _ q107)
                                                                                               let q114 := Real.log q79
                                                                                               let q115 := HeckeWeil.Money.scale 35491840 q114
                                                                                               let q116 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 q67
                                                                                               let q117 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q116
                                                                                               let q118 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q115 + q117
                                                                                               let q119 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 q68
                                                                                               let q120 := q119 + HeckeWeil.Money.scale 35491840 q73
                                                                                               let q121 := q118 + (q120 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               let q122 := HeckeWeil.Money.scale 0 q4
                                                                                               let q123 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + q122
                                                                                               let q124 := q123 + q108 + q112
                                                                                               let q125 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + HeckeWeil.Money.scale 3549184000 q4
                                                                                               let q126 := q125 + q108
                                                                                               let q127 := q126 + q112 + q121
                                                                                               have q128 := HeckeWeil.Money.payScale 35491840 100 (q124 + q121) q127 q4 (HeckeWeil.Money.payLeft _ _ _ q121 _ q113)
                                                                                               have q129 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (@HeckeWeil.Money.payRight 35491840 _ _ q119 q73 (@HeckeWeil.Money.payLeaf 35491840 35491840 q73))
                                                                                               have q130 := HeckeWeil.Money.payRight _ _ _ q124 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q129)
                                                                                               have q132 := HeckeWeil.Money.payLeft _ _ _ q112 _
                                                                                                 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q123 q108 _
                                                                                                 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q122 _
                                                                                                 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                                                               let q133 := HeckeWeil.Money.scale 70983680 q73
                                                                                               let q134 := q119 + q133
                                                                                               let q135 := q118 + (q134 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               let q136 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 1 + q122
                                                                                               let q137 := q136 + q108
                                                                                               let q138 := q137 + q112
                                                                                               let q139 := q138 + q135
                                                                                               have q140 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q139
                                                                                                 (q124 + q135) 1 (HeckeWeil.Money.payLeft _ _ _ q135 _ q132)
                                                                                               have q141 := HeckeWeil.Money.payLeft _ _ _ q112 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 q108 _ q136 _
                                                                                                 (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 _)))
                                                                                               have q142 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 1 q139
                                                                                                 (q136 + (HeckeWeil.Money.scale 35491840 q74 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q112 + q135)
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q135 _ q141)
                                                                                               have q144 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816
                                                                                                 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                               have q145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q144
                                                                                               have q146 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q145)
                                                                                               have q148 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1207724732157924059508793742703112827808244805632
                                                                                                 (Real.log 1)
                                                                                               have q149 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q148
                                                                                               have q150 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q149)
                                                                                               let q151 := q134 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q152 := HeckeWeil.Money.payLeft _ _ _ (q118 + q151) _ q150
                                                                                               have q155 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               have q156 := HeckeWeil.Money.payLeft _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q155)
                                                                                               let q157 := q137 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                                                                 (Real.log 1) + q111)
                                                                                               have q158 := HeckeWeil.Money.payRight _ _ _ q157 _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q156)
                                                                                               have q159 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                               have q160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q159
                                                                                               have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q160
                                                                                               let q162 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q115 + q117
                                                                                               have q163 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q161)
                                                                                               let q164 := q134 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               let q165 := q162 + q164
                                                                                               let q166 := q157 + q165
                                                                                               have q167 := HeckeWeil.Money.payScale 3549184 2 (q157 + (q162 + q151)) q166 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q157 _ q163)
                                                                                               have q168 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                               have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q168
                                                                                               have q170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q169
                                                                                               have q171 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q170)
                                                                                               have q172 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q167 (HeckeWeil.Money.payRight _ _ _ q157 _ q171)
                                                                                               have q174 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q175 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                                                                 (Real.log 1)) _ q174
                                                                                               have q176 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q175)
                                                                                               have q177 := HeckeWeil.Money.payScale 3549184 2 q166
                                                                                                 (q137 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                                                                 (Real.log 1) + q111) + q165) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q165 _ q176)
                                                                                               have q178 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861 3549184
                                                                                                 (Real.log 1)
                                                                                               have q179 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q178
                                                                                               have q180 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q179)
                                                                                               have q181 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q177 (HeckeWeil.Money.payLeft _ _ _ q165 _ q180)
                                                                                               have q183 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1)) _ (@HeckeWeil.Money.payRight 3549184 _ q110 q109 q72 (@HeckeWeil.Money.payLeaf 0 3549184 q72))
                                                                                               have q184 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q183)
                                                                                               have q185 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 3549184 q65
                                                                                               let q186 := HeckeWeil.Money.scale 0 q72
                                                                                               have q187 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q185)
                                                                                               let q188 := q118 + q164
                                                                                               have q189 := HeckeWeil.Money.payLeft _ _ _ q188 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q187)
                                                                                               have q190 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3549184 q165 _ _ _
                                                                                                 (@HeckeWeil.Money.payLeft 3549184 q162 q118 q164 _ q156)) q189
                                                                                               have q195 := fun (q191 : 0 < q56) => have q194 := (fun (q192 : q50 ≤ 0) => have q193 := (HeckeWeil.Money.DB.Same.np
                                                                                                 (HeckeWeil.Money.DB.invSame q50) q192 :); (HeckeWeil.Money.absurdLe _ _ q193 q191 :) :); (HeckeWeil.Money.refuteLe _ _ q194 :)
                                                                                               have q198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 35491840 q114)
                                                                                               have q199 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q198)
                                                                                               let q200 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808255453184 q65
                                                                                               let q201 := q137 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1) + (q200 + q186))
                                                                                               let q202 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 0 q114
                                                                                               let q203 := q202 + q117
                                                                                               let q204 := q203 + q164
                                                                                               let q205 := q201 + q204
                                                                                               have q206 := HeckeWeil.Money.payScale 3549184 10 q205 (q201 + q188) q114 (HeckeWeil.Money.payRight _ _ _ q201 _ q199)
                                                                                               have q207 := HeckeWeil.Money.payRight _ _ _ q200 _ (HeckeWeil.Money.payLeaf 0 3549184 q72)
                                                                                               have q208 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1)) _ q207
                                                                                               have q209 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q208)
                                                                                               let q210 := q200 + q110
                                                                                               let q211 := q137 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1) + q210)
                                                                                               have q212 := HeckeWeil.Money.payScale 3549184 1 q205 (q211 + q204) q72 q209
                                                                                               let q214 := HeckeWeil.Money.scale 0 q68 + q133 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q215 := HeckeWeil.Money.payLeft _ _ _ q214 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q117 q202 _
                                                                                                 (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ q116 _
                                                                                                 (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 1207724732157924059508793742703112827808248354816 _)))
                                                                                               have q216 := HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827808248354816 q68
                                                                                               have q217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q133 _ q216)
                                                                                               have q218 := HeckeWeil.Money.payRight _ _ _ q211 _ (HeckeWeil.Money.payRight _ _ _ q203 _ q217)
                                                                                               have q219 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q211 _ q215) q218
                                                                                               have q220 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 q67
                                                                                               have q221 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q220
                                                                                               have q222 := HeckeWeil.Money.payLeft _ _ _ q214 _ (HeckeWeil.Money.payRight _ _ _ q202 _ q221)
                                                                                               have q228 := HeckeWeil.Money.payLeaf 7098368 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q229 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1)) _ q228
                                                                                               have q230 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q210 _ q229)
                                                                                               let q231 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q67
                                                                                               let q232 := q202 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q231)
                                                                                               let q233 := q232 + q214
                                                                                               let q234 := HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1) + q210
                                                                                               let q235 := q137 + q234 + q233
                                                                                               have q236 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 10000 q235
                                                                                                 (q211 + q233) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q233 _ q230)
                                                                                               have q237 := HeckeWeil.Money.payLeft _ _ _ q234 _
                                                                                                 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 q136 _ q108 _
                                                                                                 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 _ _ q122 _
                                                                                                 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 _)))
                                                                                               let q238 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q122
                                                                                               let q239 := q238 + q108 + q234
                                                                                               have q240 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 6932 q235
                                                                                                 (q239 + q233) 1 (HeckeWeil.Money.payLeft _ _ _ q233 _ q237)
                                                                                               have q241 := HeckeWeil.Money.payRight _ _ _ q239 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q214 q232 _
                                                                                                 (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ _ _ q144)))
                                                                                               have q244 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (@HeckeWeil.Money.payRight 35491840 _ q133 q119 q73 (@HeckeWeil.Money.payLeaf 35491840 35491840 q73))
                                                                                               have q245 := HeckeWeil.Money.payRight _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q244)
                                                                                               have q246 := HeckeWeil.Money.payLeft _ _ _ q234 _ (@HeckeWeil.Money.payRight 35491840 q108 _ q238 q74
                                                                                                 (@HeckeWeil.Money.payLeft 35491840 _ _ _ q74 (@HeckeWeil.Money.payLeaf 35491840 35491840 q74)))
                                                                                               let q247 := q120 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q248 := HeckeWeil.Money.payLeft _ _ _ (q232 + q247) _ q246
                                                                                               have q249 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q250 := HeckeWeil.Money.payRight _ _ _ q202 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q249)
                                                                                               let q251 := HeckeWeil.Money.scale 70983680 q74 + HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                               let q252 := q238 + q251
                                                                                               have q253 := HeckeWeil.Money.payRight _ _ _ (q252 + q234) _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q250)
                                                                                               have q254 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                                                                 (Real.log 1)
                                                                                               have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q254
                                                                                               have q256 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payLeft _ _ _ q210 _ q255)
                                                                                               have q257 := HeckeWeil.Money.payLeft _ _ _ (q202 + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) + q231) + q247) _ q256
                                                                                               have q263 := fun (q258 : 0 < q28) (q259 : 0 ≤ q22) => have q262 := (fun (q260 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                                                 HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q260 q259) q258 :); (HeckeWeil.Money.refuteLe _ _ q262 :)
                                                                                               have q266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q220
                                                                                               have q267 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payRight _ _ _ q202 _ q266)
                                                                                               have q268 := HeckeWeil.Money.payRight _ _ _ (q252 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1) + q210)) _ q267
                                                                                               have q269 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 q200 _ q110 q65
                                                                                                 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808255453184 1207724732157924059508793742703112827808248354816 q65))
                                                                                               let q270 := q202 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q116) + q247
                                                                                               have q271 := HeckeWeil.Money.payLeft _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q252 _ q269)
                                                                                               have q273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808251904000 q109 _ q110 q65
                                                                                                 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 q65))
                                                                                               let q274 := q123 + q251
                                                                                               have q275 := HeckeWeil.Money.payLeft _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q274 _ q273)
                                                                                               have q276 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 1
                                                                                               have q277 := HeckeWeil.Money.payLeft _ _ _ q251 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q276)
                                                                                               let q278 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q65 + q110
                                                                                               let q279 := HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1) + q278
                                                                                               have q280 := HeckeWeil.Money.payLeft _ _ _ q270 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q277)
                                                                                               have q281 := HeckeWeil.Money.payLeaf 7098368 154588765716214279617125599065998441959456243712000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q282 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1)) _ q281
                                                                                               have q283 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payLeft _ _ _ q278 _ q282)
                                                                                               let q284 := q252 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1) + q278) + q270
                                                                                               have q285 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808251904000 128 q284 (q252 + q279 + q270) (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q270 _ q283)
                                                                                               have q286 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q275 q280) (HeckeWeil.Money.payNeg _ _ _ _ q285)
                                                                                               let q287 := HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1) + q111
                                                                                               have q288 := HeckeWeil.Money.payScale 3549184000 340282366920938463463374607431768211456 (q274 + q287 + q270) q284 q66 q286
                                                                                               have q293 := fun (q289 : 0 < q50) => have q292 := (fun (q290 : q4 ≤ 0) => have q291 := (HeckeWeil.Money.DB.Same.np
                                                                                                 (HeckeWeil.Money.DB.scaleSame 99 0 q4) q290 :); (HeckeWeil.Money.absurdLe _ _ q291 q289 :) :); (HeckeWeil.Money.refuteLe _ _ q292 :)
                                                                                               have q297 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1)
                                                                                               have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ q297
                                                                                               let q299 := q125 + q251
                                                                                               have q300 := HeckeWeil.Money.payRight _ _ _ q299 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q298)
                                                                                               have q301 := HeckeWeil.Money.payLeaf 154588765716214279617125599065998441959456250810368 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q302 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1)) _ q301
                                                                                               have q303 := HeckeWeil.Money.payRight _ _ _ q299 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q302)
                                                                                               let q304 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1) + q111
                                                                                               let q305 := q299 + q304
                                                                                               have q306 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1
                                                                                                 (q299 + (HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1) + q111) + q270) (q305 + q270) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q270 _ q303)
                                                                                               have q307 := HeckeWeil.Money.payLeft _ _ _ q247 _
                                                                                                 (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ q117 q202 _
                                                                                                 (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ _ q116 _
                                                                                                 (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _)))
                                                                                               have q308 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q306 (HeckeWeil.Money.payRight _ _ _ q305 _ q307)
                                                                                               have q310 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                                                 (HeckeWeil.Money.payLeaf 35491840 35491840 q74)
                                                                                               have q311 := HeckeWeil.Money.payLeft _ _ _ q304 _ (HeckeWeil.Money.payRight _ _ _ q125 _ q310)
                                                                                               let q312 := q203 + q247
                                                                                               have q313 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597 35491840
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q314 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1)) _ q313
                                                                                               have q315 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q314)
                                                                                               let q316 := q126 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1) + q111)
                                                                                               have q317 := HeckeWeil.Money.payScale 35491840 1 (q126 + q304 + q312) (q316 + q312) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q312 _ q315)
                                                                                               have q318 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q317 (@HeckeWeil.Money.payRight 35491840 q312 _ q316 q114
                                                                                                 (@HeckeWeil.Money.payLeft 35491840 q203 q118 q247 q114 (HeckeWeil.Money.payLeft _ _ _ q117 _ q198)))
                                                                                               have q324 := fun (q319 : q76 < q74) (q320 : 0 < ParamV.P u) => have q323 := (fun (q321 : ParamV.P u ≤ q80) => HeckeWeil.Money.absurdLe _ _
                                                                                                 (@HeckeWeil.Money.Bridge.cmpLe _ _ q74 (HeckeWeil.Money.Bridge.right (ParamV.P u)) _ q80 q76 (@HeckeWeil.Money.Bridge.dyadic _ q69 q70
                                                                                                 (@HeckeWeil.Money.Bridge.right q69) 1) q320 q321) q319 :); (HeckeWeil.Money.refuteLe _ _ q323 :)
                                                                                               have q330 := HeckeWeil.Money.payRight _ _ _ q316 _ (@HeckeWeil.Money.payRight 7098368 _ q247 q118 _ (@HeckeWeil.Money.payRight 7098368 _ _ q120 _
                                                                                                 (@HeckeWeil.Money.payRight 7098368 _ _ _ _ q160)))
                                                                                               let q331 := q316 + q121
                                                                                               have q332 := HeckeWeil.Money.payScale 1733 4096 q331 (q316 + (q118 + q247)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q330
                                                                                               have q333 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437 16482563
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q334 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1)) _ q333
                                                                                               have q335 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q334)
                                                                                               have q336 := HeckeWeil.Money.payScale 1733 9511 q331 q127 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q121 _ q335)
                                                                                               have q342 := fun (q61 : q62 = q63 → q27 = q28 → 0 < q50 → q4 ≤ q27 → 0 < q28) (q64 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 340282366920938463463374607431768211456 q66 ≤ q4 → q67 ≤ q65 → Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → q67 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q68 → q70 = Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0) + q71 → q72 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q65 → q73 ≤ q74 → Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q68 → HeckeWeil.Money.scale 9510
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → HeckeWeil.Money.scale 10000 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q73 = q63 → q71 = q75 → q76 < q74)
                                                                                                 (q77 : q78 = q78 → ParamV.P u < q78 → t ≤ q79 → q80 < ParamV.P u → ParamV.P u ≤ q81) (q82 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q83 : q28 ≤ q4) (q84 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q85 : q73 ≤ q74) (q86 : 0 < ParamV.P u) (q87 : q4 ≤ q27) (q88 : q27 = q28) (q89 : Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q68)
                                                                                                 (q90 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) (q91 : HeckeWeil.Money.scale 9510 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q92 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q93 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0)) (q94 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q95 : HeckeWeil.Money.scale 10000 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q96 : Real.log 1 = 0) (q97 : 0 ≤ q22) (q98 : t ≤ q79)
                                                                                                 (q99 : ParamV.P u < q78) (q100 : Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (q101 : HeckeWeil.Money.scale 1
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                                                 (q102 : q73 = q63) (q103 : q78 = q78) (q104 : q71 = q75) (q105 : q62 = q63) => have q131 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q128 q130
                                                                                                 (HeckeWeil.Money.flipEq _ _ q102) :); have q143 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q140 q142 (@HeckeWeil.Money.flipEq _ _ q101) :);
                                                                                                 have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q141) (HeckeWeil.Money.payRight _ _ _ q138 _ q146)
                                                                                                 (@HeckeWeil.Money.flipEq _ _ q100) :); have q153 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payZero 1207724732157924059508793742703112827808244805632 _) q152 (HeckeWeil.Money.flipEq _ _ q96) :);
                                                                                                 have q154 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q131 q143) (HeckeWeil.Money.stepLL _ _ _ q147 q153) :);
                                                                                                 have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q158 q172 (@HeckeWeil.Money.weakenEq _ _ q93) :);
                                                                                                 have q182 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q157 _ q171) q181 (@HeckeWeil.Money.weakenEq _ _ q92) :);
                                                                                                 have q242 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q241 (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ q239 q68
                                                                                                 (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ q232 q68
                                                                                                 (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ q134 _ q68 (HeckeWeil.Money.payLeft _ _ _ q133 _ q216)))) q89 :);
                                                                                                 have q243 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q236 q240 q95) q242 :);
                                                                                                 have q309 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q300) q308 q82 :); have q341 := (fun (q106 : 0 < q56) =>
                                                                                                 have q196 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q195 q106) :);
                                                                                                 have q197 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q184 q190 (HeckeWeil.Money.weakenEq _ _ q196) :);
                                                                                                 have q213 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q206 q212 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q50 0 9
                                                                                                 (@HeckeWeil.Money.relax _ q50 (HeckeWeil.Money.protectCut _ q195 q106)))) :); have q223 := (q61 q105 q88
                                                                                                 (HeckeWeil.Money.protectCut _ q195 q106) q87 :); have q224 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q223) :);
                                                                                                 have q225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q219 (HeckeWeil.Money.payRight _ _ _ q211 _ q222) q224 :);
                                                                                                 have q226 := (HeckeWeil.Money.stepLL _ _ _ q197 (HeckeWeil.Money.stepLL _ _ _ q213 q225) :); have q227 := (HeckeWeil.Money.stepLL _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q173 q182) q226 :); have q264 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q5 _ _ _ (HeckeWeil.Money.Bridge.right 1)
                                                                                                 (HeckeWeil.Money.protectCut _ q263 q223 q97) q84 :); have q265 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                 (HeckeWeil.Money.payLe _ _ _ _ _ _ q245 q248 q85) (HeckeWeil.Money.payLt _ _ _ _ _ _ q253 q257 q264) :);
                                                                                                 have q272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q268 q271 (@HeckeWeil.Money.Bridge.cmpLe _ q28 q67 (@HeckeWeil.Money.Bridge.right q28) _ q4 q65
                                                                                                 (HeckeWeil.Money.Bridge.right q4) q223 q83) :); have q294 := (HeckeWeil.Money.protectCut _ q293 (HeckeWeil.Money.protectCut _ q195 q106) :);
                                                                                                 have q295 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q4) 128 q294 :);
                                                                                                 have q296 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 (@HeckeWeil.Money.payLeft 3549184000 _ _ q270 q4
                                                                                                 (@HeckeWeil.Money.payLeft 3549184000 q274 _ q287 q4 (@HeckeWeil.Money.payLeft 3549184000 q123 q125 q251 q4 q107))) q295 :);
                                                                                                 have q325 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 9 0 q56) q106 :); have q326 := (q64 q82 q295
                                                                                                 (@HeckeWeil.Money.Bridge.cmpLe _ q28 q67 (@HeckeWeil.Money.Bridge.right q28) _ q4 q65 (HeckeWeil.Money.Bridge.right q4) q223 q83) q264
                                                                                                 (HeckeWeil.Money.DB.mulLogP _ _ q223) (HeckeWeil.Money.DB.mulLogP _ _ q325) q196 q85 q89 q91 q92 q93 q94 q95 q96 q100 q101 q102 q104 :);
                                                                                                 have q327 := (q77 q103 q99 q98 (HeckeWeil.Money.protectCut _ q324 q326 q86) :); have q328 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                                                                 (HeckeWeil.Money.Bridge.right (ParamV.P u)) _ q81 _ (@HeckeWeil.Money.Bridge.dyadic _ q79 q114
                                                                                                 (@HeckeWeil.Money.Bridge.right q79) 1) q86 q327 :); have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q312 _ q311) q318 q328 :); have q337 := (HeckeWeil.Money.stepLL _ _ _ q329
                                                                                                 (HeckeWeil.Money.payLe _ _ _ _ _ _ q332 q336 q90) :); have q338 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q272 q296)
                                                                                                 (HeckeWeil.Money.stepTL _ _ _ q309 q337) :); have q339 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q243 q265) q338 :);
                                                                                                 have q340 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q154 q227) q339 :); (HeckeWeil.Money.crash _ q340 :) :);
                                                                                                 (HeckeWeil.Money.refuteLt _ _ q341 :)
                                                                                               let q348 := HeckeWeil.Money.scale 0 q50
                                                                                               let q349 := HeckeWeil.Money.scale 100 q28
                                                                                               let q350 := q349 + HeckeWeil.Money.scale 100 q27
                                                                                               let q351 := q63 + q348 + q350
                                                                                               have q352 := HeckeWeil.Money.payScale 1 1 q351 (q63 + q62 + q350) q50 (@HeckeWeil.Money.payLeft 1 _ _ _ q50
                                                                                                 (@HeckeWeil.Money.payRight 1 _ q62 q63 q50 (@HeckeWeil.Money.payLeaf 0 1 q50)))
                                                                                               let q353 := HeckeWeil.Money.scale 200 q4 + q348
                                                                                               have q354 := HeckeWeil.Money.payScale 1 100 q351 (q353 + q350) q4 (@HeckeWeil.Money.payLeft 100 _ _ q350 q4
                                                                                                 (@HeckeWeil.Money.payLeft 100 q63 _ q348 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
                                                                                               have q356 := HeckeWeil.Money.payRight _ _ _ q349 _ (HeckeWeil.Money.payLeaf 0 100 q27)
                                                                                               let q357 := HeckeWeil.Money.scale 0 q27
                                                                                               have q358 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payLeaf 100 100 q28)
                                                                                               let q360 := HeckeWeil.Money.scale 200 q28 + q357
                                                                                               have q361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4) _ (HeckeWeil.Money.payLeaf 0 1 q50)
                                                                                               have q367 := fun (q343 : q62 = q63) (q344 : q27 = q28) (q345 : 0 < q50) (q346 : q4 ≤ q27) =>
                                                                                                 have q355 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q354 (HeckeWeil.Money.weakenEq _ _ q343) :);
                                                                                                 have q359 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q353 _ q356) (HeckeWeil.Money.payRight _ _ _ q353 _ q358)
                                                                                                 (HeckeWeil.Money.weakenEq _ _ q344) :); have q362 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q353 + q360))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q360 _ q361) q345 :); have q363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q4
                                                                                                 (@HeckeWeil.Money.payLeft 100 q63 _ q62 q4 (@HeckeWeil.Money.payLeaf 100 100 q4))) (@HeckeWeil.Money.payRight 100 _ q350 _ q27 q356) q346 :);
                                                                                                 have q366 := (fun (q347 : q28 ≤ 0) => have q364 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q28 _
                                                                                                 (@HeckeWeil.Money.payRight 100 _ q360 _ q28 q358) (@HeckeWeil.Money.payZero 100 _) q347) q363 :); have q365 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q355 q359) (HeckeWeil.Money.stepTL _ _ _ q362 q364) :); (HeckeWeil.Money.crash _ q365 :) :);
                                                                                                 (HeckeWeil.Money.refuteLe _ _ q366 :)
                                                                                               let q388 := HeckeWeil.Money.scale 7098368 q70
                                                                                               have q389 := HeckeWeil.Money.payLeft _ _ _ q388 _ (HeckeWeil.Money.payLeaf 0 7098368 q71)
                                                                                               let q390 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 q67
                                                                                               let q391 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q390
                                                                                               let q392 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + q391
                                                                                               let q393 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 q68
                                                                                               let q394 := q393 + HeckeWeil.Money.scale 7098368 q73 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 (Real.log
                                                                                                 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q395 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q389)
                                                                                               let q396 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + HeckeWeil.Money.scale 709836800 q4
                                                                                               let q397 := HeckeWeil.Money.scale 7098368 q74 + HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                               let q398 := q396 + q397
                                                                                               let q399 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 q65
                                                                                               let q400 := HeckeWeil.Money.scale 7098368 q72 + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               let q401 := q399 + q400
                                                                                               let q402 := q398 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1) + q401)
                                                                                               have q403 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1)) _ (@HeckeWeil.Money.payRight 7098368 _ q400 q399 q72 (@HeckeWeil.Money.payLeft 7098368 q186 _ _ q72
                                                                                                 (@HeckeWeil.Money.payLeaf 0 7098368 q72)))
                                                                                               let q404 := HeckeWeil.Money.scale 0 q71
                                                                                               let q405 := q404 + q388
                                                                                               let q406 := q405 + q392
                                                                                               let q407 := q406 + q394
                                                                                               have q408 := HeckeWeil.Money.payLeft _ _ _ q407 _ (HeckeWeil.Money.payRight _ _ _ q398 _ q403)
                                                                                               let q410 := q399 + (q186 + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                                                               let q411 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1) + q410
                                                                                               have q412 := HeckeWeil.Money.payLeft _ _ _ q411 _ (@HeckeWeil.Money.payLeft 709836800 _ q396 q397 q4
                                                                                                 (@HeckeWeil.Money.payRight 709836800 q122 _ _ q4 (@HeckeWeil.Money.payLeaf 0 709836800 q4)))
                                                                                               let q413 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + q122
                                                                                               let q414 := q413 + q397 + q411
                                                                                               have q415 := HeckeWeil.Money.payScale 7098368 100 (q414 + q407) (q398 + q411 + q407) q4 (HeckeWeil.Money.payLeft _ _ _ q407 _ q412)
                                                                                               have q416 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (@HeckeWeil.Money.payRight 7098368 _ _ q393 q73 (@HeckeWeil.Money.payLeaf 7098368 7098368 q73))
                                                                                               have q417 := HeckeWeil.Money.payRight _ _ _ q414 _ (HeckeWeil.Money.payRight _ _ _ q406 _ q416)
                                                                                               have q419 := HeckeWeil.Money.payLeft _ _ _ q411 _
                                                                                                 (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q413 q397 _
                                                                                                 (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q122 _
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                                                               let q420 := HeckeWeil.Money.scale 14196736 q73
                                                                                               let q421 := q393 + q420
                                                                                               let q422 := q406 + (q421 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               let q423 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1 + q122
                                                                                               let q424 := q423 + q397
                                                                                               let q425 := q424 + q411
                                                                                               let q426 := q425 + q422
                                                                                               have q427 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561657479168 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q426
                                                                                                 (q414 + q422) 1 (HeckeWeil.Money.payLeft _ _ _ q422 _ q419)
                                                                                               have q428 := HeckeWeil.Money.payLeft _ _ _ q411 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 q397 _ q423 _
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561657479168 _)))
                                                                                               have q429 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561657479168 1 q426
                                                                                                 (q423 + (HeckeWeil.Money.scale 7098368 q74 + HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q411 + q422)
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q422 _ q428)
                                                                                               have q431 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561657479168 (Real.log
                                                                                                 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                               have q432 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q431
                                                                                               have q433 := HeckeWeil.Money.payRight _ _ _ q406 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q432)
                                                                                               have q435 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798 241544946431584811901758748540622565561664577536
                                                                                                 (Real.log 1)
                                                                                               have q436 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q435
                                                                                               have q437 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q436)
                                                                                               let q438 := q421 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q439 := HeckeWeil.Money.payLeft _ _ _ (q406 + q438) _ q437
                                                                                               have q443 := HeckeWeil.Money.payLeft _ _ _ q438 _ (@HeckeWeil.Money.payRight 7098368 _ q392 q405 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q391 _
                                                                                                 (@HeckeWeil.Money.payLeaf 0 7098368 _)))
                                                                                               let q444 := q424 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201383414334
                                                                                                 (Real.log 1) + q410)
                                                                                               have q445 := HeckeWeil.Money.payLeaf 14196736 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                               have q446 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q445
                                                                                               have q447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q446
                                                                                               let q448 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + q391
                                                                                               let q449 := q405 + q448
                                                                                               have q450 := HeckeWeil.Money.payRight _ _ _ q449 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q447)
                                                                                               let q451 := q449 + (q421 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21295104
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               have q452 := HeckeWeil.Money.payScale 7098368 1 (q444 + (q449 + q438)) (q444 + q451) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q444 _ q450)
                                                                                               have q453 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q454 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201383414334
                                                                                                 (Real.log 1)) _ q453
                                                                                               have q455 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q454)
                                                                                               have q456 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q452 (HeckeWeil.Money.payLeft _ _ _ q451 _ q455)
                                                                                               have q458 := HeckeWeil.Money.payLeaf 7098368 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                               have q459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q458
                                                                                               have q460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q459
                                                                                               have q461 := HeckeWeil.Money.payRight _ _ _ q449 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q460)
                                                                                               let q462 := q424 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530981775934
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201383414334
                                                                                                 (Real.log 1) + q410)
                                                                                               let q463 := q449 + (q421 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               have q464 := HeckeWeil.Money.payScale 7098368 2 (q462 + q463)
                                                                                                 (q462 + (q449 + (q421 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21295104
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q462 _ q461)
                                                                                               have q465 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                               have q466 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q465
                                                                                               have q467 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q466
                                                                                               have q468 := HeckeWeil.Money.payRight _ _ _ q449 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q467)
                                                                                               have q469 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q464 (HeckeWeil.Money.payRight _ _ _ q462 _ q468)
                                                                                               have q470 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               have q471 := HeckeWeil.Money.payRight _ _ _ q399 _ (HeckeWeil.Money.payRight _ _ _ q186 _ q470)
                                                                                               have q472 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530981775934
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201383414334
                                                                                                 (Real.log 1)) _ q471
                                                                                               have q473 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payRight _ _ _ q424 _ q472)
                                                                                               have q475 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q476 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1)) _ q475
                                                                                               let q477 := q186 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               let q478 := q399 + q477
                                                                                               have q479 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q476)
                                                                                               let q480 := q424 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1) + q478)
                                                                                               have q481 := HeckeWeil.Money.payScale 7098368 2 (q480 + q463)
                                                                                                 (q424 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530981775934
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1) + q478) + q463) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q463 _ q479)
                                                                                               have q482 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966 7098368
                                                                                                 (Real.log 1)
                                                                                               have q483 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530981775934
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q482
                                                                                               have q484 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q483)
                                                                                               have q485 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q481 (HeckeWeil.Money.payLeft _ _ _ q463 _ q484)
                                                                                               have q486 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q465
                                                                                               have q487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q486
                                                                                               have q488 := HeckeWeil.Money.payRight _ _ _ q449 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q487)
                                                                                               let q490 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 q65
                                                                                               have q491 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payRight _ _ _ q186 _ q470)
                                                                                               have q492 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1)) _ q491
                                                                                               let q493 := q421 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               let q494 := q449 + q493
                                                                                               have q495 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payRight _ _ _ q424 _ q492)
                                                                                               have q496 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 7098368 q65
                                                                                               have q497 := HeckeWeil.Money.payRight 7098368 (q490 + q477) q478
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1)) q65 (HeckeWeil.Money.payLeft _ _ _ q477 _ q496)
                                                                                               have q498 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payRight _ _ _ q424 _ q497)
                                                                                               have q499 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 7098368 q72)
                                                                                               have q500 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q490 _ q499)
                                                                                               have q501 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payRight _ _ _ q424 _ q500)
                                                                                               have q503 := HeckeWeil.Money.payRight _ _ _ q404 _ (HeckeWeil.Money.payLeaf 0 7098368 q70)
                                                                                               have q504 := HeckeWeil.Money.payLeft _ _ _ q493 _ (HeckeWeil.Money.payLeft _ _ _ q448 _ q503)
                                                                                               let q505 := q490 + q400
                                                                                               let q506 := q424 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1) + q505)
                                                                                               have q507 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
                                                                                               let q508 := HeckeWeil.Money.scale 0 q70
                                                                                               have q509 := HeckeWeil.Money.payRight _ _ _ (q404 + q508) _ (HeckeWeil.Money.payLeft _ _ _ q391 _ q507)
                                                                                               have q510 := HeckeWeil.Money.payRight _ _ _ q506 _ (HeckeWeil.Money.payLeft _ _ _ q493 _ q509)
                                                                                               have q511 := HeckeWeil.Money.payLeft _ _ _ q508 _ (HeckeWeil.Money.payLeaf 0 7098368 q71)
                                                                                               have q512 := HeckeWeil.Money.payLeft _ _ _ q493 _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q511)
                                                                                               have q513 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q510 (HeckeWeil.Money.payRight _ _ _ q506 _ q512)
                                                                                               have q517 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262 241544946431584811901758748540622565561657479168
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q390 _ q517)
                                                                                               let q519 := HeckeWeil.Money.scale 7098368 q71 + q508
                                                                                               let q520 := HeckeWeil.Money.scale 0 q68 + q420
                                                                                               let q521 := q520 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q522 := HeckeWeil.Money.payLeft _ _ _ q521 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q518)
                                                                                               have q523 := HeckeWeil.Money.payLeaf 0 241544946431584811901758748540622565561657479168 q68
                                                                                               have q524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q420 _ q523)
                                                                                               let q525 := q519 + q392
                                                                                               have q526 := HeckeWeil.Money.payRight _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q525 _ q524)
                                                                                               have q527 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q506 _ q522) q526
                                                                                               have q528 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561657479168 q67
                                                                                               have q529 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q528
                                                                                               have q530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q529
                                                                                               have q531 := HeckeWeil.Money.payLeft _ _ _ q521 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q530)
                                                                                               have q533 := HeckeWeil.Money.payLeaf 23579198 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q534 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1)) _ q533
                                                                                               have q535 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q505 _ q534)
                                                                                               let q536 := HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 q67
                                                                                               let q537 := q519 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q536))
                                                                                               let q538 := q537 + q521
                                                                                               let q539 := HeckeWeil.Money.scale 23579198 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1) + q505
                                                                                               let q540 := q424 + q539 + q538
                                                                                               have q541 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530954240000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 10000 q540
                                                                                                 (q506 + q538) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q538 _ q535)
                                                                                               have q542 := HeckeWeil.Money.payLeft _ _ _ q539 _
                                                                                                 (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 q423 _ q397 _
                                                                                                 (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 _ _ q122 _
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 _)))
                                                                                               let q543 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600 1 + q122
                                                                                               let q544 := q543 + q397
                                                                                               let q545 := q544 + q539 + q538
                                                                                               have q546 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530954240000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 6932 q540 q545 1
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q538 _ q542)
                                                                                               have q548 := HeckeWeil.Money.payLeaf 7098368 16480830 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q549 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1)) _ q548
                                                                                               have q550 := HeckeWeil.Money.payRight _ _ _ q544 _ (HeckeWeil.Money.payLeft _ _ _ q505 _ q549)
                                                                                               let q551 := HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1) + q505
                                                                                               let q552 := q544 + q551
                                                                                               let q553 := q552 + q538
                                                                                               have q554 := HeckeWeil.Money.payScale 1733 9510 q553 q545 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q538 _ q550)
                                                                                               have q555 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q159
                                                                                               have q556 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q555
                                                                                               have q557 := HeckeWeil.Money.payRight _ _ _ q537 _ (HeckeWeil.Money.payRight _ _ _ q520 _ q556)
                                                                                               have q558 := HeckeWeil.Money.payScale 1733 4096 q553
                                                                                                 (q552 + (q537 + (q520 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q552 _ q557)
                                                                                               have q560 := HeckeWeil.Money.payLeft _ _ _ q551 _ (@HeckeWeil.Money.payRight 7098368 q397 _ q543 q74 (@HeckeWeil.Money.payLeft 7098368 _ _ _ q74
                                                                                                 (@HeckeWeil.Money.payLeaf 7098368 7098368 q74)))
                                                                                               have q561 := HeckeWeil.Money.payLeft _ _ _ (q537 + q394) _ q560
                                                                                               have q564 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q565 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q536 _ q564)
                                                                                               have q566 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q565)
                                                                                               let q567 := HeckeWeil.Money.scale 14196736 q74 + HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                               let q568 := q543 + q567
                                                                                               have q569 := HeckeWeil.Money.payRight _ _ _ (q568 + q551) _ q566
                                                                                               have q570 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262
                                                                                                 (Real.log 1)
                                                                                               have q571 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q570
                                                                                               have q572 := HeckeWeil.Money.payRight _ _ _ q568 _ (HeckeWeil.Money.payLeft _ _ _ q505 _ q571)
                                                                                               have q573 := HeckeWeil.Money.payLeft _ _ _ (q519 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q536)) + q394) _ q572
                                                                                               have q574 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q528
                                                                                               have q575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q574
                                                                                               have q576 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q575)
                                                                                               have q577 := HeckeWeil.Money.payRight _ _ _ (q568 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1) + q505)) _ q576
                                                                                               have q578 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561657479168 q490 _ q400 q65
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561657479168 q65))
                                                                                               let q579 := q519 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) + q390)) + q394
                                                                                               have q580 := HeckeWeil.Money.payLeft _ _ _ q579 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q578)
                                                                                               have q582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650380800 q399 _ q400 q65
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561650380800 q65))
                                                                                               let q583 := q413 + q567
                                                                                               have q584 := HeckeWeil.Money.payLeft _ _ _ q579 _ (HeckeWeil.Money.payRight _ _ _ q583 _ q582)
                                                                                               have q585 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561650380800 1
                                                                                               have q586 := HeckeWeil.Money.payLeft _ _ _ q567 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q585)
                                                                                               let q587 := HeckeWeil.Money.scale 483089892863169623803517497081245131123307859968 q65 + q400
                                                                                               let q588 := HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1) + q587
                                                                                               have q589 := HeckeWeil.Money.payLeft _ _ _ q579 _ (HeckeWeil.Money.payLeft _ _ _ q588 _ q586)
                                                                                               have q590 := HeckeWeil.Money.payLeaf 7098368 30917753143242855923425119813199688391891248742400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q591 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1)) _ q590
                                                                                               have q592 := HeckeWeil.Money.payRight _ _ _ q568 _ (HeckeWeil.Money.payLeft _ _ _ q587 _ q591)
                                                                                               let q593 := q568 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1) + q587) + q579
                                                                                               have q594 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561650380800 128 q593 (q568 + q588 + q579) (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q579 _ q592)
                                                                                               have q595 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q584 q589) (HeckeWeil.Money.payNeg _ _ _ _ q594)
                                                                                               let q596 := HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1) + q401
                                                                                               have q597 := HeckeWeil.Money.payScale 709836800 340282366920938463463374607431768211456 (q583 + q596 + q579) q593 q66 q595
                                                                                               have q598 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 709836800 q4)
                                                                                               have q599 := HeckeWeil.Money.payLeft _ _ _ q596 _ (HeckeWeil.Money.payLeft _ _ _ q567 _ q598)
                                                                                               have q601 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log 1)
                                                                                               have q602 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ q601
                                                                                               let q603 := q396 + q567
                                                                                               have q604 := HeckeWeil.Money.payRight _ _ _ q603 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q602)
                                                                                               have q605 := HeckeWeil.Money.payLeaf 30917753143242855923425119813199688391891255840768 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q606 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1)) _ q605
                                                                                               have q607 := HeckeWeil.Money.payRight _ _ _ q603 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q606)
                                                                                               let q608 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1) + q401
                                                                                               let q609 := q603 + q608
                                                                                               have q610 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430 1
                                                                                                 (q603 + (HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1) + q401) + q579) (q609 + q579) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q579 _ q607)
                                                                                               have q611 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q612 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q390 _ q611)
                                                                                               have q613 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q612)
                                                                                               have q614 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q610 (HeckeWeil.Money.payRight _ _ _ q609 _ q613)
                                                                                               have q616 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                                                 (HeckeWeil.Money.payLeaf 7098368 7098368 q74)
                                                                                               have q617 := HeckeWeil.Money.payLeft _ _ _ q608 _ (HeckeWeil.Money.payRight _ _ _ q396 _ q616)
                                                                                               let q618 := q525 + q394
                                                                                               have q619 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q620 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1)) _ q619
                                                                                               have q621 := HeckeWeil.Money.payRight _ _ _ q398 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q620)
                                                                                               have q622 := HeckeWeil.Money.payScale 7098368 1 (q398 + q608 + q618) (q402 + q618) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q618 _ q621)
                                                                                               have q623 := HeckeWeil.Money.payRight _ _ _ q402 _ (@HeckeWeil.Money.payLeft 7098368 q525 _ q394 q70
                                                                                                 (@HeckeWeil.Money.payLeft 7098368 q519 _ q392 q70 (@HeckeWeil.Money.payRight 7098368 q508 q388 _ q70 (HeckeWeil.Money.payLeaf 0 7098368 q70))))
                                                                                               have q629 := fun (q368 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) (q369 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q66 ≤ q4) (q370 : q67 ≤ q65)
                                                                                                 (q371 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q372 : q67 = Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + q68) (q373 : q70 = Real.log (HeckeWeil.Money.NormLemma.qp 9 0) + q71) (q374 : q72 = Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 99 0) + q65) (q375 : q73 ≤ q74) (q376 : Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q68)
                                                                                                 (q377 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0))) (q378 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q379 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q380 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) (q381 : HeckeWeil.Money.scale 10000 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q382 : Real.log 1 = 0) (q383 : Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (q384 : HeckeWeil.Money.scale 1
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                                                 (q385 : q73 = q63) (q386 : q71 = q75) => have q409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q402 _ q395)
                                                                                                 (HeckeWeil.Money.payNeg _ _ _ _ q408) (HeckeWeil.Money.weakenEq _ _ q386) :); have q418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q415 q417
                                                                                                 (HeckeWeil.Money.flipEq _ _ q385) :); have q430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q427 q429 (@HeckeWeil.Money.flipEq _ _ q384) :);
                                                                                                 have q434 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q422 _ q428) (HeckeWeil.Money.payRight _ _ _ q425 _ q433)
                                                                                                 (@HeckeWeil.Money.flipEq _ _ q383) :); have q440 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payZero 241544946431584811901758748540622565561664577536 _) q439 (HeckeWeil.Money.flipEq _ _ q382) :);
                                                                                                 have q441 := (HeckeWeil.Money.stepLL _ _ _ q430 (HeckeWeil.Money.stepLL _ _ _ q434 q440) :); have q442 := (HeckeWeil.Money.stepLL _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q409 q418) q441 :); have q457 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q444 _ q443) q456 (@HeckeWeil.Money.weakenEq _ _ q380) :);
                                                                                                 have q474 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q469 q473 (@HeckeWeil.Money.flipEq _ _ q379) :);
                                                                                                 have q489 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q485 (HeckeWeil.Money.payRight _ _ _ q480 _ q488) (@HeckeWeil.Money.flipEq _ _ q378) :);
                                                                                                 have q502 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q495 q498) q501 (@HeckeWeil.Money.flipEq q72 _ q374) :);
                                                                                                 have q514 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q506 _ q504) q513 (@HeckeWeil.Money.weakenEq q70 _ q373) :);
                                                                                                 have q515 := (HeckeWeil.Money.stepLL _ _ _ q489 (HeckeWeil.Money.stepLL _ _ _ q502 q514) :); have q516 := (HeckeWeil.Money.stepLL _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q457 q474) q515 :); have q532 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q527
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q506 _ q531) (@HeckeWeil.Money.flipEq q67 _ q372) :); have q547 := (HeckeWeil.Money.stepLT _ _ _ q532
                                                                                                 (HeckeWeil.Money.payLt _ _ _ _ _ _ q541 q546 q381) :); have q559 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q552 _
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q537 _
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q520 _ q432)))
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q552 q68
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q537 q68
                                                                                                 (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561657479168 q520 q421 _ q68
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q420 _ q523)))) q376 :); have q562 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payRight 7098368 _ _ q552 q73 (@HeckeWeil.Money.payRight 7098368 q394 _ q537 q73 q416)) q561 q375 :);
                                                                                                 have q563 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q554 q558 q377) (HeckeWeil.Money.stepLL _ _ _ q559 q562) :);
                                                                                                 have q581 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q569 q573 q371)
                                                                                                 (HeckeWeil.Money.payLe _ _ _ _ _ _ q577 q580 q370) :); have q600 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q597
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q579 _ q599) q369 :); have q615 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q579 _ q604) q614 q368 :); have q628 := (fun (q387 : q74 ≤ q76) =>
                                                                                                 have q624 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q618 _ q617)
                                                                                                 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q622 q623) q387 :); have q625 := (HeckeWeil.Money.stepLT _ _ _ q600
                                                                                                 (HeckeWeil.Money.stepTL _ _ _ q615 q624) :); have q626 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q547 q563)
                                                                                                 (HeckeWeil.Money.stepTT _ _ _ q581 q625) :); have q627 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q442 q516) q626 :);
                                                                                                 (HeckeWeil.Money.crash _ q627 :) :); (HeckeWeil.Money.refuteLe _ _ q628 :)
                                                                                               have q635 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payLeaf 2 2 t)
                                                                                               let q636 := HeckeWeil.Money.scale 0 q78
                                                                                               let q637 := q636 + (HeckeWeil.Money.scale 2 (ParamV.P u) + q81)
                                                                                               have q638 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 t) _ (HeckeWeil.Money.payLeaf 2 2 q69)
                                                                                               have q639 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q637 _ q635) (HeckeWeil.Money.payLeft _ _ _ q637 _ q638)
                                                                                               have q641 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeaf 0 2 (ParamV.P u))
                                                                                               let q642 := HeckeWeil.Money.scale 4 q69
                                                                                               have q643 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 t + q642) _ (HeckeWeil.Money.payRight _ _ _ q636 _ q641)
                                                                                               have q645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (ParamV.P u)) _ (HeckeWeil.Money.payLeaf 2 2 q79)
                                                                                               let q646 := HeckeWeil.Money.scale 2 q78
                                                                                               let q647 := HeckeWeil.Money.scale 2 t + q642
                                                                                               have q648 := HeckeWeil.Money.payRight _ _ _ q647 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q645)
                                                                                               let q650 := HeckeWeil.Money.scale 4 q79
                                                                                               have q651 := HeckeWeil.Money.payLeft _ _ _ q650 _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u))
                                                                                               let q652 := HeckeWeil.Money.scale 2 t + q80
                                                                                               have q653 := HeckeWeil.Money.payRight _ _ _ q652 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q651)
                                                                                               have q655 := HeckeWeil.Money.payScale 1 2 (q652 + (q646 + (HeckeWeil.Money.scale 1 (ParamV.P u) + q81))) (q652 + (q646 + (HeckeWeil.Money.scale 1
                                                                                                 (ParamV.P u) + q650))) q79 (@HeckeWeil.Money.payRight 2 _ _ q652 q79 (@HeckeWeil.Money.payRight 2 _ _ q646 q79
                                                                                                 (@HeckeWeil.Money.payRight 2 q81 q650 _ q79 (HeckeWeil.Money.payLeaf 2 2 q79))))
                                                                                               have q656 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeaf 1 1 (ParamV.P u))
                                                                                               have q657 := HeckeWeil.Money.payRight _ _ _ q652 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q656)
                                                                                               have q661 := fun (q630 : q78 = q78) (q631 : ParamV.P u < q78) (q632 : t ≤ q79) (q633 : q80 < ParamV.P u) =>
                                                                                                 have q640 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q78 (@HeckeWeil.Money.payLeft 2 _ _ _ q78
                                                                                                 (@HeckeWeil.Money.payLeaf 0 2 q78))) q639 (HeckeWeil.Money.weakenEq _ _ q630) :); have q644 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q643
                                                                                                 (@HeckeWeil.Money.payRight 2 _ _ _ q78 (@HeckeWeil.Money.payLeft 2 q636 _ _ q78 (@HeckeWeil.Money.payLeaf 0 2 q78))) q631 :);
                                                                                                 have q649 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ t (@HeckeWeil.Money.payLeft 2 _ _ q642 t
                                                                                                 (HeckeWeil.Money.payLeaf 2 2 t))) q648 q632 :); have q654 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q69
                                                                                                 (@HeckeWeil.Money.payLeft 2 _ q647 _ q69 (@HeckeWeil.Money.payRight 2 q80 q642 _ q69 (HeckeWeil.Money.payLeaf 2 2 q69)))) q653 q633 :);
                                                                                                 have q660 := (fun (q634 : q81 < ParamV.P u) => have q658 := (HeckeWeil.Money.stepTT _ _ _ q654
                                                                                                 (HeckeWeil.Money.payLt _ _ _ _ _ _ q655 q657 q634) :); have q659 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q640 q644)
                                                                                                 (HeckeWeil.Money.stepLT _ _ _ q649 q658) :); (HeckeWeil.Money.crash _ q659 :) :); (HeckeWeil.Money.refuteLt _ _ q660 :)
                                                                                               have q667 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                                                               have q671 := fun (q662 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                 (q663 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                 have q665 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q662 :); have q666 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                                                                                 (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q663 :);
                                                                                                 have q670 := (fun (q664 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                                                                 have q668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q667 q664 :); have q669 := (HeckeWeil.Money.stepTT _ _ _ q665
                                                                                                 (HeckeWeil.Money.stepTL _ _ _ q666 q668) :); (HeckeWeil.Money.crash _ q669 :) :); (HeckeWeil.Money.refuteLe _ _ q670 :)
                                                                                               have q672 := HeckeWeil.Money.protectCut _ q671 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                               have q673 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q5 1) HeckeWeil.Money.DB.onePos q672
                                                                                               have q682 := fun (q674 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                 (q675 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                 have q677 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q674 :); have q678 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                                                                                                 (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q675 :);
                                                                                                 have q681 := (fun (q676 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q679 := (HeckeWeil.Money.stepTL _ _ _ q678
                                                                                                 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _))
                                                                                                 (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q676) :); (HeckeWeil.Money.crash _
                                                                                                 (HeckeWeil.Money.stepTT _ _ _ q677 q679) :) :); (HeckeWeil.Money.refuteLe _ _ q681 :)
                                                                                               have q683 := HeckeWeil.Money.protectCut _ q682 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                               have q684 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
                                                                                               have q685 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                                                 (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (HeckeWeil.Money.NormLemma.rr q3)
                                                                                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q3 99))
                                                                                               have q686 := HeckeWeil.Money.Translate.r_le _ _ _ _ q685 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                                               have q687 := HeckeWeil.Money.Translate.yes _ _ q686 (@And.left _ _ (@ParamV.P_bounds u))
                                                                                               have q688 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q684) q687
                                                                                               have q689 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q684) q687
                                                                                               have q690 := HeckeWeil.Money.DB.logPosLe _ _ q684 (HeckeWeil.Money.weakenEq _ _ q45)
                                                                                               have q691 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
                                                                                               have q692 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
                                                                                               have q693 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q22)
                                                                                               have q694 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                                                                               have q695 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                                                               have q696 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                                                               have q697 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                                                               have q698 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q696 q697
                                                                                               have q699 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q695 q698)
                                                                                               have q700 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q699) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                                               have q701 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q700
                                                                                               have q702 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                                               have q703 := HeckeWeil.Money.NormLemma.tr _ _ _ q694 (HeckeWeil.Money.NormLemma.tr _ _ _ q701 q702)
                                                                                               have q704 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q703
                                                                                               have q705 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
                                                                                                 (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q704
                                                                                               have q706 := HeckeWeil.Money.Translate.r_le _ (scope u.base) _ _ (HeckeWeil.Money.NormLemma.rr t) q705
                                                                                               have q707 := HeckeWeil.Money.Translate.yes _ _ q706 (And.right ht)
                                                                                               have q708 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
                                                                                                 (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _))
                                                                                               have q709 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q708
                                                                                               have q710 := HeckeWeil.Money.NormLemma.tr _ (10 * (q4 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (ParamV.L u)) q709
                                                                                               have q711 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q710
                                                                                               have q712 := HeckeWeil.Money.Translate.r_le _ _ _ _ q711 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                                               have q714 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                                               have q717 := fun (q1 : ¬t + 10 / ParamV.L u ≤ ParamV.P u) => have q713 := (HeckeWeil.Money.refuteLe _ _
                                                                                                 (HeckeWeil.Money.Translate.no _ _ q712 q1) :); have q715 := (HeckeWeil.Money.protectCut _ q342 (HeckeWeil.Money.protectCut _ q367)
                                                                                                 (HeckeWeil.Money.protectCut _ q629) (HeckeWeil.Money.protectCut _ q661) q673 q47 q683 q688 q689 q690 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41)
                                                                                                 (@HeckeWeil.Money.DB.logPosLe _ q22 (@Real.exp_pos _) q24) q691 q692 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                                                                 (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
                                                                                                 (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q693 q707 q713 (@Real.log_exp _) q714
                                                                                                 (HeckeWeil.Money.DB.powLog q3 100) (HeckeWeil.Money.NormLemma.rr q78) (Real.log_inv q50) (HeckeWeil.Money.DB.mulScale 99 0 q4) :);
                                                                                                 have q716 := (HeckeWeil.Money.protectCut _ q54 (HeckeWeil.Money.protectCut _ q60 q715) :); (HeckeWeil.Money.badPair _ _ q48 q716 :)
                                                                                               exact Classical.byContradiction q717)⟩
  refine ⟨x,h.gap_le,?_⟩
  have le : t ≤ t + 10/u.L := le_add_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                          let q3 := Real.log (Nat.cast (Param.r u.base))
                                                          let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                          let q5 := HeckeWeil.Money.scale 1 q4
                                                          let q6 : ℝ := Nat.cast u.base.t
                                                          let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6
                                                          let q8 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))
                                                          let q9 := HeckeWeil.Money.scale 100 q7 + q8
                                                          let q10 := HeckeWeil.Money.scale 0 q3 + q5 + q9
                                                          let q11 := HeckeWeil.Money.scale 100 q3 + q5
                                                          have q12 := HeckeWeil.Money.payScale 1 100 q10 (q11 + q9) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                          let q13 := HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4
                                                          have q14 := HeckeWeil.Money.payScale 1 1 q10 (q13 + q9) q4 (@HeckeWeil.Money.payLeft 1 _ _ q9 q4 (@HeckeWeil.Money.payRight 1 q5 _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                                          have q15 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                          have q16 := HeckeWeil.Money.NormLemma.ticomm q6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q17 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have q18 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q16 q17)
                                                          let q19 := HeckeWeil.Money.scale 0 q7
                                                          have q20 := HeckeWeil.Money.payLeft 100 q19 (HeckeWeil.Money.scale 100 q7) q8 q7 (HeckeWeil.Money.payLeaf 0 100 q7)
                                                          have q21 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))
                                                          have q22 := HeckeWeil.Money.payRight _ _ _ q13 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q21)
                                                          have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q13 _ q20) q22 q18
                                                          have q24 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q12 q14 q15) q23
                                                          have q25 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have q26 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                          have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                            (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q6)))
                                                          have q28 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q26 q27) (Param.r_eq u.base)
                                                          have q29 := HeckeWeil.Money.DB.logPosLe _ _ q25 (HeckeWeil.Money.flipEq _ _ q28)
                                                          have q30 := HeckeWeil.Money.payLe _ _ _ _ _ _ q22 (@HeckeWeil.Money.payLeft 100 q13 _ _ q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 100 q3))) q29
                                                          let q32 := q4⁻¹
                                                          have q36 := fun (q31 : q32 < 0) => have q35 := (fun (q33 : 0 ≤ q4) => have q34 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q4) q33 :);
                                                            (HeckeWeil.Money.absurdLe _ _ q34 q31 :) :); (HeckeWeil.Money.refuteLe _ _ q35 :)
                                                          have q41 := fun (q37 : HeckeWeil.Money.NormLemma.qp 9 0 * q32 < 0) => have q40 := (fun (q38 : 0 ≤ q32) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q32 _
                                                            (@HeckeWeil.Money.DB.scaleSame 9 0 q32) q38) q37 :); (HeckeWeil.Money.refuteLe _ _ q40 :)
                                                          have q42 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                            (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _))
                                                          have q43 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q42
                                                          have q44 := HeckeWeil.Money.NormLemma.tr _ (10 * (q3 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (ParamV.L u)) q43
                                                          have q45 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q44
                                                          have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q3) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                          let q49 := q19 + q8
                                                          let q50 := q11 + q49
                                                          have q60 := fun (q52 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q53 : HeckeWeil.Money.scale 10000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q55 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                            (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q52 :); have q56 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                            (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) q53 :); have q59 := (fun (q54 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q57 := (HeckeWeil.Money.stepTL _ _ _ q56
                                                            (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q54) :);
                                                            (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q55 q57) :) :); (HeckeWeil.Money.refuteLe _ _ q59 :)
                                                          have q61 := HeckeWeil.Money.protectCut _ q60 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                          have q62 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                            (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                          have q63 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q62
                                                          have q64 := HeckeWeil.Money.NormLemma.tr _ _ _ q63 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                          have q65 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q64
                                                          have q66 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q65) (HeckeWeil.Money.NormLemma.rr q6)
                                                          have q67 := HeckeWeil.Money.Translate.yes _ _ q66 (Param.t_big u.base)
                                                          have q68 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q67
                                                          have q69 := HeckeWeil.Money.payLt 99 q50 q50 (q11 + q9) 0 q7 (HeckeWeil.Money.payZero 100 q50) (HeckeWeil.Money.payRight _ _ _ q11 _ q20) (HeckeWeil.Money.DB.mulPP _ _ q61 q68)
                                                          have q72 := fun (q1 : ¬0 ≤ 10 / ParamV.L u) => have q46 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q45 q1) :); have q47 := (HeckeWeil.Money.protectCut _ q36
                                                            (HeckeWeil.Money.protectCut _ q41 q46) :); have q51 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q48) (HeckeWeil.Money.payZero 1 q50) q47 :);
                                                            have q70 := (HeckeWeil.Money.stepLT _ _ _ q30 (HeckeWeil.Money.stepTT _ _ _ q51 q69) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q24 q70) :)
                                                          exact Classical.byContradiction q72))

  let a (r) := (c.day w).trace (cut (m.fst w) r)
  have e := gap_inf_right_le (a t) (a (t+10/u.L)) (c.cover w x)
  have e' := (sub_le_gap _ _).trans e
  rw [h.miss k, len_bot, sub_zero, gap, inf_eq_right.mpr
    ((c.day w).trace_mono (antitone_cut (m.fst w) le))] at e'
  refine e'.trans ?_
  dsimp only [a]
  rw [(c.day w).len_trace, (c.day w).len_trace, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((m.destination w).forward.bounds le)
    (c.day w).depth_nn).trans ?_
  rw [c.rate_flag, show (c.day w).depth = u.P from rfl, add_sub_cancel_left]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := scale c.q
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q4 := q2 * ParamV.P u
   let q6 : ℝ := Nat.cast (Param.r u.base)
   let q7 := Real.log q6
   let q8 := HeckeWeil.Money.NormLemma.qp 99 0 * q7
   have q12 := fun (q5 : q8 < 0) => have q11 := (fun (q9 : 0 ≤ q7) => have q10 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q7) q9 :); (HeckeWeil.Money.absurdLe _ _ q10 q5 :) :); (HeckeWeil.Money.refuteLe _ _ q11 :)
   let q14 := q8 ^ HeckeWeil.Money.NormLemma.qp 8 9
   have q18 := fun (q13 : q14 < 0) => have q17 := (fun (q15 : 0 ≤ q8) => have q16 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 8 9) q15 :); (HeckeWeil.Money.absurdLe _ _ q16 q13 :) :); (HeckeWeil.Money.refuteLe _ _ q17 :)
   let q20 := q14⁻¹
   have q24 := fun (q19 : q20 < 0) => have q23 := (fun (q21 : 0 ≤ q14) => have q22 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q14) q21 :); (HeckeWeil.Money.absurdLe _ _ q22 q19 :) :); (HeckeWeil.Money.refuteLe _ _ q23 :)
   let q26 := q20 * q4
   have q31 := fun (q25 : q26 < 0) (q27 : 0 ≤ q4) => have q30 := (fun (q28 : 0 ≤ q20) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q28 q27) q25 :); (HeckeWeil.Money.refuteLe _ _ q30 :)
   let q33 := HeckeWeil.Money.scale 1 q8
   let q34 := HeckeWeil.Money.scale 100 q7
   let q35 : ℝ := Nat.cast u.base.t
   let q36 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q35)
   let q37 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q35
   let q45 := q8⁻¹
   let q46 := q45 * q4
   let q48 := Real.log q35
   let q59 := Real.log q45
   let q60 := Real.log q8
   let q62 := Real.log q20
   let q63 := Real.log q14
   let q66 := HeckeWeil.Money.scale 20480000 q62
   have q67 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q63)
   have q68 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q67
   let q69 := Real.log q7
   let q70 := HeckeWeil.Money.scale 2048000 q69
   let q71 := HeckeWeil.Money.scale 20480000 q60
   let q72 := q70 + q71
   have q73 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q72 _ q68)
   let q74 := HeckeWeil.Money.scale 20480000 (Real.log q4)
   let q75 := Real.log q26
   let q76 := HeckeWeil.Money.scale 20480000 q75
   let q77 := q74 + q76
   let q78 := HeckeWeil.Money.scale 20480000 q59
   let q79 := Real.log q46
   let q80 := HeckeWeil.Money.scale 20480000 q79
   let q81 := q80 + HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q82 := Real.log q37
   let q83 := HeckeWeil.Money.scale 2048000 q82
   let q84 := HeckeWeil.Money.scale 2048000 q48
   let q85 := q83 + q84
   let q86 := q85 + (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q87 := q77 + (q78 + q81) + q86
   have q88 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q73)
   let q89 := HeckeWeil.Money.scale 40960000 q63
   have q90 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q62)
   have q91 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q90
   have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q72 _ q91)
   have q94 := HeckeWeil.Money.payLeft _ _ _ q86 _ (@HeckeWeil.Money.payRight 20480000 _ _ q77 q59 (@HeckeWeil.Money.payLeft 20480000 _ q78 q81 q59 (@HeckeWeil.Money.payLeaf 0 20480000 q59)))
   let q95 := HeckeWeil.Money.scale 40960000 q62
   let q96 := q89 + q95
   let q97 := HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q96
   have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + (q72 + q97)) _ q94
   have q99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 20480000 _ q72 q97 q60 (@HeckeWeil.Money.payRight 20480000 _ q71 q70 q60
     (@HeckeWeil.Money.payLeaf 0 20480000 q60)))
   let q100 := HeckeWeil.Money.scale 0 q59
   let q101 := q77 + (q100 + q81)
   let q102 := q101 + q86
   have q103 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q99)
   have q105 := HeckeWeil.Money.payLeaf 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q105
   have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q106
   let q108 := q70 + HeckeWeil.Money.scale 0 q60
   let q109 := q108 + q97
   have q110 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q107)
   let q111 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q109
   let q112 := q111 + q102
   have q113 := HeckeWeil.Money.payScale 2048000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q112
     (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q109 + q102) 1 q110
   have q114 := HeckeWeil.Money.payLeaf 2048000 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1) _ q114
   have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q115
   have q117 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q116)
   have q118 := HeckeWeil.Money.payScale 2048000 1 q112 (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 4096000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q109 + q102)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q117
   have q120 := HeckeWeil.Money.payLeaf 2048000 2048000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q120
   have q122 := HeckeWeil.Money.payRight _ _ _ q101 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q121)
   have q125 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log 1)
   have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q125
   have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q126
   have q128 := HeckeWeil.Money.payLeft _ _ _ (q101 + (q85 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q127)
   have q130 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q130
   have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q131
   have q133 := HeckeWeil.Money.payRight _ _ _ q101 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q132)
   let q134 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1)) + q109
   let q135 := q101 + (q85 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q136 := HeckeWeil.Money.payScale 2048000 2 (q134 + q135) (q134 + (q101 + (q85 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q134 _ q133)
   have q137 := HeckeWeil.Money.payLeaf 0 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q137
   have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q138
   have q140 := HeckeWeil.Money.payRight _ _ _ q101 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q139)
   have q141 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q136 (HeckeWeil.Money.payRight _ _ _ q134 _ q140)
   have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 2048000 q97 _ q108 _ (@HeckeWeil.Money.payLeft 2048000 _ _ q96 _ (@HeckeWeil.Money.payLeaf 2048000 2048000 _)))
   have q144 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q144
   have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q145
   let q147 := q108 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q96)
   have q148 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q146)
   let q149 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q147
   have q150 := HeckeWeil.Money.payScale 2048000 2 (q149 + q135) (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q147 + q135) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q148
   have q151 := HeckeWeil.Money.payLeaf 6144000 2048000 (Real.log 1)
   have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q151
   have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q152
   have q154 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q153)
   have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q137
   have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q155
   have q157 := HeckeWeil.Money.payRight _ _ _ q101 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q156)
   have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 20480000 q79)
   have q160 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q159)
   let q161 := q85 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q162 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q160)
   let q163 := HeckeWeil.Money.scale 0 q79
   let q164 := q163 + HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q165 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payLeaf 0 20480000 q59)
   have q166 := HeckeWeil.Money.payLeft _ _ _ q161 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q165)
   let q167 := q78 + q164
   have q168 := HeckeWeil.Money.payLeft _ _ _ q167 _ (@HeckeWeil.Money.payLeft 20480000 q74 _ q76 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _))
   have q169 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q168)
   have q170 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q149 _ q166) q169
   have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 20480000 _ q89 q95 q63 (HeckeWeil.Money.payLeaf 20480000 20480000 q63))
   have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q108 _ q172)
   let q174 := HeckeWeil.Money.scale 40960000 (Real.log q4) + q76 + q167 + q161
   let q175 := HeckeWeil.Money.scale 20480000 q63
   let q176 := q175 + q95
   let q177 := HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q176
   let q178 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + (q108 + q177) + q174
   have q179 := HeckeWeil.Money.payScale 2048000 10 q178 (q149 + q174) q63 (HeckeWeil.Money.payLeft _ _ _ q174 _ q173)
   have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 18432000 q108 _ q177 q60 (@HeckeWeil.Money.payRight 18432000 _ _ q70 q60
     (@HeckeWeil.Money.payLeaf 0 18432000 q60)))
   let q181 := HeckeWeil.Money.scale 18432000 q60
   let q182 := q70 + q181
   have q183 := HeckeWeil.Money.payScale 2048000 9 q178 (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + (q182 + q177) + q174) q60 (HeckeWeil.Money.payLeft _ _ _ q174 _ q180)
   have q188 := fun (q184 : 0 ≤ q45) => have q187 := (fun (q185 : q8 < 0) => have q186 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q8) q185 :); (HeckeWeil.Money.absurdLt _ _ q186 q184 :) :);
     (HeckeWeil.Money.refuteLt _ _ q187 :)
   have q194 := fun (q189 : 0 ≤ q46) (q190 : 0 < q4) => have q193 := (fun (q191 : q45 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q191 q190) q189 :); (HeckeWeil.Money.refuteLt _ _ q193 :)
   have q200 := HeckeWeil.Money.payLeaf 2048000 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q201 := HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q176
   let q202 := HeckeWeil.Money.scale 0 q69
   let q203 := q202 + q181
   have q204 := HeckeWeil.Money.payRight 2048000 q201 q177 q203 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) (HeckeWeil.Money.payLeft _ _ _ q176 _ q200)
   have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ q204
   have q206 := HeckeWeil.Money.payLeft _ _ _ q181 _ (HeckeWeil.Money.payLeaf 0 2048000 q69)
   have q207 := HeckeWeil.Money.payLeft 2048000 q203 q182 q177 q69 q206
   have q208 := HeckeWeil.Money.payRight 2048000 (q203 + q177) (q182 + q177)
     (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) q69 q207
   have q209 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q205) (HeckeWeil.Money.payLeft _ _ _ q174 _ q208)
   have q210 := HeckeWeil.Money.payRight _ _ _ q202 _ (HeckeWeil.Money.payLeaf 18432000 2048000 q60)
   let q211 := q202 + q71
   have q212 := HeckeWeil.Money.payLeft 2048000 q203 q211 q201 q60 q210
   have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ q212
   have q218 := fun (q214 : 0 < q45) => have q217 := (fun (q215 : q8 ≤ 0) => have q216 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q8) q215 :); (HeckeWeil.Money.absurdLe _ _ q216 q214 :) :);
     (HeckeWeil.Money.refuteLe _ _ q217 :)
   have q224 := fun (q219 : 0 < q46) (q220 : 0 ≤ q4) => have q223 := (fun (q221 : q45 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q221 q220) q219 :); (HeckeWeil.Money.refuteLe _ _ q223 :)
   have q228 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q62)
   have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q228
   have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q211 _ q229)
   have q231 := HeckeWeil.Money.payLeft _ _ _ (q77 + q167 + q161) _ q230
   have q232 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q231 (@HeckeWeil.Money.payRight 20480000 _ q174 _ _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q168))
   have q233 := HeckeWeil.Money.payLeft _ _ _ q161 _ (@HeckeWeil.Money.payLeft 20480000 q77 _ q167 q75 (@HeckeWeil.Money.payRight 20480000 q76 _ q74 q75 (@HeckeWeil.Money.payLeaf 20480000 20480000 q75)))
   let q234 := HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q175 + q66)
   let q235 := q211 + q234
   let q236 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q235
   have q241 := HeckeWeil.Money.payLeaf 0 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q242 := HeckeWeil.Money.payRight _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q241)
   let q243 := q74 + HeckeWeil.Money.scale 40960000 q75
   let q244 := HeckeWeil.Money.scale 0 q48
   have q245 := HeckeWeil.Money.payLeft _ _ _ (q83 + q244 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q243 _ q242)
   have q246 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payLeaf 0 2048000 q48)
   have q247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q246
   have q248 := HeckeWeil.Money.payRight _ _ _ (q243 + q167) _ q247
   have q249 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q236 _ q245) (HeckeWeil.Money.payRight _ _ _ q236 _ q248)
   have q250 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payLeaf 2048000 2048000 q82)
   have q251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q250
   let q252 := q78 + (q163 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q253 := q243 + q252
   have q254 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q253 _ q251)
   have q257 := HeckeWeil.Money.payLeaf 0 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1
   have q258 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q257
   have q259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q258
   let q260 := HeckeWeil.Money.scale 4096000 q82
   let q261 := q260 + q244
   let q262 := q253 + (q261 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q263 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q259)
   let q264 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q235 + q262
   have q265 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006592332 6931 q264 (q236 + q262) 1 q263
   have q266 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q266
   have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q267
   have q269 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q268)
   let q270 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131846640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q235 + q262
   have q271 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006592332 10000 q264 q270 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q269
   have q272 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065913810000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q273 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q272
   have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q273
   have q275 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q274)
   let q276 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q235 + q262
   have q277 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006591381 10000 q276 q270 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q275
   have q278 := HeckeWeil.Money.payLeaf 0 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1
   have q279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q278
   have q280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q279
   have q281 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q280)
   let q282 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q235 + q262
   have q283 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006591381 6932 q276 q282 1 q281
   have q287 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 9510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q287
   have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q288
   have q290 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q289)
   let q291 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q235
   let q292 := q291 + q262
   have q293 := HeckeWeil.Money.payScale 1000 9510 q292 q282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q290
   have q294 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q130
   have q295 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q294
   have q296 := HeckeWeil.Money.payRight _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q261 _ q295)
   have q297 := HeckeWeil.Money.payScale 1000 4096 q292 (q291 + (q253 + (q261 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q291 _ q296)
   have q298 := HeckeWeil.Money.payRight _ _ _ q260 _ (HeckeWeil.Money.payLeaf 0 2048000 q48)
   have q299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q298
   have q300 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q253 _ q299)
   have q303 := HeckeWeil.Money.payLeft _ _ _ q252 _ (@HeckeWeil.Money.payRight 20480000 q76 _ q74 q75 (@HeckeWeil.Money.payLeaf 20480000 20480000 q75))
   let q304 := q260 + q84
   let q305 := q304 + (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q306 := HeckeWeil.Money.payLeft 20480000 (q77 + q252) q253 q305 q75 q303
   have q307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 20480000 q79)
   have q308 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q78 _ q307)
   have q309 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q308)
   have q312 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeaf 2048000 2048000 q82)
   have q313 := HeckeWeil.Money.payLeft 2048000 q85 q304 (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) q82 q312
   let q314 := q77 + (q78 + (q80 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q315 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q314 _ q313)
   have q316 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payLeaf 0 2048000 q69)
   have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q234 _ q316)
   let q318 := q314 + q86
   have q320 := HeckeWeil.Money.payLeaf 4096000 2048000 (Real.log 1)
   have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q320
   have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q321
   let q323 := q72 + q234
   have q324 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q322)
   have q325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q144
   have q326 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q325
   have q327 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q326)
   let q328 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q323
   have q329 := HeckeWeil.Money.payScale 2048000 2 (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q323 + q318) (q328 + q318) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q327
   have q330 := HeckeWeil.Money.payLeft _ _ _ q86 _ (@HeckeWeil.Money.payRight 2048000 _ _ q77 _ (@HeckeWeil.Money.payRight 2048000 _ q81 q78 _ (@HeckeWeil.Money.payRight 2048000 _ _ q80 _ q241)))
   have q331 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q329 (HeckeWeil.Money.payRight _ _ _ q328 _ q330)
   have q336 := fun (q32 : q33 = q34 → q36 = q37 → 0 < q8 → q7 ≤ q36 → 0 < q37) (q38 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q39 : q37 ≤ q7) (q40 : 0 < q4) (q41 : q7 ≤ q36) (q42 : q36 = q37) (q43 : 0 ≤ q4) (q44 : q26 ≤ q46) (q47 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q48) (q49 : HeckeWeil.Money.scale 9510 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q50 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q51 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q52 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q53 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q54 : Real.log 1 = 0) (q55 : q26 < q46) (q56 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q57 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q58 : q59 = -q60) (q61 : q62 = -q63) (q64 : q33 = q34) => have q93 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q88 (HeckeWeil.Money.payLeft _ _ _ q87 _ q92) (@HeckeWeil.Money.flipEq q62 _ q61) :);
     have q104 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q98 q103 (@HeckeWeil.Money.weakenEq q59 _ q58) :); have q119 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q118 (@HeckeWeil.Money.flipEq _ _ q57) :);
     have q123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q117 (HeckeWeil.Money.payRight _ _ _ q111 _ q122) (@HeckeWeil.Money.flipEq _ _ q56) :); have q124 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q93 q104)
     (HeckeWeil.Money.stepLL _ _ _ q119 q123) :); have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4096000 _) q128 (HeckeWeil.Money.flipEq _ _ q54) :); have q143 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141
     (HeckeWeil.Money.payLeft _ _ _ q135 _ q142) (@HeckeWeil.Money.flipEq _ _ q51) :); have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q150 q154) (HeckeWeil.Money.payRight _ _ _ q149 _ q157)
     (@HeckeWeil.Money.flipEq _ _ q50) :); have q284 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q265 q271 q53) (HeckeWeil.Money.payLt _ _ _ _ _ _ q277 q283 q52) :); have q301 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 2048000 _ _ q291 _ (@HeckeWeil.Money.payRight 2048000 _ _ q253 _ (@HeckeWeil.Money.payRight 2048000 _ _ q261 _ q121))) q300 q47 :); have q302 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q297 q49) q301 :); have q335 := (fun (q65 : 0 ≤ q26) => have q171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q162 q170 (@HeckeWeil.Money.weakenEq q79 _ (@HeckeWeil.Money.DB.mulLogP q45 q4
     (@HeckeWeil.Money.stepLT _ q26 q46 q65 q55))) :); have q195 := (HeckeWeil.Money.protectCut _ q194 (HeckeWeil.Money.stepLL _ _ _ q65 q44) q40 :); have q196 := (HeckeWeil.Money.DB.rpQ _ 8 9 (HeckeWeil.Money.protectCut _ q188 q195) :);
     have q197 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q183 (HeckeWeil.Money.weakenEq _ _ q196) :); have q198 := (HeckeWeil.Money.stepLL _ _ _ q158 (HeckeWeil.Money.stepLL _ _ _ q171 q197) :); have q199 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q129 q143) q198 :); have q225 := (HeckeWeil.Money.protectCut _ q224 (HeckeWeil.Money.stepLT _ _ _ q65 q55) q43 :); have q226 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q218 q225) :);
     have q227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q209 (HeckeWeil.Money.payLeft _ _ _ q174 _ q213) (HeckeWeil.Money.flipEq _ _ q226) :); have q237 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9)
     (HeckeWeil.Money.protectCut _ q218 q225) :); have q238 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q14) q237 :); have q239 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q238 q40) :);
     have q240 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q232 (HeckeWeil.Money.payRight _ _ _ q236 _ q233) (HeckeWeil.Money.flipEq _ _ q239) :); have q255 := (q32 q64 q42 (HeckeWeil.Money.protectCut _ q218 q225) q41 :);
     have q256 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q255) :); have q285 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q254 q256) q284 :); have q286 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q227 q240) q285 :); have q310 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q238 q40) q55 :); have q311 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q291 _ q306) q309 q310 :); have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q315 (HeckeWeil.Money.payLeft _ _ _ q318 _ q317) (@HeckeWeil.Money.Bridge.cmpLe _ q37 q82
     (@HeckeWeil.Money.Bridge.right q37) _ q7 q69 (@HeckeWeil.Money.Bridge.right q7) q255 q39) :); have q332 := (HeckeWeil.Money.stepLL _ _ _ q319 (HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q331 q38) :);
     have q333 := (HeckeWeil.Money.stepLT _ _ _ q302 (HeckeWeil.Money.stepTL _ _ _ q311 q332) :); have q334 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q124 q199) (HeckeWeil.Money.stepTT _ _ _ q286 q333) :);
     (HeckeWeil.Money.crash _ q334 :) :); (HeckeWeil.Money.refuteLe _ _ q335 :)
   let q342 := HeckeWeil.Money.scale 0 q8
   let q343 := HeckeWeil.Money.scale 100 q37
   let q344 := q343 + HeckeWeil.Money.scale 100 q36
   let q345 := q34 + q342 + q344
   have q346 := HeckeWeil.Money.payScale 1 1 q345 (q34 + q33 + q344) q8 (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (@HeckeWeil.Money.payRight 1 _ q33 q34 q8 (@HeckeWeil.Money.payLeaf 0 1 q8)))
   let q347 := HeckeWeil.Money.scale 200 q7 + q342
   have q348 := HeckeWeil.Money.payScale 1 100 q345 (q347 + q344) q7 (@HeckeWeil.Money.payLeft 100 _ _ q344 q7 (@HeckeWeil.Money.payLeft 100 q34 _ q342 q7 (@HeckeWeil.Money.payLeaf 100 100 q7)))
   have q350 := HeckeWeil.Money.payRight _ _ _ q343 _ (HeckeWeil.Money.payLeaf 0 100 q36)
   let q351 := HeckeWeil.Money.scale 0 q36
   have q352 := HeckeWeil.Money.payLeft _ _ _ q351 _ (HeckeWeil.Money.payLeaf 100 100 q37)
   let q354 := HeckeWeil.Money.scale 200 q37 + q351
   have q355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q7) _ (HeckeWeil.Money.payLeaf 0 1 q8)
   have q361 := fun (q337 : q33 = q34) (q338 : q36 = q37) (q339 : 0 < q8) (q340 : q7 ≤ q36) => have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q346 q348 (HeckeWeil.Money.weakenEq _ _ q337) :); have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q347 _ q350) (HeckeWeil.Money.payRight _ _ _ q347 _ q352) (HeckeWeil.Money.weakenEq _ _ q338) :); have q356 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q347 + q354))
     (HeckeWeil.Money.payLeft _ _ _ q354 _ q355) q339 :); have q357 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q7 (@HeckeWeil.Money.payLeft 100 q34 _ q33 q7 (@HeckeWeil.Money.payLeaf 100 100 q7)))
     (@HeckeWeil.Money.payRight 100 _ q344 _ q36 q350) q340 :); have q360 := (fun (q341 : q37 ≤ 0) => have q358 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q37 _ (@HeckeWeil.Money.payRight 100 _ q354 _ q37 q352)
     (@HeckeWeil.Money.payZero 100 _) q341) q357 :); have q359 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q349 q353) (HeckeWeil.Money.stepTL _ _ _ q356 q358) :); (HeckeWeil.Money.crash _ q359 :) :);
     (HeckeWeil.Money.refuteLe _ _ q360 :)
   have q362 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q368 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q372 := fun (q363 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q364 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q366 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q363 :); have q367 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q364 :); have q371 := (fun (q365 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q369 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q368 q365 :); have q370 := (HeckeWeil.Money.stepTT _ _ _ q366 (HeckeWeil.Money.stepTT _ _ _ q367 q369) :);
     (HeckeWeil.Money.crash _ q370 :) :); (HeckeWeil.Money.refuteLt _ _ q371 :)
   have q373 := HeckeWeil.Money.protectCut _ q372 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q374 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q362 2) HeckeWeil.Money.DB.onePos q373
   have q378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q36) _ (HeckeWeil.Money.payLeaf 0 1 q37)
   have q379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q378
   have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q37) _ (HeckeWeil.Money.payLeaf 1 1 q36)
   have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q380
   have q386 := fun (q375 : q36 = q37) (q376 : q36 ≤ q7) => have q382 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q379 q381 (HeckeWeil.Money.flipEq _ _ q375) :); have q385 := (fun (q377 : q7 < q37) => have q383 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q36 q7 q381 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q376) (@HeckeWeil.Money.payLt 0 _ _ _ q7 q37 (@HeckeWeil.Money.payLeft 1 _ _ _ q7
     (@HeckeWeil.Money.payLeaf 1 1 q7)) q379 q377) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q382 q383) :) :); (HeckeWeil.Money.refuteLt _ _ q385 :)
   have q387 := HeckeWeil.Money.NormLemma.ticomm q35 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q388 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q389 := HeckeWeil.Money.DB.rpPos _ q35 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q390 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q35 q35
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q35)))
   have q391 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q390
   have q392 := HeckeWeil.Money.Translate.yes _ _ q391 (Param.r_eq u.base)
   have q393 := HeckeWeil.Money.DB.logPosLe _ _ q389 (HeckeWeil.Money.flipEq _ _ q392)
   have q394 := HeckeWeil.Money.protectCut _ q386 (HeckeWeil.Money.DB.rpLog _ _ _ q387 q388) q393
   have q395 := HeckeWeil.Money.stepTL _ _ _ q389 (HeckeWeil.Money.flipEq _ _ q392)
   have q396 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q6 99))
   have q397 := HeckeWeil.Money.Translate.r_le _ _ _ _ q396 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q398 := HeckeWeil.Money.Translate.yes _ _ q397 (@And.left _ _ (@ParamV.P_bounds u))
   have q399 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q395) q398
   have q400 := HeckeWeil.Money.DB.mulPP _ _ (scale_pos c.q) q399
   have q401 := HeckeWeil.Money.DB.logPosLe _ _ q395 (HeckeWeil.Money.weakenEq _ _ q392)
   have q402 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q6 50) q398
   have q403 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos c.q)) q402
   have q404 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
   have q405 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q406 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q407 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q408 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q406 q407
   have q409 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q405 q408)
   have q410 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q409) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q411 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q410
   have q412 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q413 := HeckeWeil.Money.NormLemma.tr _ _ _ q404 (HeckeWeil.Money.NormLemma.tr _ _ _ q411 q412)
   have q414 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q413
   have q415 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q414
   have q416 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
   have q417 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q8 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _))
   have q418 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q417
   have q419 := HeckeWeil.Money.NormLemma.tr _ (10 * (q7 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (ParamV.L u)) q418
   have q420 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q415 q416) q419
   let q421 := q45 * q2
   have q422 := HeckeWeil.Money.NormLemma.tiass' (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.NormLemma.qp 9 0) q421
   have q423 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul (HeckeWeil.Money.NormLemma.qp 0 9 * HeckeWeil.Money.NormLemma.qp 9 0) 1 q421 q421 (HeckeWeil.Money.NormLemma.qp_mul 0 9 9 0 0 0 rfl) (HeckeWeil.Money.NormLemma.rr q421)
   have q424 := HeckeWeil.Money.NormLemma.tr (HeckeWeil.Money.NormLemma.qp 0 9 * HeckeWeil.Money.NormLemma.qp 9 0 * q421) (1 * q421) q421 q423 (HeckeWeil.Money.NormLemma.ti1' q421)
   have q425 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q2 _)
     (@HeckeWeil.Money.NormLemma.tiass _ q45 q2))) (HeckeWeil.Money.NormLemma.tr _ _ _ q422 q424)
   have q426 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q2 _) q425
   have q427 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.tr _ _ _ q420 q426)
   have q428 := HeckeWeil.Money.NormLemma.tr _ _ _ q427 (@HeckeWeil.Money.NormLemma.tr _ _ q46 (@HeckeWeil.Money.NormLemma.ticomm _ q421) (@HeckeWeil.Money.NormLemma.tiass q45 q2 _))
   have q429 := HeckeWeil.Money.Translate.rdiv (Nat.cast 9) (10 ^ 1)
   have q430 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q410
   have q431 := HeckeWeil.Money.NormLemma.tr _ _ _ q430 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
   have q432 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q429 q431)
   have q433 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q8 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _)) q432
   have q434 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q433)
   have q435 := HeckeWeil.Money.NormLemma.tr _ _ _ q434 (HeckeWeil.Money.NormLemma.ticomm q4 q20)
   have q436 := HeckeWeil.Money.Translate.rdiv q4 (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.9)
   have q437 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q4 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q7 * 100) 0.9))) _ q436 q435
   have q440 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q441 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q440
   have q442 := HeckeWeil.Money.NormLemma.tr _ _ _ q441 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q443 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q442
   have q444 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q443) (HeckeWeil.Money.NormLemma.rr q35)
   have q445 := HeckeWeil.Money.Translate.yes _ _ q444 (Param.t_big u.base)
   have q446 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q445
   have q447 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q448 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q452 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q362 2) HeckeWeil.Money.DB.onePos q373) (@HeckeWeil.Money.stepTL _ _ q35
     (@Real.exp_pos _) q445)
   have q453 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q37) _ _ _ (HeckeWeil.Money.Bridge.right q7) q452 q394
   have q455 := fun (q1 : @Not (@LE.le ℝ _ (ParamV.P u * (q2 * 0.1 * (10 / ParamV.L u))) (@HDiv.hDiv ℝ ℝ ℝ _ q4 (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.9)))) => have q438 := (HeckeWeil.Money.Translate.no _ _
     (HeckeWeil.Money.Translate.r_le _ _ _ _ q428 q437) q1 :); have q439 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.refuteLe _ _ q438) :); have q449 := (HeckeWeil.Money.protectCut _ q336
     (HeckeWeil.Money.protectCut _ q361) q374 q394 q400 q401 (HeckeWeil.Money.DB.rpLog _ _ _ q387 q388) q403 q439 q446 q447 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
     (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (HeckeWeil.Money.refuteLe _ _ q438) (@Real.log_exp _) q448 (Real.log_inv q8) (Real.log_inv q14)
     (HeckeWeil.Money.DB.mulScale 99 0 q7) :); have q450 := (HeckeWeil.Money.protectCut _ q24 (HeckeWeil.Money.protectCut _ q31 q449 q403) :); have q451 := (HeckeWeil.Money.protectCut _ q12 (HeckeWeil.Money.protectCut _ q18 q450) :);
     (HeckeWeil.Money.badPair _ _ q451 (HeckeWeil.Money.relax _ _ q453) :)
   exact Classical.byContradiction q455)

lemma leakage (a) :
    Leakage u.base (scale c.q * u.P) ((c.day w).iris (m.fst w)) ((c.day w).iris (m.snd w))
      (c.wind w a) (m.col c.dive_nn w) where
  nonneg := by (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                have q7 := fun (q2 : ParamV.P u * scale c.q < 0) (q3 : 0 ≤ ParamV.P u) => have q6 := (fun (q4 : 0 ≤ scale c.q) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q3 q4) q2 :); (HeckeWeil.Money.refuteLe _ _ q6 :)
                have q9 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                have q10 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                  (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                have q11 := HeckeWeil.Money.Translate.r_le _ _ _ _ q10 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                have q12 := HeckeWeil.Money.Translate.yes _ _ q11 (@And.left _ _ (@ParamV.P_bounds u))
                have q15 := fun (q1 : ¬0 ≤ scale c.q * ParamV.P u) => have q8 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
                  (@HeckeWeil.Money.NormLemma.ticomm _ _)) q1) :); have q13 := (HeckeWeil.Money.protectCut _ q7 q8 (HeckeWeil.Money.stepLL _ _ _ q9 q12) :); (HeckeWeil.Money.badPair _ _ q13 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :)
                exact Classical.byContradiction q15)
  auto := (c.wind w a).embed
  tail_f := ((m.destination w).forward.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := @HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.5
                                                       let q3 := Real.log (Nat.cast (Param.r u.base))
                                                       let q4 := HeckeWeil.Money.scale 0 q3
                                                       let q5 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                       let q6 := HeckeWeil.Money.scale 1 q5
                                                       let q7 := q4 + q6
                                                       let q8 : ℝ := Nat.cast u.base.t
                                                       let q9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                                                       let q10 := HeckeWeil.Money.scale 100 q9
                                                       let q11 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                                                       let q12 := HeckeWeil.Money.scale 100 q11
                                                       let q13 := q10 + q12
                                                       let q14 := q7 + q13
                                                       let q15 := HeckeWeil.Money.scale 100 q3 + q6
                                                       have q16 := HeckeWeil.Money.payScale 1 100 q14 (q15 + q13) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                       let q17 := q4 + HeckeWeil.Money.scale 2 q5
                                                       have q18 := HeckeWeil.Money.payScale 1 1 q14 (q17 + q13) q5 (@HeckeWeil.Money.payLeft 1 q7 _ q13 q5 (@HeckeWeil.Money.payRight 1 q6 _ q4 q5 (@HeckeWeil.Money.payLeaf 1 1 q5)))
                                                       have q19 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                       have q20 := HeckeWeil.Money.NormLemma.ticomm q8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q21 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q22 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q20 q21)
                                                       let q23 := HeckeWeil.Money.scale 0 q9
                                                       have q24 := HeckeWeil.Money.payLeft 100 q23 q10 q12 q9 (HeckeWeil.Money.payLeaf 0 100 q9)
                                                       let q25 := HeckeWeil.Money.scale 200 q11
                                                       have q26 := HeckeWeil.Money.payRight 100 q12 q25 q23 q11 (HeckeWeil.Money.payLeaf 100 100 q11)
                                                       have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q17 _ q24) (HeckeWeil.Money.payRight _ _ _ q17 _ q26) q22
                                                       have q28 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q16 q18 q19) q27
                                                       have q33 := fun (q29 : q5 ^ HeckeWeil.Money.NormLemma.qp 0 1 < 0) => have q32 := (fun (q30 : 0 ≤ q5) => have q31 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 1) q30 :);
                                                         (HeckeWeil.Money.absurdLe _ _ q31 q29 :) :); (HeckeWeil.Money.refuteLe _ _ q32 :)
                                                       have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have q35 := HeckeWeil.Money.Translate.rdiv (Nat.cast 5) (10 ^ 1)
                                                       have q36 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                       have q37 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                       have q38 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                       have q39 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q37 q38
                                                       have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q36 q39)
                                                       have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q40) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                       have q42 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) q41
                                                       have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ q42 (HeckeWeil.Money.NormLemma.qp_mul 4 0 0 9 0 1 rfl)
                                                       have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 5 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q35 q43)
                                                       have q45 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q44
                                                       have q46 := HeckeWeil.Money.Translate.r_le _ q2 _ _ (HeckeWeil.Money.NormLemma.rr 0) q45
                                                       have q48 := HeckeWeil.Money.payRight _ _ _ q4 _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                       let q49 := q23 + q25
                                                       have q51 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q52 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                       have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q8)))
                                                       have q54 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q52 q53) (Param.r_eq u.base)
                                                       have q55 := HeckeWeil.Money.DB.logPosLe _ _ q51 (HeckeWeil.Money.flipEq _ _ q54)
                                                       have q56 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ q49 q7 q11 q26) (@HeckeWeil.Money.payLeft 100 q7 q15 _ q3 (@HeckeWeil.Money.payLeft 100 q4 _ q6 q3
                                                         (@HeckeWeil.Money.payLeaf 0 100 q3))) q55
                                                       have q65 := fun (q57 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q58 : HeckeWeil.Money.scale 10000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q60 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                         (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q57 :); have q61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                         (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 0 48045692 _))) q58 :); have q64 := (fun (q59 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q62 := (HeckeWeil.Money.stepTL _ _ _ q61
                                                         (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q59) :);
                                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q60 q62) :) :); (HeckeWeil.Money.refuteLe _ _ q64 :)
                                                       have q66 := HeckeWeil.Money.protectCut _ q65 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                       have q67 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                         (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have q68 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q67
                                                       have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q68 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q69
                                                       have q71 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q70) (HeckeWeil.Money.NormLemma.rr q8)
                                                       have q72 := HeckeWeil.Money.Translate.yes _ _ q71 (Param.t_big u.base)
                                                       have q73 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q72
                                                       have q74 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 (q15 + (q23 + q12))) (HeckeWeil.Money.payRight _ _ _ q15 _ q24) (HeckeWeil.Money.DB.mulPP _ _ q66 q73)
                                                       have q77 := fun (q1 : ¬0 ≤ q2) => have q47 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q46 q1) :); have q50 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                         (HeckeWeil.Money.payLeft _ _ _ q49 _ q48) (HeckeWeil.Money.payZero 1 (q7 + q49)) (HeckeWeil.Money.protectCut _ q33 q47) :); have q75 := (HeckeWeil.Money.stepTT _ _ _ q50
                                                         (HeckeWeil.Money.stepLT _ _ _ q56 q74) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q28 q75) :)
                                                       exact Classical.byContradiction q77)))
  tail_n := ((m.destination w).back.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := @HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.5
                                                       let q3 := Real.log (Nat.cast (Param.r u.base))
                                                       let q4 := HeckeWeil.Money.scale 0 q3
                                                       let q5 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                       let q6 := HeckeWeil.Money.scale 1 q5
                                                       let q7 := q4 + q6
                                                       let q8 : ℝ := Nat.cast u.base.t
                                                       let q9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                                                       let q10 := HeckeWeil.Money.scale 100 q9
                                                       let q11 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                                                       let q12 := HeckeWeil.Money.scale 100 q11
                                                       let q13 := q10 + q12
                                                       let q14 := q7 + q13
                                                       let q15 := HeckeWeil.Money.scale 100 q3 + q6
                                                       have q16 := HeckeWeil.Money.payScale 1 100 q14 (q15 + q13) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                       let q17 := q4 + HeckeWeil.Money.scale 2 q5
                                                       have q18 := HeckeWeil.Money.payScale 1 1 q14 (q17 + q13) q5 (@HeckeWeil.Money.payLeft 1 q7 _ q13 q5 (@HeckeWeil.Money.payRight 1 q6 _ q4 q5 (@HeckeWeil.Money.payLeaf 1 1 q5)))
                                                       have q19 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                       have q20 := HeckeWeil.Money.NormLemma.ticomm q8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q21 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q22 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q20 q21)
                                                       let q23 := HeckeWeil.Money.scale 0 q9
                                                       have q24 := HeckeWeil.Money.payLeft 100 q23 q10 q12 q9 (HeckeWeil.Money.payLeaf 0 100 q9)
                                                       let q25 := HeckeWeil.Money.scale 200 q11
                                                       have q26 := HeckeWeil.Money.payRight 100 q12 q25 q23 q11 (HeckeWeil.Money.payLeaf 100 100 q11)
                                                       have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q17 _ q24) (HeckeWeil.Money.payRight _ _ _ q17 _ q26) q22
                                                       have q28 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q16 q18 q19) q27
                                                       have q33 := fun (q29 : q5 ^ HeckeWeil.Money.NormLemma.qp 0 1 < 0) => have q32 := (fun (q30 : 0 ≤ q5) => have q31 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 1) q30 :);
                                                         (HeckeWeil.Money.absurdLe _ _ q31 q29 :) :); (HeckeWeil.Money.refuteLe _ _ q32 :)
                                                       have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have q35 := HeckeWeil.Money.Translate.rdiv (Nat.cast 5) (10 ^ 1)
                                                       have q36 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                       have q37 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                       have q38 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                       have q39 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q37 q38
                                                       have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q36 q39)
                                                       have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q40) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                       have q42 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) q41
                                                       have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ q42 (HeckeWeil.Money.NormLemma.qp_mul 4 0 0 9 0 1 rfl)
                                                       have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 5 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q35 q43)
                                                       have q45 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q44
                                                       have q46 := HeckeWeil.Money.Translate.r_le _ q2 _ _ (HeckeWeil.Money.NormLemma.rr 0) q45
                                                       have q48 := HeckeWeil.Money.payRight _ _ _ q4 _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                       let q49 := q23 + q25
                                                       have q51 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q52 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                       have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q8)))
                                                       have q54 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q52 q53) (Param.r_eq u.base)
                                                       have q55 := HeckeWeil.Money.DB.logPosLe _ _ q51 (HeckeWeil.Money.flipEq _ _ q54)
                                                       have q56 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ q49 q7 q11 q26) (@HeckeWeil.Money.payLeft 100 q7 q15 _ q3 (@HeckeWeil.Money.payLeft 100 q4 _ q6 q3
                                                         (@HeckeWeil.Money.payLeaf 0 100 q3))) q55
                                                       have q65 := fun (q57 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q58 : HeckeWeil.Money.scale 10000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q60 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                         (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q57 :); have q61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                         (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 0 48045692 _))) q58 :); have q64 := (fun (q59 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q62 := (HeckeWeil.Money.stepTL _ _ _ q61
                                                         (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q59) :);
                                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q60 q62) :) :); (HeckeWeil.Money.refuteLe _ _ q64 :)
                                                       have q66 := HeckeWeil.Money.protectCut _ q65 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                       have q67 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                         (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have q68 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q67
                                                       have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q68 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q69
                                                       have q71 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q70) (HeckeWeil.Money.NormLemma.rr q8)
                                                       have q72 := HeckeWeil.Money.Translate.yes _ _ q71 (Param.t_big u.base)
                                                       have q73 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q72
                                                       have q74 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 (q15 + (q23 + q12))) (HeckeWeil.Money.payRight _ _ _ q15 _ q24) (HeckeWeil.Money.DB.mulPP _ _ q66 q73)
                                                       have q77 := fun (q1 : ¬0 ≤ q2) => have q47 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q46 q1) :); have q50 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                         (HeckeWeil.Money.payLeft _ _ _ q49 _ q48) (HeckeWeil.Money.payZero 1 (q7 + q49)) (HeckeWeil.Money.protectCut _ q33 q47) :); have q75 := (HeckeWeil.Money.stepTT _ _ _ q50
                                                         (HeckeWeil.Money.stepLT _ _ _ q56 q74) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q28 q75) :)
                                                       exact Classical.byContradiction q77)))
  center := (m.destination w).center (c.day w).grade
  integrable := m.col_int ..
  shield t ht := by
    rw [(c.day w).cut_iris, (c.day w).cut_iris]
    obtain ⟨x,k⟩ := m.shield w t ht
    exact ⟨Chi.len_sum_through (Y := F (c.day w).bar.Cut) (c.day w).grade
      ((m.destination w).compl t), _, c.cover_fixed w a x, k⟩

end Duo
end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
