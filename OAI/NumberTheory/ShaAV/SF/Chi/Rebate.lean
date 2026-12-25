-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Chi.Pair
public import OAI.NumberTheory.ShaAV.SF.Activation.Dawn
public import OAI.NumberTheory.ShaAV.SF.Activation.Interest
import OAI.NumberTheory.ShaFiniteness.FS.Exact
public import OAI.NumberTheory.ShaFiniteness.Chi.Rebate

/- Modified from ShaFiniteness.Chi.Rebate; see also credits in ShaFiniteness. -/

/-!
# Old-window overlap rebate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open scoped BigOperators

namespace Activation.SceneV
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open MeasureTheory

abbrev initial := c.P.can (actSlot c.q).width

lemma solvent {X : c.S.states} (hx : c.S.Cheap X) :
    0 ≤ c.initial.deg (c.S.realize c.slot X) := by
  have h := c.S.valid_nil.deg hx.nice.toFine c.slot
  rw [c.S.tape.deg_nil, hx.raw.ht, neg_zero, mul_zero, WithBot.coe_zero] at h
  exact h

namespace Duo
variable {c} (m : c.Duo) {r : ℝ} (hr : 0 ≤ r) (w : FinEmb d.K d.arena.p)

/-- Colength on the old bar, measured on the fixed pair of cuts. -/
def col (t : ℝ) : ℝ := gap ⊤ ((c.dawn w hr).trace (cut m.src t) ⊔
  (c.dawn w hr).trace (cut m.dst (-t)))

lemma col_nonneg (t) : 0 ≤ m.col hr w t := gap_nonneg ..

lemma col_int : IntegrableOn (m.col hr w) (band u.base) := by
  let e := c.dawn w hr
  refine (gap_cadd_clip (e.iris m.src) (e.iris m.dst) (scope_pos u.base).le).1.congr_fun
    (fun t _ => ?_) measurableSet_Icc
  dsimp only
  rw [e.cut_iris, e.cut_iris]
  exact (Chi.gap_eq_overlap (Y := F e.bar.Cut) e.grade (m.source.compl t)).symm

lemma col_ave (t) :
    (𝔼 w, m.col hr w t) ≤ c.initial.mass := by
  refine c.initial.rebate_patch (m.source.compl t) ?_ ?_ d.arena.p r
  · rw [src, showFlag, (c.S.embed_realize _).toPush.cut_push]
    exact c.solvent (c.cheap_marker _ t)
  · rw [dst, showFlag, (c.S.embed_realize _).toPush.cut_push]
    exact c.solvent (m.cheapNeg _)

lemma col_dest (t) :
    gap ⊤ ((c.dawn w hr).trace (cut (m.fst w) t) ⊔
      (c.dawn w hr).trace (cut (m.snd w) (-t))) = m.col hr w t := by
  let e := c.dawn w hr
  have h : ∀ σ, m.g w σ ∈ e.safe := fun _ => trivial
  rw [← e.cut_iris, ← e.cut_iris, fst, snd, e.iris_route h, e.iris_route h, cut_warpIso,
      cut_warpIso, e.cut_iris, e.cut_iris]
  let j := warpIso (e.see (d.script.gates (m.g w)))
  have h := j.embed
  rw [← h.sup, ← h.top, h.gap_eq, one_mul]
  rfl

lemma leak_ave (low : c.initial.mass ≤ scale c.q * u.L ^ 4) :
    (𝔼 w, u.L * leak u.base (m.col hr w)) ≤ scale c.q * u.X ^ 10 := by
  simp only [Finset.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc, leak,
    ← integral_finsetSum _ (fun w _ => m.col_int hr w), ← integral_div]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_finsetSum _ (fun w _ => m.col_int hr w)).div_const _)
    (integrable_const (scale c.q * u.L ^ 4)) measurableSet_Icc ?_)
      u.L_pos.le).trans ?_
  · intro t _
    simpa [Finset.expect_eq_sum_div_card] using (m.col_ave hr t).trans low

  · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := scope u.base
     let q3 := scale c.q
     let q4 := ParamV.L u * (max (q2 - -q2) 0 * (q3 * ParamV.L u ^ 4))
     let q5 : ℝ := Nat.cast (Param.r u.base)
     let q6 := q5 ^ 10
     let q7 := HeckeWeil.Money.scale 70983680 (Real.log q6)
     let q8 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log 1) + q7
     let q9 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q8
     let q10 := Real.log q5
     have q11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 709836800 q10)
     have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1) _ q11
     let q13 := Real.log (q6 * q3)
     let q14 := HeckeWeil.Money.scale 70983680 q13
     let q15 := HeckeWeil.Money.scale 70983680 (Real.log q3)
     let q16 := Real.log q10
     let q17 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 q16
     let q18 := q15 + q17
     let q19 := q14 + q18
     let q20 := HeckeWeil.Money.NormLemma.qp 99 0 * q10
     let q21 := Real.log q20
     let q22 := HeckeWeil.Money.scale 291033088 q21
     let q23 := q20 ^ 4
     let q24 := Real.log q23
     let q25 := HeckeWeil.Money.scale 70983680 q24
     let q26 := HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q25
     let q27 := q22 + q26
     let q28 := q19 + q27
     have q29 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q9 _ q12)
     let q30 := q20 ^ HeckeWeil.Money.NormLemma.qp 0 9
     let q31 := Real.log q30
     let q32 := HeckeWeil.Money.scale 70983680 q31
     let q33 := q30 + q30
     let q34 := max q33 0
     let q35 := q34 * q10
     let q36 := HeckeWeil.Money.scale 70983680 (Real.log q35)
     let q37 := Real.log q34
     let q38 := q36 + HeckeWeil.Money.scale 70983680 q37
     let q39 := q32 + q38
     let q40 := q3 * q35
     let q41 := HeckeWeil.Money.scale 70983680 (Real.log q40)
     let q42 := q23 * q40
     let q43 := Real.log q42
     let q44 := HeckeWeil.Money.scale 70983680 q43
     let q45 := HeckeWeil.Money.NormLemma.qp 99 0 * q42
     let q46 := Real.log q45
     let q47 := q41 + (q44 + HeckeWeil.Money.scale 70983680 q46)
     let q48 := q39 + q47
     let q49 : ℝ := Nat.cast u.base.t
     let q50 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q49
     let q51 := Real.log q50
     let q52 := HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log q49)
     let q53 := HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 q51 + q52
     let q54 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q53
     let q55 := q48 + (q54 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 362016768 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q56 := HeckeWeil.Money.scale 0 q10 + HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q57 := HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + q56
     let q58 := HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + (HeckeWeil.Money.scale 709836800 q10 + HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     let q59 := q58 + q9 + q28 + q55
     have q60 := HeckeWeil.Money.payScale 70983680 10 (q57 + q9 + q28 + q55) q59 q10 (HeckeWeil.Money.payLeft _ _ _ q55 _ q29)
     have q61 := HeckeWeil.Money.payLeaf 70983680 70983680 (Real.log q6)
     have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log 1)) _ q61
     have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q62
     have q64 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q57 _ q63)
     have q65 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q5 10)
     have q66 := HeckeWeil.Money.payLe _ _ _ _ _ _ q60 (HeckeWeil.Money.payLeft _ _ _ q55 _ q64) q65
     have q67 := HeckeWeil.Money.payRight _ _ _ q19 _ (@HeckeWeil.Money.payRight 70983680 _ q26 q22 q24 (@HeckeWeil.Money.payRight 70983680 _ q25 _ q24 (@HeckeWeil.Money.payLeaf 0 70983680 q24)))
     let q68 := HeckeWeil.Money.scale 141967360 (Real.log q6)
     let q69 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log 1) + q68)
     let q70 := q57 + q69
     have q71 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q70 _ q67)
     let q72 := HeckeWeil.Money.scale 0 q24
     let q73 := HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q72
     have q74 := HeckeWeil.Money.payLeft _ _ _ q73 _ (HeckeWeil.Money.payLeaf 291033088 283934720 q21)
     have q75 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q74)
     let q76 := HeckeWeil.Money.scale 574967808 q21
     let q77 := q19 + (q76 + q73)
     let q78 := q70 + q77 + q55
     have q79 := HeckeWeil.Money.payScale 70983680 4 (q70 + (q19 + (q22 + q73)) + q55) q78 q21 (HeckeWeil.Money.payLeft _ _ _ q55 _ q75)
     have q80 := HeckeWeil.Money.payLe _ _ _ _ _ _ q71 q79 (@HeckeWeil.Money.weakenEq q24 _ (@HeckeWeil.Money.DB.powLog q20 4))
     have q81 := HeckeWeil.Money.payLeft _ _ _ q77 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q57 q69 _
       (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q56 _
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q82 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1 + q56
     let q83 := q82 + q69 + q77
     let q84 := q83 + q55
     have q85 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561288364032 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q84 q78 1
       (HeckeWeil.Money.payLeft _ _ _ q55 _ q81)
     have q86 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561288364032 241544946431584811901758748540622565561288364032
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q10) _ q86
     have q88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1) _ q87
     have q89 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payLeft _ _ _ q69 _ q88)
     have q90 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561288364032 1 q84
       (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1 + (HeckeWeil.Money.scale 0 q10 + HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q69 + q77 + q55)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q55 _ q89)
     have q91 := HeckeWeil.Money.payLe _ _ _ _ _ _ q85 q90 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q92 := HeckeWeil.Money.stepLL _ _ _ q66 (HeckeWeil.Money.stepLL _ _ _ q80 q91)
     have q93 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561288364032 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q94 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q93
     have q95 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q94)
     have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q89) (HeckeWeil.Money.payRight _ _ _ q83 _ q95) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q97 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 241544946431584811901758748540622565560926347264
       (Real.log 1)
     have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q97)
     have q99 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q98)
     let q100 := q48 + (q54 + (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 362016768 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q101 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 241544946431584811901758748540622565560926347264 _) (HeckeWeil.Money.payLeft _ _ _ q100 _ q99) (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q102 := HeckeWeil.Money.payRight _ _ _ q19 _ (@HeckeWeil.Money.payRight 362016768 _ q73 q76 _ (@HeckeWeil.Money.payLeft 362016768 _ _ q72 _ (@HeckeWeil.Money.payLeaf 0 362016768 _)))
     let q103 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198145366222 (Real.log 1) + q68
     let q104 := q82 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q103)
     have q105 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q102)
     have q106 := HeckeWeil.Money.payLeaf 362016768 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q106
     have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q107
     have q109 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q108)
     let q110 := q19 + (q76 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q72))
     let q111 := q104 + q110
     let q112 := q54 + (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q113 := q48 + q112
     let q114 := q111 + q113
     have q115 := HeckeWeil.Money.payScale 362016768 1 (q111 + q100) q114 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q111 _ q109)
     have q116 := HeckeWeil.Money.payLeaf 362016768 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q116
     have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q117
     have q119 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q118)
     have q120 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q115 (HeckeWeil.Money.payRight _ _ _ q111 _ q119)
     have q121 := HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q120 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have q122 := HeckeWeil.Money.stepLL _ _ _ q96 (HeckeWeil.Money.stepLL _ _ _ q101 q121)
     have q123 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q124 := HeckeWeil.Money.payRight _ _ _ q82 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q123)
     have q125 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q124)
     have q126 := HeckeWeil.Money.payScale 362016768 2 q114 (q82 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q103) + q110 + q113) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q125
     have q127 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198145366222 362016768 (Real.log 1)
     have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q127)
     have q129 := HeckeWeil.Money.payLeft _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q128)
     have q130 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q126 (HeckeWeil.Money.payLeft _ _ _ q113 _ q129)
     have q131 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q111 _ q119) q130 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q132 := HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payRight 70983680 _ _ q41 q46 (@HeckeWeil.Money.payRight 70983680 _ _ q44 q46 (@HeckeWeil.Money.payLeaf 0 70983680 q46)))
     let q133 := q82 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 (Real.log 1) + q68))
     have q134 := HeckeWeil.Money.payRight _ _ _ (q133 + q110) _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q132)
     have q135 := HeckeWeil.Money.payLeaf 0 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q136 := HeckeWeil.Money.payRight _ _ _ q76 _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q135)
     have q137 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q136)
     let q138 := HeckeWeil.Money.scale 0 q46
     let q139 := q41 + (q44 + q138)
     let q140 := q39 + q139 + q112
     have q141 := HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payRight 70983680 _ _ q41 q43 (@HeckeWeil.Money.payLeft 70983680 q44 _ q138 q43 (@HeckeWeil.Money.payLeaf 70983680 70983680 q43)))
     let q142 := q76 + (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q72)
     have q143 := HeckeWeil.Money.payRight _ _ _ (q133 + (q19 + q142)) _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q141)
     have q144 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q140 _ q137) q143
     have q145 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q5 5) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
     have q146 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q147 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
     have q148 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q149 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q150 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q151 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q149 q150
     have q152 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q148 q151)
     have q153 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q152) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q154 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q153
     have q155 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ q147 (HeckeWeil.Money.NormLemma.tr _ _ _ q154 q155)
     have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q156
     have q158 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q20 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q10 _)) q157
     have q159 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q158 (@HeckeWeil.Money.NormLemma.tr _ _ q30 (@HeckeWeil.Money.NormLemma.co _ _ _ (@HeckeWeil.Money.NormLemma.co _ _ q30 q158)) (@HeckeWeil.Money.NormLemma.nene q30))
     let q160 := @HPow.hPow ℝ ℝ ℝ _ (q10 * 100) 0.1
     have q161 := HeckeWeil.Money.NormLemma.tr _ (q160 + - -q160) _ (HeckeWeil.Money.Translate.rsub q2 (-q2)) q159
     have q162 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q161 (HeckeWeil.Money.NormLemma.rr 0)
     have q163 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q20 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q10 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
     have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ q163 (HeckeWeil.Money.NormLemma.rpnat q20 3)
     have q165 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q10 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.L u) 4) q164
     have q166 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q165
     have q167 := HeckeWeil.Money.NormLemma.tr _ _ _ q166 (HeckeWeil.Money.NormLemma.ticomm q3 q23)
     have q168 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q162 q167
     have q169 := HeckeWeil.Money.NormLemma.tr _ _ _ q168 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q34 _) (@HeckeWeil.Money.NormLemma.tiass q23 q3 q34))
     have q170 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q20 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q10 _)) q169
     have q171 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
     have q172 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q10 _) (@HeckeWeil.Money.NormLemma.tr _ _ q42 (@HeckeWeil.Money.NormLemma.tiass q23 _ q10) (@HeckeWeil.Money.NormLemma.co₂ _ q23 q23 _ q40
       (@HeckeWeil.Money.NormLemma.rr q23) (@HeckeWeil.Money.NormLemma.tiass q3 q34 q10)))
     have q173 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q171 q172
     have q174 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q10 _) q173
     have q175 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 10)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 10) (@HeckeWeil.Money.NormLemma.tr _ _ q6
       (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 9)) (@HeckeWeil.Money.NormLemma.rpnat q5 9))
     have q176 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q175
     have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ q176 (HeckeWeil.Money.NormLemma.ticomm q3 q6)
     have q178 := HeckeWeil.Money.Translate.r_le q4 _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q170 q174) q177
     let q182 := HeckeWeil.Money.scale 0 (Real.log q3) + q17
     have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 (Real.log 1)) _ q61
     have q184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q183
     have q185 := HeckeWeil.Money.payLeft _ _ _ (q14 + q182 + q142) _ (HeckeWeil.Money.payRight _ _ _ q82 _ q184)
     let q186 := q39 + (q41 + (HeckeWeil.Money.scale 141967360 q43 + q138)) + q112
     have q187 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeaf 0 70983680 (Real.log q3))
     have q188 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q187)
     have q189 := HeckeWeil.Money.payLeft _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q188)
     have q190 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q185) q189
     let q191 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 (Real.log 1) + q7
     let q192 := q82 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q191)
     have q193 := HeckeWeil.Money.payRight _ _ _ q192 _ (@HeckeWeil.Money.payLeft 70983680 _ _ q142 q13 (@HeckeWeil.Money.payLeft 70983680 q14 _ q182 q13 (@HeckeWeil.Money.payLeaf 70983680 70983680 q13)))
     have q194 := HeckeWeil.Money.DB.rpPos _ q49 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q195 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q49 q49
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q49)))
     have q196 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q195
     have q197 := HeckeWeil.Money.Translate.yes _ _ q196 (Param.r_eq u.base)
     have q198 := HeckeWeil.Money.stepTL _ _ _ q194 (HeckeWeil.Money.flipEq _ _ q197)
     have q199 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 10 q198) (scale_pos c.q)
     have q200 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q199)
     have q201 := HeckeWeil.Money.payLe _ _ _ _ _ _ q190 (HeckeWeil.Money.payLeft _ _ _ q186 _ q193) q200
     let q203 := HeckeWeil.Money.scale 141967360 q13
     let q204 := q203 + q182
     have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 70983680 q24)
     have q206 := HeckeWeil.Money.payRight _ _ _ q204 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q205)
     have q207 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q206)
     have q208 := HeckeWeil.Money.payLeft _ _ _ q112 _ (@HeckeWeil.Money.payRight 70983680 q139 _ q39 _ (@HeckeWeil.Money.payLeft 70983680 q41 _ _ _ (@HeckeWeil.Money.payLeaf 70983680 70983680 _)))
     let q209 := q76 + (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q25)
     have q210 := HeckeWeil.Money.payRight _ _ _ (q192 + (q204 + q209)) _ q208
     have q215 := fun (q211 : 0 < q45) => have q214 := (fun (q212 : q42 ≤ 0) => have q213 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q42) q212 :); (HeckeWeil.Money.absurdLe _ _ q213 q211 :) :);
       (HeckeWeil.Money.refuteLe _ _ q214 :)
     have q219 := HeckeWeil.Money.payLeft _ _ _ q140 _ (@HeckeWeil.Money.payRight 70983680 _ _ q192 _ (@HeckeWeil.Money.payLeft 70983680 q204 _ q209 _ (@HeckeWeil.Money.payRight 70983680 q182 q18 q203 _ q187)))
     have q220 := HeckeWeil.Money.payLeft _ _ _ q139 _ (@HeckeWeil.Money.payRight 70983680 q38 _ q32 _ (@HeckeWeil.Money.payLeft 70983680 q36 _ _ _ (@HeckeWeil.Money.payLeaf 70983680 70983680 _)))
     let q221 := q192 + (q203 + q18 + q209)
     have q222 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q220)
     have q228 := fun (q223 : 0 < q42) (q224 : 0 ≤ q23) => have q227 := (fun (q225 : q40 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q224 q225) q223 :); (HeckeWeil.Money.refuteLe _ _ q227 :)
     have q232 := HeckeWeil.Money.payLeft _ _ _ q139 _ (@HeckeWeil.Money.payRight 70983680 q38 _ q32 q37 (@HeckeWeil.Money.payRight 70983680 _ _ q36 q37 (@HeckeWeil.Money.payLeaf 70983680 70983680 q37)))
     have q233 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q232)
     have q234 := HeckeWeil.Money.payLeft _ _ _ q209 _ (@HeckeWeil.Money.payRight 70983680 q18 _ q203 q16 (@HeckeWeil.Money.payRight 70983680 q17 _ q15 q16
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 70983680 q16)))
     let q235 := q36 + HeckeWeil.Money.scale 141967360 q37
     let q236 := q32 + q235 + q139 + q112
     have q237 := HeckeWeil.Money.payLeft _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q234)
     have q243 := fun (q238 : 0 < q40) (q239 : 0 ≤ q3) => have q242 := (fun (q240 : q35 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q239 q240) q238 :); (HeckeWeil.Money.refuteLe _ _ q242 :)
     have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q25) _ (HeckeWeil.Money.payLeaf 283934720 291033088 q21)
     have q250 := HeckeWeil.Money.payRight _ _ _ (q203 + (q15 + HeckeWeil.Money.scale 241544946431584811901758748540622565561721364480 q16)) _ q249
     have q251 := HeckeWeil.Money.payLeft _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q250)
     have q252 := HeckeWeil.Money.payLeaf 70983680 291033088 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283934720 q21) _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q252)
     have q254 := HeckeWeil.Money.payRight _ _ _ (q203 + (q15 + HeckeWeil.Money.scale 241544946431584811901758748540622565561721364480 q16)) _ q253
     have q255 := HeckeWeil.Money.payLeft _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q254)
     let q256 := HeckeWeil.Money.scale 283934720 q21 + q26
     have q257 := HeckeWeil.Money.payLeft _ _ _ q256 _ (@HeckeWeil.Money.payRight 291033088 _ _ q203 q16 (@HeckeWeil.Money.payRight 291033088 _ _ q15 q16
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561721364480 291033088 q16)))
     have q258 := HeckeWeil.Money.payLeft _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q257)
     have q264 := fun (q259 : 0 < q35) (q260 : 0 ≤ q34) => have q263 := (fun (q261 : q10 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q260 q261) q259 :); (HeckeWeil.Money.refuteLe _ _ q263 :)
     have q269 := HeckeWeil.Money.payLeft _ _ _ q112 _ (@HeckeWeil.Money.payLeft 70983680 _ _ q139 q31 (@HeckeWeil.Money.payLeft 70983680 _ q32 q235 q31 (@HeckeWeil.Money.payLeaf 0 70983680 q31)))
     let q270 := q15 + HeckeWeil.Money.scale 241544946431584811901758748540622565562012397568 q16
     let q271 := q203 + q270
     let q272 := q192 + (q271 + q256)
     let q273 := HeckeWeil.Money.scale 0 q31
     let q274 := q273 + q235
     let q275 := q274 + q139
     let q276 := q275 + q112
     let q277 := q272 + q276
     have q278 := HeckeWeil.Money.payScale 7098368 10 q277 (q272 + q236) q31 (HeckeWeil.Money.payRight _ _ _ q272 _ q269)
     have q279 := HeckeWeil.Money.payRight _ _ _ q271 _ (@HeckeWeil.Money.payLeft 7098368 _ q22 q26 q21 (@HeckeWeil.Money.payLeaf 283934720 7098368 q21))
     have q280 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q279)
     let q281 := q271 + q27
     let q282 := q192 + q281
     have q283 := HeckeWeil.Money.payScale 7098368 1 q277 (q282 + q276) q21 q280
     have q286 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 241544946431584811901758748540622565561288364032
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q287 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 q51 + HeckeWeil.Money.scale 0 (Real.log q49)) _ q286
     have q288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q287
     have q289 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payRight _ _ _ q275 _ q288)
     have q290 := HeckeWeil.Money.payLeaf 0 241544946431584811901758748540622565561288364032 (Real.log q49)
     have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 q51) _ q290
     have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q291
     have q293 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q292
     have q294 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payRight _ _ _ q275 _ q293)
     have q295 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561288364032 241544946431584811901758748540622565561288364032 q51
     have q296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q49)) _ q295
     have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q296
     have q298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q297
     have q299 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payRight _ _ _ q275 _ q298)
     let q301 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q49)
     have q305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q50) _ (HeckeWeil.Money.payLeaf 0 1 q301)
     have q306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q305
     have q307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q301) _ (HeckeWeil.Money.payLeaf 1 1 q50)
     have q308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q307
     have q314 := fun (q300 : q301 = q50) (q302 : 0 < q10) (q303 : q10 ≤ q301) => have q309 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q306 q308 (HeckeWeil.Money.weakenEq _ _ q300) :); have q310 := (HeckeWeil.Money.stepLT _ _ _ q309
       (@HeckeWeil.Money.payLt 0 _ _ _ _ q10 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q302) :); have q313 := (fun (q304 : q50 ≤ 0) => have q311 := (HeckeWeil.Money.stepLL _ _ _
       (@HeckeWeil.Money.payLe 1 _ _ _ q50 _ (@HeckeWeil.Money.payRight 1 _ _ _ q50 q307) (@HeckeWeil.Money.payZero 1 _) q304) (@HeckeWeil.Money.payLe 1 _ _ _ q10 q301 (@HeckeWeil.Money.payLeft 1 _ _ _ q10
       (@HeckeWeil.Money.payLeaf 1 1 q10)) q306 q303) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ q310 q311) :) :); (HeckeWeil.Money.refuteLe _ _ q313 :)
     have q315 := HeckeWeil.Money.NormLemma.ticomm q49 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q316 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q317 := HeckeWeil.Money.DB.logPosLe _ _ q198 (HeckeWeil.Money.weakenEq _ _ q197)
     have q322 := HeckeWeil.Money.payLeaf 724033536 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q323 := HeckeWeil.Money.payRight _ _ _ q82 _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q322)
     let q324 := HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 q51
     let q325 := q275 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + (q324 + HeckeWeil.Money.scale 0 (Real.log q49)) + (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q326 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q323)
     let q327 := HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q191
     let q328 := q82 + q327 + q281 + q325
     have q329 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530421760000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 10000 q328 (q282 + q325) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q326
     have q330 := HeckeWeil.Money.payLeft _ _ _ q281 _
       (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 q82 _ q327 _
       (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 _ _ q56 _
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 _)))
     let q331 := HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600 1 + q56
     let q332 := q331 + q327
     let q333 := q332 + q281
     have q334 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530421760000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 6932 q328 (q333 + q325) 1
       (HeckeWeil.Money.payLeft _ _ _ q325 _ q330)
     have q335 := HeckeWeil.Money.payLt _ _ _ _ _ _ q329 q334 HeckeWeil.Money.LogConst.upper
     have q336 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q93
     have q337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + (q324 + HeckeWeil.Money.scale 0 (Real.log q49))) _ q336
     have q338 := HeckeWeil.Money.payRight _ _ _ q333 _ (HeckeWeil.Money.payRight _ _ _ q275 _ q337)
     have q339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q324 _ q290)
     have q340 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q339
     have q341 := HeckeWeil.Money.payRight _ _ _ q333 _ (HeckeWeil.Money.payRight _ _ _ q275 _ q340)
     have q342 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q343 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q342
     have q344 := HeckeWeil.Money.NormLemma.tr _ _ _ q343 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q345 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q344
     have q346 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q345) (HeckeWeil.Money.NormLemma.rr q49)
     have q347 := HeckeWeil.Money.Translate.yes _ _ q346 (Param.t_big u.base)
     have q348 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q347
     have q349 := HeckeWeil.Money.payRight _ _ _ q332 _ (@HeckeWeil.Money.payLeft 70983680 _ q271 q27 q13 (@HeckeWeil.Money.payLeft 70983680 q14 q203 q270 q13 (@HeckeWeil.Money.payLeaf 70983680 70983680 q13)))
     let q350 := q324 + q52
     let q351 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q350 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q352 := HeckeWeil.Money.payLeft _ _ _ (q275 + q351) _ q349
     have q353 := HeckeWeil.Money.payRight _ _ _ q274 _ (@HeckeWeil.Money.payRight 70983680 _ _ q41 q46 (@HeckeWeil.Money.payRight 70983680 q138 _ q44 q46 (@HeckeWeil.Money.payLeaf 0 70983680 q46)))
     let q354 := q14 + q270 + q27
     let q355 := q332 + q354
     have q356 := HeckeWeil.Money.payRight _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q351 _ q353)
     let q360 := q274 + q47
     have q361 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q361)
     have q363 := HeckeWeil.Money.payRight _ _ _ q355 _ (HeckeWeil.Money.payRight _ _ _ q360 _ q362)
     have q364 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926
       (Real.log 1)
     have q365 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q364)
     have q366 := HeckeWeil.Money.payLeft _ _ _ q354 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q365)
     have q367 := HeckeWeil.Money.payLeft _ _ _ (q360 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q350 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q366
     have q368 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q374 := fun (q369 : 0 < q50) (q370 : 0 ≤ q49) => have q373 := (fun (q371 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q371 q370) q369 :);
       (HeckeWeil.Money.refuteLe _ _ q373 :)
     have q375 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q49)
     have q384 := fun (q376 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q377 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q379 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
       (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q376 :);
       have q380 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
       (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q377 :); have q383 := (fun (q378 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q381 := (HeckeWeil.Money.stepTL _ _ _ q380
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q378) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q379 q381) :) :); (HeckeWeil.Money.refuteLe _ _ q383 :)
     have q385 := HeckeWeil.Money.protectCut _ q384 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561288364032 _ q324 q52 q51 q295)
     have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q387
     let q389 := q331 + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 6968982874540819731729911960202612970608435199999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513274438037916 (Real.log 1) + q7))
     have q390 := HeckeWeil.Money.payRight _ _ _ (q389 + q354) _ (HeckeWeil.Money.payRight _ _ _ q360 _ q388)
     have q391 := HeckeWeil.Money.payLeft _ _ _ q27 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561288364032 q270 _ q14 q16 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561288364032 _ _ q15 q16
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565562012397568 241544946431584811901758748540622565561288364032 q16)))
     let q392 := q360 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q53 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q393 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payRight _ _ _ q389 _ q391)
     have q397 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q301) _ (HeckeWeil.Money.payLeaf 0 1 q50)
     have q398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q397
     have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ (HeckeWeil.Money.payLeaf 1 1 q301)
     have q400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q399
     have q405 := fun (q394 : q301 = q50) (q395 : q301 ≤ q10) => have q401 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q398 q400 (HeckeWeil.Money.flipEq _ _ q394) :); have q404 := (fun (q396 : q10 < q50) =>
       have q402 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q301 q10 q400 (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q395) (@HeckeWeil.Money.payLt 0 _ _ _ q10 q50
       (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q398 q396) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q401 q402) :) :); (HeckeWeil.Money.refuteLt _ _ q404 :)
     have q406 := HeckeWeil.Money.DB.logPosLe _ _ q194 (HeckeWeil.Money.flipEq _ _ q197)
     have q407 := HeckeWeil.Money.protectCut _ q405 (HeckeWeil.Money.DB.rpLog _ _ _ q315 q316) q406
     have q409 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958
       (Real.log 1)
     have q410 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q409)
     let q411 := q14 + (q15 + HeckeWeil.Money.scale 483089892863169623803517497081245131123300761600 q16) + q27
     have q412 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q410)
     have q413 := HeckeWeil.Money.payLeaf 724033536 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q414 := HeckeWeil.Money.payRight _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q413)
     have q415 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payLeft _ _ _ q411 _ q414)
     let q416 := q331 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637943052494 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q8) + q411
     have q417 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 1 (q331 + (HeckeWeil.Money.scale 724033536
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q8) + q411 + q392) (q416 + q392) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q415
     have q418 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q419 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q418)
     have q420 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payRight _ _ _ q360 _ q419)
     have q426 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
     have q430 := fun (q421 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q422 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q424 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q421 :);
       have q425 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q422 :); have q429 := (fun (q423 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q427 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q426 q423 :);
       have q428 := (HeckeWeil.Money.stepTT _ _ _ q424 (HeckeWeil.Money.stepTL _ _ _ q425 q427) :); (HeckeWeil.Money.crash _ q428 :) :); (HeckeWeil.Money.refuteLe _ _ q429 :)
     have q431 := HeckeWeil.Money.protectCut _ q430 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q432 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q368 1) HeckeWeil.Money.DB.onePos q431
     have q433 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q412) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q417 q420) q432
     have q436 := HeckeWeil.Money.payLeft _ _ _ q27 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800 q18 _ q14 q16 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800 q17 _ q15 q16
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561650380800 q16)))
     let q437 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529191794894 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q8
     let q438 := q57 + q437
     let q439 := q54 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q440 := q360 + q439
     have q441 := HeckeWeil.Money.payLeft _ _ _ q440 _ (HeckeWeil.Money.payRight _ _ _ q438 _ q436)
     have q442 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561650380800 1
     have q443 := HeckeWeil.Money.payLeft _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q442)
     have q444 := HeckeWeil.Money.payLeft _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q411 _ q443)
     have q445 := HeckeWeil.Money.payLeft _ _ _ q411 _ (@HeckeWeil.Money.payRight 30917753143242855923425119813199688391891248742400 _ q437 q331 _ (@HeckeWeil.Money.payLeft 30917753143242855923425119813199688391891248742400 _ _ q8 _
       (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637943052494 30917753143242855923425119813199688391891248742400 _)))
     let q446 := q416 + q440
     have q447 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561650380800 128 q446 (q331 + q437 + q411 + q440) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q440 _ q445)
     have q448 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q441 q444) (HeckeWeil.Money.payNeg _ _ _ _ q447)
     have q449 := HeckeWeil.Money.payScale 709836800 340282366920938463463374607431768211456 (q438 + q28 + q440) q446 (q16 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q448
     have q451 := HeckeWeil.Money.payRight _ _ _ q273 _ (@HeckeWeil.Money.payRight 70983680 _ _ q36 q37 (@HeckeWeil.Money.payLeaf 70983680 70983680 q37))
     have q452 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q451)
     let q453 := q58 + q437 + q28
     have q454 := HeckeWeil.Money.payLeft _ _ _ q28 _ (@HeckeWeil.Money.payRight 70983680 q437 _ q58 _ (@HeckeWeil.Money.payLeft 70983680 _ _ q8 _
       (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529191794894 70983680 _)))
     let q455 := q273 + q38 + q47 + q439
     let q456 := q58 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529262778574 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q8) + q28
     have q457 := HeckeWeil.Money.payScale 70983680 1 (q453 + q455) (q456 + q455) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q455 _ q454)
     have q458 := HeckeWeil.Money.payLeft _ _ _ q439 _ (@HeckeWeil.Money.payLeft 70983680 _ q39 q47 q31 (@HeckeWeil.Money.payLeft 70983680 q273 q32 q38 q31 (@HeckeWeil.Money.payLeaf 0 70983680 q31)))
     have q459 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q457 (HeckeWeil.Money.payRight _ _ _ q456 _ q458)
     have q465 := fun (q460 : 0 < q35) (q461 : 0 ≤ q10) => have q464 := (fun (q462 : q34 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q462 q461) q460 :); (HeckeWeil.Money.refuteLe _ _ q464 :)
     let q470 := HeckeWeil.Money.scale 2 q30
     have q471 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q34) _ (HeckeWeil.Money.payLeaf 0 1 q33)
     have q472 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q33 + HeckeWeil.Money.scale 1 q34) _ (HeckeWeil.Money.payLeaf 2 1 q30)
     have q473 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q33 + HeckeWeil.Money.scale 1 q34) _ (HeckeWeil.Money.payLeaf 3 1 q30)
     have q475 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q33) _ (HeckeWeil.Money.payLeaf 0 1 q34)
     have q476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q30) _ q475
     have q477 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q34) _ (HeckeWeil.Money.payLeaf 0 1 q33)
     have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q30) _ q477
     have q480 := HeckeWeil.Money.payScale 1 2 (q470 + (HeckeWeil.Money.scale 1 q33 + HeckeWeil.Money.scale 0 q34)) (HeckeWeil.Money.scale 4 q30 + (HeckeWeil.Money.scale 1 q33 + HeckeWeil.Money.scale 0 q34)) q30
       (@HeckeWeil.Money.payLeft 2 q470 _ _ q30 (@HeckeWeil.Money.payLeaf 2 2 q30))
     have q481 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q33) _ (HeckeWeil.Money.payLeaf 0 1 q34)
     have q485 := fun (q467 : q33 = q33) (q468 : q34 = q33) => have q474 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q470 _ q471) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q472 q473)
       (HeckeWeil.Money.weakenEq _ _ q467) :); have q479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q476 q478 (HeckeWeil.Money.weakenEq _ _ q468) :); have q484 := (fun (q469 : q470 < q34) => have q482 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q480
       (HeckeWeil.Money.payRight _ _ _ q470 _ q481) q469 :); have q483 := (HeckeWeil.Money.stepLT _ _ _ q474 (HeckeWeil.Money.stepLT _ _ _ q479 q482) :); (HeckeWeil.Money.crash _ q483 :) :); (HeckeWeil.Money.refuteLt _ _ q484 :)
     have q491 := HeckeWeil.Money.payRight _ _ _ q456 _ (@HeckeWeil.Money.payRight 362016768 _ q439 q48 _ (@HeckeWeil.Money.payRight 362016768 _ _ q54 _ (@HeckeWeil.Money.payRight 362016768 _ _ _ _ q107)))
     let q492 := q456 + q55
     have q493 := HeckeWeil.Money.payScale 88383 4096 q492 (q456 + (q48 + q439)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q491
     have q494 := HeckeWeil.Money.payLeft _ _ _ q28 _ (@HeckeWeil.Money.payRight 1681221426 _ q9 q58 _ (@HeckeWeil.Money.payLeft 1681221426 _ _ q8 _
       (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529262778574 1681221426 _)))
     have q495 := HeckeWeil.Money.payScale 88383 19022 q492 q59 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q55 _ q494)
     have q496 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q500 := fun (q1 : (¬q4 ≤ q3 * ParamV.X u ^ 10 :)) => have q179 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q178 q1) :); have q180 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.stepLT _ _ _ q145 q179) :); have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q144 (HeckeWeil.Money.weakenEq _ _ q180) :); have q202 := (HeckeWeil.Money.stepLL _ _ _ q131
       (HeckeWeil.Money.stepLL _ _ _ q181 q201) :); have q216 := (HeckeWeil.Money.protectCut _ q215 (HeckeWeil.Money.stepLT _ _ _ q145 q179) :); have q217 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q216) :);
       have q218 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 70983680 q140 q186 _ q43 (HeckeWeil.Money.payLeft _ _ _ q112 _ q141)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q207 q210) q217 :);
       have q229 := (HeckeWeil.Money.protectCut _ q228 q216 (HeckeWeil.Money.DB.evenNN q20 2) :); have q230 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q229) :); have q231 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q210
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 q222) q230 :); have q244 := (HeckeWeil.Money.protectCut _ q243 q229 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q245 := (HeckeWeil.Money.weakenEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ q244) :); have q246 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q222 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q233 q237) q245 :); have q247 := (HeckeWeil.Money.stepLL _ _ _ q218
       (HeckeWeil.Money.stepLL _ _ _ q231 q246) :); have q248 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q92 q122) (HeckeWeil.Money.stepLL _ _ _ q202 q247) :); have q265 := (HeckeWeil.Money.protectCut _ q264 q244
       (HeckeWeil.Money.DB.maxB q33 0) :); have q266 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q10) q265 :); have q267 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q266) :);
       have q268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q251 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q255 q258) q267 :); have q284 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q10) (HeckeWeil.Money.relax _ _ q265) :);
       have q285 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 9 q284) :); have q318 := (HeckeWeil.Money.protectCut _ q314 (HeckeWeil.Money.DB.rpLog _ _ _ q315 q316) q265 q317 :); have q319 := (HeckeWeil.Money.flipEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ q318) :); have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q289 q294) q299 q319 :); have q321 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q278 q283 q285) q320 :); have q357 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q352 q356 (@HeckeWeil.Money.DB.logPosLt _ q45 q199 q179) :); have q358 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q338 q341 q348) q357 :); have q359 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q268 q321) (HeckeWeil.Money.stepTT _ _ _ q335 q358) :);
       have q386 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q368 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q374 q318 q375) q385 :); have q408 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
       (HeckeWeil.Money.Bridge.right q50) _ _ _ (HeckeWeil.Money.Bridge.right q10) q318 q407 :); have q434 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q390 q393 q408) q433 :);
       have q435 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q363 q367 q386) q434 :); have q450 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q449 (@HeckeWeil.Money.payLeft 709836800 _ _ q440 q10
       (@HeckeWeil.Money.payLeft 709836800 q438 _ q28 q10 (@HeckeWeil.Money.payLeft 709836800 q57 q58 q437 q10 q12))) (@HeckeWeil.Money.Bridge.tangent _ q10 q16 (HeckeWeil.Money.Bridge.right q10) 128 q265) :);
       have q466 := (HeckeWeil.Money.protectCut _ q465 q244 (HeckeWeil.Money.relax _ _ q265) :); have q486 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 9) q284 :); have q487 := (HeckeWeil.Money.DB.maxL _ _
       (HeckeWeil.Money.DB.addNN _ _ q486 q486) :); have q488 := (HeckeWeil.Money.protectCut _ q485 (HeckeWeil.Money.NormLemma.rr q33) q487 :); have q489 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q34) _ q470 _
       (@HeckeWeil.Money.Bridge.dyadic _ q30 q31 (@HeckeWeil.Money.Bridge.right q30) 1) q466 q488 :); have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q453 _ q452) q459 q489 :);
       have q497 := (HeckeWeil.Money.stepLL _ _ _ q490 (HeckeWeil.Money.payLe _ _ _ _ _ _ q493 q495 q496) :); have q498 := (HeckeWeil.Money.stepTL _ _ _ q435 (HeckeWeil.Money.stepLL _ _ _ q450 q497) :);
       have q499 := (HeckeWeil.Money.stepLT _ _ _ q248 (HeckeWeil.Money.stepTT _ _ _ q359 q498) :); (HeckeWeil.Money.crash _ q499 :)
     exact Classical.byContradiction q500)

end Duo
end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
