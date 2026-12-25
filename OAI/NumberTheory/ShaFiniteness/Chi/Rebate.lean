-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Chi.Pair
public import OAI.NumberTheory.ShaFiniteness.Activation.Dawn
public import OAI.NumberTheory.ShaFiniteness.Activation.Interest
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Action
import OAI.NumberTheory.ShaFiniteness.FS.Exact

/-!
# Old-window overlap rebate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open scoped BigOperators

namespace WC.Bundle

lemma rebate_patch {D : Script} {W : WC D.wt} [W.Sound] (A : W.Bundle)
    {X Y : A.obj.Cut} (h : IsCompl X Y) (hx : 0 ≤ A.deg X) (hy : 0 ≤ A.deg Y)
    (p : Nat.Primes) (t : ℝ) :
    (𝔼 w : FinEmb D.K p, gap ⊤ (A.trace ⟨_,w⟩ t X ⊔ A.trace ⟨_,w⟩ t Y)) ≤ A.mass := by
  have H := Sound.rebate A.integral_id X Y (D.patch {p})
    (fun v => gap ⊤ (A.trace v t X ⊔ A.trace v t Y)) (fun v _ => by
      refine ⟨_,t,A.spec_id v, ?_⟩
      simp [Spec.defect, A.bar_id, h.sup_eq_top, gap])
  simp only [D.patch_sum, Finset.sum_singleton, Stage.Obj.Hom.id_comap, Stage.Obj.Hom.id_map,
    h.inf_eq_bot, h.sup_eq_top, Sound.deg_bot, deg_top, zero_add, WithBot.coe_zero, add_zero] at H
  exact WithBot.coe_le_coe.mp ((le_add_of_nonneg_left (add_nonneg hx hy)).trans H)

end WC.Bundle



namespace Chi
variable {X Y : Type 1} [Flags X] [Flags Y]

lemma len_sum {A B : Obj X} (h : IsCompl A B) :
    len A + len B = rate X := by
  rw [← len_val, h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add, len_top, total_obj]

lemma len_sum_through {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r)
    {A B : Obj X} (h : IsCompl A B) :
    len (r A) + len (r B) = rate Y := by
  rw [hr.len_eq, hr.len_eq, ← mul_add, len_sum h, hr.rate_eq]

lemma gap_eq_overlap {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r)
    {A B : Obj X} (h : IsCompl A B) :
    gap ⊤ (r A ⊔ r B) = len (r A ⊓ r B) := by
  rw [gap, top_inf_eq, len_top, total_obj, ← len_sum_through hr h, ← len_val,
    add_sub_cancel_right]

end Chi

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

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


lemma col_int : IntegrableOn (m.col hr w) (band u) := by
  let e := c.dawn w hr
  refine (gap_cadd_clip (e.iris m.src) (e.iris m.dst) (scope_pos u).le).1.congr_fun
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
    (𝔼 w, u.L * leak u (m.col hr w)) ≤ scale c.q * u.X ^ 10 := by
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
     let q2 := scale c.q
     let q3 := Param.L u * (max (scope u - -scope u) 0 * (q2 * Param.L u ^ 4))
     let q4 : ℝ := Nat.cast (Param.r u)
     let q5 := Real.log q4
     have q6 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 709836800 q5)
     have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1) _ q6
     let q8 := q4 ^ 10
     let q9 := Real.log q8
     let q10 := HeckeWeil.Money.scale 70983680 q9
     let q11 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log 1) + q10
     let q12 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q11
     let q13 := Real.log (q8 * q2)
     let q14 := HeckeWeil.Money.scale 70983680 q13
     let q15 := Real.log q2
     let q16 := HeckeWeil.Money.scale 70983680 q15
     let q17 := Real.log q5
     let q18 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 q17
     let q19 := q16 + q18
     let q20 := q14 + q19
     let q21 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
     let q22 := Real.log q21
     let q23 := HeckeWeil.Money.scale 291033088 q22
     let q24 := q21 ^ 4
     let q25 := Real.log q24
     let q26 := HeckeWeil.Money.scale 70983680 q25
     let q27 := HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q26
     let q28 := q23 + q27
     let q29 := q20 + q28
     have q30 := HeckeWeil.Money.payLeft _ _ _ q29 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q7)
     let q31 := q21 ^ HeckeWeil.Money.NormLemma.qp 0 9
     let q32 := Real.log q31
     let q33 := HeckeWeil.Money.scale 70983680 q32
     let q34 := q31 + q31
     let q35 := max q34 0
     let q36 := q35 * q5
     let q37 := HeckeWeil.Money.scale 70983680 (Real.log q36)
     let q38 := Real.log q35
     let q39 := q37 + HeckeWeil.Money.scale 70983680 q38
     let q40 := q33 + q39
     let q41 := q2 * q36
     let q42 := HeckeWeil.Money.scale 70983680 (Real.log q41)
     let q43 := q24 * q41
     let q44 := Real.log q43
     let q45 := HeckeWeil.Money.scale 70983680 q44
     let q46 := HeckeWeil.Money.NormLemma.qp 99 0 * q43
     let q47 := Real.log q46
     let q48 := q42 + (q45 + HeckeWeil.Money.scale 70983680 q47)
     let q49 := q40 + q48
     let q50 : ℝ := Nat.cast u.t
     let q51 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q50
     let q52 := Real.log q51
     let q53 := HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 q52
     let q54 := Real.log q50
     let q55 := HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 q54
     let q56 := q53 + q55
     let q57 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q56
     let q58 := q49 + (q57 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 362016768 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q59 := HeckeWeil.Money.scale 0 q5
     let q60 := q59 + HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q61 := HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + q60
     let q62 := HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + (HeckeWeil.Money.scale 709836800 q5 + HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     let q63 := q62 + q12 + q29 + q58
     have q64 := HeckeWeil.Money.payScale 70983680 10 (q61 + q12 + q29 + q58) q63 q5 (HeckeWeil.Money.payLeft _ _ _ q58 _ q30)
     have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log 1)) _
       (HeckeWeil.Money.payLeaf 70983680 70983680 q9)
     have q66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q65
     have q67 := HeckeWeil.Money.payLeft _ _ _ q29 _ (HeckeWeil.Money.payRight _ _ _ q61 _ q66)
     have q68 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 10)
     have q69 := HeckeWeil.Money.payLe _ _ _ _ _ _ q64 (HeckeWeil.Money.payLeft _ _ _ q58 _ q67) q68
     have q70 := HeckeWeil.Money.payRight _ _ _ q20 _ (@HeckeWeil.Money.payRight 70983680 _ q27 q23 q25 (@HeckeWeil.Money.payRight 70983680 _ q26 _ q25 (@HeckeWeil.Money.payLeaf 0 70983680 q25)))
     let q71 := HeckeWeil.Money.scale 141967360 q9
     let q72 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log 1) + q71)
     let q73 := q61 + q72
     have q74 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q70)
     let q75 := HeckeWeil.Money.scale 0 q25
     let q76 := HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q75
     have q77 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payLeaf 291033088 283934720 q22)
     have q78 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q20 _ q77)
     let q79 := HeckeWeil.Money.scale 574967808 q22
     let q80 := q20 + (q79 + q76)
     let q81 := q73 + q80 + q58
     have q82 := HeckeWeil.Money.payScale 70983680 4 (q73 + (q20 + (q23 + q76)) + q58) q81 q22 (HeckeWeil.Money.payLeft _ _ _ q58 _ q78)
     have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ q74 q82 (@HeckeWeil.Money.weakenEq q25 _ (@HeckeWeil.Money.DB.powLog q21 4))
     have q84 := HeckeWeil.Money.payLeft _ _ _ q80 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q61 q72 _
       (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q60 _
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q85 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1 + q60
     let q86 := q85 + q72 + q80
     let q87 := q86 + q58
     have q88 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561288364032 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q87 q81 1
       (HeckeWeil.Money.payLeft _ _ _ q58 _ q84)
     have q89 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561288364032 241544946431584811901758748540622565561288364032
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1) _ (HeckeWeil.Money.payRight _ _ _ q59 _ q89)
     have q91 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q90)
     have q92 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561288364032 1 q87
       (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1 + (q59 + HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q72 + q80 + q58)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q58 _ q91)
     have q93 := HeckeWeil.Money.payLe _ _ _ _ _ _ q88 q92 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q94 := HeckeWeil.Money.stepLL _ _ _ q69 (HeckeWeil.Money.stepLL _ _ _ q83 q93)
     have q95 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561288364032 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q95
     have q97 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q57 _ q96)
     have q98 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q91) (HeckeWeil.Money.payRight _ _ _ q86 _ q97) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q99 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 241544946431584811901758748540622565560926347264
       (Real.log 1)
     have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q99)
     have q101 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q100)
     let q102 := q49 + (q57 + (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 362016768 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q103 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 241544946431584811901758748540622565560926347264 _) (HeckeWeil.Money.payLeft _ _ _ q102 _ q101) (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q104 := HeckeWeil.Money.payRight _ _ _ q20 _ (@HeckeWeil.Money.payRight 362016768 _ q76 q79 _ (@HeckeWeil.Money.payLeft 362016768 _ _ q75 _ (@HeckeWeil.Money.payLeaf 0 362016768 _)))
     let q105 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198145366222 (Real.log 1) + q71
     let q106 := q85 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q105)
     have q107 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q106 _ q104)
     have q108 := HeckeWeil.Money.payLeaf 362016768 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q108
     have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q109
     have q111 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q57 _ q110)
     let q112 := q20 + (q79 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q75))
     let q113 := q106 + q112
     let q114 := q57 + (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q115 := q49 + q114
     let q116 := q113 + q115
     have q117 := HeckeWeil.Money.payScale 362016768 1 (q113 + q102) q116 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q113 _ q111)
     have q118 := HeckeWeil.Money.payLeaf 362016768 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q118
     have q120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q119
     have q121 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q57 _ q120)
     have q122 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q117 (HeckeWeil.Money.payRight _ _ _ q113 _ q121)
     have q123 := HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q122 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have q124 := HeckeWeil.Money.stepLL _ _ _ q98 (HeckeWeil.Money.stepLL _ _ _ q103 q123)
     have q125 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q126 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q125)
     have q127 := HeckeWeil.Money.payLeft _ _ _ q115 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q126)
     have q128 := HeckeWeil.Money.payScale 362016768 2 q116 (q85 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q105) + q112 + q115) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q127
     have q129 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198145366222 362016768 (Real.log 1)
     have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q129)
     have q131 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q130)
     have q132 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q128 (HeckeWeil.Money.payLeft _ _ _ q115 _ q131)
     have q133 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q113 _ q121) q132 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q134 := HeckeWeil.Money.payRight _ _ _ q40 _ (@HeckeWeil.Money.payRight 70983680 _ _ q42 q47 (@HeckeWeil.Money.payRight 70983680 _ _ q45 q47 (@HeckeWeil.Money.payLeaf 0 70983680 q47)))
     let q135 := q85 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 (Real.log 1) + q71))
     have q136 := HeckeWeil.Money.payRight _ _ _ (q135 + q112) _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q134)
     have q137 := HeckeWeil.Money.payLeaf 0 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q138 := HeckeWeil.Money.payRight _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q137)
     have q139 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q20 _ q138)
     let q140 := HeckeWeil.Money.scale 0 q47
     let q141 := q42 + (q45 + q140)
     let q142 := q40 + q141 + q114
     have q143 := HeckeWeil.Money.payRight _ _ _ q40 _ (@HeckeWeil.Money.payRight 70983680 _ _ q42 q44 (@HeckeWeil.Money.payLeft 70983680 q45 _ q140 q44 (@HeckeWeil.Money.payLeaf 70983680 70983680 q44)))
     let q144 := q79 + (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q75)
     have q145 := HeckeWeil.Money.payRight _ _ _ (q135 + (q20 + q144)) _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q143)
     have q146 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q142 _ q139) q145
     have q147 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q4 5) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
     have q148 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have q149 := HeckeWeil.Money.NormLemma.ticomm q5 (HeckeWeil.Money.NormLemma.qp 99 0)
     have q150 := HeckeWeil.Money.Translate.rsub (scope u) (-scope u)
     have q151 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q152 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
     have q153 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q154 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q155 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q156 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q154 q155
     have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q153 q156)
     have q158 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q157) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q159 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q158
     have q160 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have q161 := HeckeWeil.Money.NormLemma.tr _ _ _ q152 (HeckeWeil.Money.NormLemma.tr _ _ _ q159 q160)
     have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q161
     have q163 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q148 q149) q162
     have q164 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q163 (@HeckeWeil.Money.NormLemma.tr _ _ q31 (@HeckeWeil.Money.NormLemma.co _ _ _ (@HeckeWeil.Money.NormLemma.co _ _ q31 q163)) (@HeckeWeil.Money.NormLemma.nene q31))
     let q165 := @HPow.hPow ℝ ℝ ℝ _ (q5 * 100) (OfScientific.ofScientific 1 true 1)
     have q166 := HeckeWeil.Money.NormLemma.tr _ (q165 + - -q165) _ q150 q164
     have q167 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q166 (HeckeWeil.Money.NormLemma.rr 0)
     have q168 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (Param.L u) 4) (@HeckeWeil.Money.NormLemma.tr _ _ q24
       (@HeckeWeil.Money.NormLemma.co₂ _ _ q21 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q148 q149) (@HeckeWeil.Money.NormLemma.qp_nat 3)) (@HeckeWeil.Money.NormLemma.rpnat q21 3))
     have q169 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q168
     have q170 := HeckeWeil.Money.NormLemma.tr _ _ _ q169 (HeckeWeil.Money.NormLemma.ticomm q2 q24)
     have q171 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q167 q170
     have q172 := HeckeWeil.Money.NormLemma.tr _ _ _ q171 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q35 _) (@HeckeWeil.Money.NormLemma.tiass q24 q2 q35))
     have q173 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q148 q149) q172
     have q174 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
     have q175 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.NormLemma.tr _ _ q43 (@HeckeWeil.Money.NormLemma.tiass q24 _ q5) (@HeckeWeil.Money.NormLemma.co₂ _ q24 q24 _ q41
       (@HeckeWeil.Money.NormLemma.rr q24) (@HeckeWeil.Money.NormLemma.tiass q2 q35 q5)))
     have q176 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q174 q175
     have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q5 _) q176
     have q178 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 9)
     have q179 := HeckeWeil.Money.NormLemma.tr _ _ _ q178 (HeckeWeil.Money.NormLemma.rpnat q4 9)
     have q180 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 10)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 10) q179
     have q181 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q180
     have q182 := HeckeWeil.Money.NormLemma.tr _ _ _ q181 (HeckeWeil.Money.NormLemma.ticomm q2 q8)
     have q183 := HeckeWeil.Money.Translate.r_le q3 _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q177) q182
     have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 (Real.log 1)) _
       (HeckeWeil.Money.payLeaf 70983680 70983680 q9)
     have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q187
     let q189 := HeckeWeil.Money.scale 0 q15 + q18
     have q190 := HeckeWeil.Money.payLeft _ _ _ (q14 + q189 + q144) _ (HeckeWeil.Money.payRight _ _ _ q85 _ q188)
     let q191 := q40 + (q42 + (HeckeWeil.Money.scale 141967360 q44 + q140)) + q114
     have q192 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payLeaf 0 70983680 q15)
     have q193 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q192)
     have q194 := HeckeWeil.Money.payLeft _ _ _ q191 _ (HeckeWeil.Money.payRight _ _ _ q135 _ q193)
     have q195 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q190) q194
     let q196 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 (Real.log 1) + q10
     let q197 := q85 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648531668033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q196)
     have q198 := HeckeWeil.Money.payRight _ _ _ q197 _ (@HeckeWeil.Money.payLeft 70983680 _ _ q144 q13 (@HeckeWeil.Money.payLeft 70983680 q14 _ q189 q13 (@HeckeWeil.Money.payLeaf 70983680 70983680 q13)))
     have q199 := HeckeWeil.Money.DB.rpPos _ q50 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q200 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q50)
     have q201 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q200
     have q202 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q201
     have q203 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q202
     have q204 := HeckeWeil.Money.Translate.yes _ _ q203 (Param.r_eq u)
     have q205 := HeckeWeil.Money.stepTL _ _ _ q199 (HeckeWeil.Money.flipEq _ _ q204)
     have q206 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 10 q205) (scale_pos c.q)
     have q207 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q206)
     have q208 := HeckeWeil.Money.payLe _ _ _ _ _ _ q195 (HeckeWeil.Money.payLeft _ _ _ q191 _ q198) q207
     have q210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 70983680 q25)
     let q211 := HeckeWeil.Money.scale 141967360 q13
     let q212 := q211 + q189
     have q213 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q79 _ q210)
     have q214 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q213)
     have q215 := HeckeWeil.Money.payLeft _ _ _ q114 _ (@HeckeWeil.Money.payRight 70983680 q141 _ q40 _ (@HeckeWeil.Money.payLeft 70983680 q42 _ _ _ (@HeckeWeil.Money.payLeaf 70983680 70983680 _)))
     let q216 := HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q26
     let q217 := q79 + q216
     have q218 := HeckeWeil.Money.payRight _ _ _ (q197 + (q212 + q217)) _ q215
     have q223 := fun (q219 : 0 < q46) => have q222 := (fun (q220 : q43 ≤ 0) => have q221 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q43) q220 :); (HeckeWeil.Money.absurdLe _ _ q221 q219 :) :);
       (HeckeWeil.Money.refuteLe _ _ q222 :)
     have q227 := HeckeWeil.Money.payLeft _ _ _ q142 _ (@HeckeWeil.Money.payRight 70983680 _ _ q197 q15 (@HeckeWeil.Money.payLeft 70983680 q212 _ q217 q15 (@HeckeWeil.Money.payRight 70983680 q189 q19 q211 q15 q192)))
     have q228 := HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payRight 70983680 q39 _ q33 _ (@HeckeWeil.Money.payLeft 70983680 q37 _ _ _ (@HeckeWeil.Money.payLeaf 70983680 70983680 _)))
     let q229 := q197 + (q211 + q19 + q217)
     have q230 := HeckeWeil.Money.payRight _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q228)
     have q236 := fun (q231 : 0 < q43) (q232 : 0 ≤ q24) => have q235 := (fun (q233 : q41 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q232 q233) q231 :); (HeckeWeil.Money.refuteLe _ _ q235 :)
     have q240 := HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payRight 70983680 q39 _ q33 q38 (@HeckeWeil.Money.payRight 70983680 _ _ q37 q38 (@HeckeWeil.Money.payLeaf 70983680 70983680 q38)))
     have q241 := HeckeWeil.Money.payRight _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q240)
     have q242 := HeckeWeil.Money.payLeft _ _ _ q217 _ (@HeckeWeil.Money.payRight 70983680 q19 _ q211 q17 (@HeckeWeil.Money.payRight 70983680 q18 _ q16 q17
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 70983680 q17)))
     let q243 := q37 + HeckeWeil.Money.scale 141967360 q38
     let q244 := q33 + q243 + q141 + q114
     have q245 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q242)
     have q251 := fun (q246 : 0 < q41) (q247 : 0 ≤ q2) => have q250 := (fun (q248 : q36 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q247 q248) q246 :); (HeckeWeil.Money.refuteLe _ _ q250 :)
     have q257 := HeckeWeil.Money.payLeft _ _ _ q216 _ (HeckeWeil.Money.payLeaf 283934720 291033088 q22)
     let q258 := q211 + (q16 + HeckeWeil.Money.scale 241544946431584811901758748540622565561721364480 q17)
     have q259 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q257)
     have q260 := HeckeWeil.Money.payLeaf 70983680 291033088 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q261 := HeckeWeil.Money.scale 283934720 q22
     have q262 := HeckeWeil.Money.payRight _ _ _ q261 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q260)
     have q263 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q262)
     let q264 := q261 + q27
     have q265 := HeckeWeil.Money.payLeft _ _ _ q264 _ (@HeckeWeil.Money.payRight 291033088 _ _ q211 q17 (@HeckeWeil.Money.payRight 291033088 _ _ q16 q17
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561721364480 291033088 q17)))
     have q266 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q265)
     have q267 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q244 _ q263) q266
     have q273 := fun (q268 : 0 < q36) (q269 : 0 ≤ q35) => have q272 := (fun (q270 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q269 q270) q268 :); (HeckeWeil.Money.refuteLe _ _ q272 :)
     have q278 := HeckeWeil.Money.payLeft _ _ _ q114 _ (@HeckeWeil.Money.payLeft 70983680 _ _ q141 q32 (@HeckeWeil.Money.payLeft 70983680 _ q33 q243 q32 (@HeckeWeil.Money.payLeaf 0 70983680 q32)))
     let q279 := q16 + HeckeWeil.Money.scale 241544946431584811901758748540622565562012397568 q17
     let q280 := q211 + q279
     let q281 := q197 + (q280 + q264)
     let q282 := HeckeWeil.Money.scale 0 q32
     let q283 := q282 + q243
     let q284 := q283 + q141
     let q285 := q284 + q114
     let q286 := q281 + q285
     have q287 := HeckeWeil.Money.payScale 7098368 10 q286 (q281 + q244) q32 (HeckeWeil.Money.payRight _ _ _ q281 _ q278)
     have q288 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeaf 283934720 7098368 q22)
     have q289 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q288)
     let q290 := q280 + q28
     let q291 := q197 + q290
     have q292 := HeckeWeil.Money.payScale 7098368 1 q286 (q291 + q285) q22 (HeckeWeil.Money.payLeft _ _ _ q285 _ q289)
     have q295 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 241544946431584811901758748540622565561288364032
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q296 := HeckeWeil.Money.scale 0 q54
     let q297 := q53 + q296
     have q298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q297 _ q295)
     have q299 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q284 _ q298)
     have q300 := HeckeWeil.Money.payLeaf 0 241544946431584811901758748540622565561288364032 q54
     have q301 := HeckeWeil.Money.payRight 241544946431584811901758748540622565561288364032 q297 q56
       (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q54
       (HeckeWeil.Money.payRight _ _ _ q53 _ q300)
     have q302 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q301
     have q303 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q284 _ q302)
     have q304 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561288364032 241544946431584811901758748540622565561288364032 q52
     let q305 := HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 q52
     have q306 := HeckeWeil.Money.payLeft 241544946431584811901758748540622565561288364032 q53 q305 q296 q52 q304
     have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q306
     have q308 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q307
     have q309 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q284 _ q308)
     let q311 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q50)
     have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q51) _ (HeckeWeil.Money.payLeaf 0 1 q311)
     let q316 := HeckeWeil.Money.scale 1 q5
     have q317 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q311) _ (HeckeWeil.Money.payLeaf 1 1 q51)
     have q323 := fun (q310 : q311 = q51) (q312 : 0 < q5) (q313 : q5 ≤ q311) => have q318 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q316 _ q315) (HeckeWeil.Money.payRight _ _ _ q316 _ q317)
       (HeckeWeil.Money.weakenEq _ _ q310) :); have q319 := (HeckeWeil.Money.stepLT _ _ _ q318 (@HeckeWeil.Money.payLt 0 _ _ _ _ q5 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q316 _ _ q5
       (@HeckeWeil.Money.payLeaf 1 1 q5)) q312) :); have q322 := (fun (q314 : q51 ≤ 0) => have q320 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q51 _ (@HeckeWeil.Money.payRight 1 _ _ _ q51 q317)
       (@HeckeWeil.Money.payZero 1 _) q314) (@HeckeWeil.Money.payLe 1 _ _ _ q5 q311 (@HeckeWeil.Money.payLeft 1 q316 _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) (HeckeWeil.Money.payRight _ _ _ q316 _ q315) q313) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTL _ _ _ q319 q320) :) :); (HeckeWeil.Money.refuteLe _ _ q322 :)
     have q324 := HeckeWeil.Money.NormLemma.ticomm q50 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q325 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q326 := HeckeWeil.Money.DB.logPosLe _ _ q205 (HeckeWeil.Money.weakenEq _ _ q204)
     have q331 := HeckeWeil.Money.payLeaf 724033536 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q332 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q331)
     let q333 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + (q305 + q296)
     let q334 := q284 + (q333 + (HeckeWeil.Money.scale 483089892863169623803517497081245131122576728064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q335 := HeckeWeil.Money.payLeft _ _ _ q334 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q332)
     let q336 := HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q196
     let q337 := q85 + q336 + q290 + q334
     have q338 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530421760000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 10000 q337 (q291 + q334) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q335
     have q339 := HeckeWeil.Money.payLeft _ _ _ q290 _
       (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 q85 _ q336 _
       (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 _ _ q60 _
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 _)))
     let q340 := HeckeWeil.Money.scale 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600 1 + q60
     let q341 := q340 + q336
     let q342 := q341 + q290
     have q343 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530421760000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 6932 q337 (q342 + q334) 1
       (HeckeWeil.Money.payLeft _ _ _ q334 _ q339)
     have q344 := HeckeWeil.Money.payLt _ _ _ _ _ _ q338 q343 HeckeWeil.Money.LogConst.upper
     have q345 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q95
     have q346 := HeckeWeil.Money.payRight _ _ _ q284 _ (HeckeWeil.Money.payRight _ _ _ q333 _ q345)
     have q347 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q305 _ q300)
     have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q347
     have q349 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payRight _ _ _ q284 _ q348)
     have q350 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
       (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q351 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q350
     have q352 := HeckeWeil.Money.NormLemma.tr _ _ _ q351 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q353 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q352
     have q354 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q353) (HeckeWeil.Money.NormLemma.rr q50)
     have q355 := HeckeWeil.Money.Translate.yes _ _ q354 (Param.t_big u)
     have q356 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q355
     have q357 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q342 _ q346) q349 q356
     have q358 := HeckeWeil.Money.payRight _ _ _ q341 _ (@HeckeWeil.Money.payLeft 70983680 _ q280 q28 q13 (@HeckeWeil.Money.payLeft 70983680 q14 q211 q279 q13 (@HeckeWeil.Money.payLeaf 70983680 70983680 q13)))
     let q359 := q305 + q55
     let q360 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q359 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q361 := HeckeWeil.Money.payLeft _ _ _ (q284 + q360) _ q358
     have q362 := HeckeWeil.Money.payRight _ _ _ q283 _ (@HeckeWeil.Money.payRight 70983680 _ _ q42 q47 (@HeckeWeil.Money.payRight 70983680 q140 _ q45 q47 (@HeckeWeil.Money.payLeaf 0 70983680 q47)))
     let q363 := q14 + q279 + q28
     let q364 := q341 + q363
     have q365 := HeckeWeil.Money.payRight _ _ _ q364 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q362)
     have q369 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q370 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q369)
     let q371 := q283 + q48
     have q372 := HeckeWeil.Money.payRight _ _ _ q364 _ (HeckeWeil.Money.payRight _ _ _ q371 _ q370)
     have q373 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822198507382990 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691075930654926
       (Real.log 1)
     have q374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q373)
     have q375 := HeckeWeil.Money.payLeft _ _ _ q363 _ (HeckeWeil.Money.payRight _ _ _ q340 _ q374)
     let q376 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q359
     have q377 := HeckeWeil.Money.payLeft _ _ _ (q371 + (q376 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q375
     have q378 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q384 := fun (q379 : 0 < q51) (q380 : 0 ≤ q50) => have q383 := (fun (q381 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q381 q380) q379 :);
       (HeckeWeil.Money.refuteLe _ _ q383 :)
     have q385 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q50)
     have q394 := fun (q386 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q387 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q389 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
       (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q386 :);
       have q390 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
       (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q387 :); have q393 := (fun (q388 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q391 := (HeckeWeil.Money.stepTL _ _ _ q390
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q388) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q389 q391) :) :); (HeckeWeil.Money.refuteLe _ _ q393 :)
     have q395 := HeckeWeil.Money.protectCut _ q394 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q304)
     let q398 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q56
     have q399 := HeckeWeil.Money.payLeft 241544946431584811901758748540622565561288364032 q398 q376 (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) q52 q397
     let q400 := q340 + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 6968982874540819731729911960202612970608435199999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513274438037916 (Real.log 1) + q10))
     have q401 := HeckeWeil.Money.payRight _ _ _ (q400 + q363) _ (HeckeWeil.Money.payRight _ _ _ q371 _ q399)
     have q402 := HeckeWeil.Money.payLeft _ _ _ q28 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561288364032 q279 _ q14 q17 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561288364032 _ _ q16 q17
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565562012397568 241544946431584811901758748540622565561288364032 q17)))
     let q403 := q371 + (q398 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q404 := HeckeWeil.Money.payLeft _ _ _ q403 _ (HeckeWeil.Money.payRight _ _ _ q400 _ q402)
     have q408 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q311) _ (HeckeWeil.Money.payLeaf 0 1 q51)
     have q409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q51) _ (HeckeWeil.Money.payLeaf 1 1 q311)
     have q414 := fun (q405 : q311 = q51) (q406 : q311 ≤ q5) => have q410 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q316 _ q408) (HeckeWeil.Money.payRight _ _ _ q316 _ q409) (HeckeWeil.Money.flipEq _ _ q405) :);
       have q413 := (fun (q407 : q5 < q51) => have q411 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q311 q5 (HeckeWeil.Money.payRight _ _ _ q316 _ q409) (@HeckeWeil.Money.payLeft 1 q316 _ _ q5
       (@HeckeWeil.Money.payLeaf 1 1 q5)) q406) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q51 (@HeckeWeil.Money.payLeft 1 q316 _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) (HeckeWeil.Money.payRight _ _ _ q316 _ q408) q407) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q410 q411) :) :); (HeckeWeil.Money.refuteLt _ _ q413 :)
     have q415 := HeckeWeil.Money.DB.logPosLe _ _ q199 (HeckeWeil.Money.flipEq _ _ q204)
     have q416 := HeckeWeil.Money.protectCut _ q414 (HeckeWeil.Money.DB.rpLog _ _ _ q324 q325) q415
     have q418 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958
       (Real.log 1)
     have q419 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 724033536 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q418)
     let q420 := q14 + (q16 + HeckeWeil.Money.scale 483089892863169623803517497081245131123300761600 q17) + q28
     have q421 := HeckeWeil.Money.payLeft _ _ _ q420 _ (HeckeWeil.Money.payRight _ _ _ q340 _ q419)
     have q422 := HeckeWeil.Money.payLeaf 724033536 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q423 := HeckeWeil.Money.payRight _ _ _ q340 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q422)
     have q424 := HeckeWeil.Money.payLeft _ _ _ q403 _ (HeckeWeil.Money.payLeft _ _ _ q420 _ q423)
     let q425 := q340 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637943052494 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q11) + q420
     have q426 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 1 (q340 + (HeckeWeil.Money.scale 724033536
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q11) + q420 + q403) (q425 + q403) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q424
     have q427 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637219018958 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q427)
     have q429 := HeckeWeil.Money.payRight _ _ _ q425 _ (HeckeWeil.Money.payRight _ _ _ q371 _ q428)
     have q435 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
     have q439 := fun (q430 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q431 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q433 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q430 :);
       have q434 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q431 :); have q438 := (fun (q432 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q436 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q435 q432 :);
       have q437 := (HeckeWeil.Money.stepTT _ _ _ q433 (HeckeWeil.Money.stepTL _ _ _ q434 q436) :); (HeckeWeil.Money.crash _ q437 :) :); (HeckeWeil.Money.refuteLe _ _ q438 :)
     have q440 := HeckeWeil.Money.protectCut _ q439 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q441 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q378 1) HeckeWeil.Money.DB.onePos q440
     have q442 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q403 _ q421) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q426 q429) q441
     have q445 := HeckeWeil.Money.payLeft _ _ _ q28 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800 q19 _ q14 q17 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800 q18 _ q16 q17
       (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561650380800 q17)))
     let q446 := HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529191794894 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q11
     let q447 := q61 + q446
     let q448 := q57 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561288364032 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 724033536 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 362016768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q449 := q371 + q448
     have q450 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payRight _ _ _ q447 _ q445)
     have q451 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655612883640320000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561650380800 1
     have q452 := HeckeWeil.Money.payLeft _ _ _ q446 _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q451)
     have q453 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payLeft _ _ _ q420 _ q452)
     have q454 := HeckeWeil.Money.payLeft _ _ _ q420 _ (@HeckeWeil.Money.payRight 30917753143242855923425119813199688391891248742400 _ q446 q340 _ (@HeckeWeil.Money.payLeft 30917753143242855923425119813199688391891248742400 _ _ q11 _
       (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217599999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256637943052494 30917753143242855923425119813199688391891248742400 _)))
     let q455 := q425 + q449
     have q456 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561650380800 128 q455 (q340 + q446 + q420 + q449) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q449 _ q454)
     have q457 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q450 q453) (HeckeWeil.Money.payNeg _ _ _ _ q456)
     have q458 := HeckeWeil.Money.payScale 709836800 340282366920938463463374607431768211456 (q447 + q29 + q449) q455 (q17 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q457
     have q461 := HeckeWeil.Money.payRight _ _ _ q282 _ (@HeckeWeil.Money.payRight 70983680 _ _ q37 q38 (@HeckeWeil.Money.payLeaf 70983680 70983680 q38))
     have q462 := HeckeWeil.Money.payLeft _ _ _ q448 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q461)
     let q463 := q62 + q446 + q29
     have q464 := HeckeWeil.Money.payLeft _ _ _ q29 _ (@HeckeWeil.Money.payRight 70983680 q446 _ q62 _ (@HeckeWeil.Money.payLeft 70983680 _ _ q11 _
       (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529191794894 70983680 _)))
     let q465 := q282 + q39 + q48 + q448
     let q466 := q62 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529262778574 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q11) + q29
     have q467 := HeckeWeil.Money.payScale 70983680 1 (q463 + q465) (q466 + q465) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q465 _ q464)
     have q468 := HeckeWeil.Money.payLeft _ _ _ q448 _ (@HeckeWeil.Money.payLeft 70983680 _ q40 q48 q32 (@HeckeWeil.Money.payLeft 70983680 q282 q33 q39 q32 (@HeckeWeil.Money.payLeaf 0 70983680 q32)))
     have q469 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q467 (HeckeWeil.Money.payRight _ _ _ q466 _ q468)
     have q475 := fun (q470 : 0 < q36) (q471 : 0 ≤ q5) => have q474 := (fun (q472 : q35 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q472 q471) q470 :); (HeckeWeil.Money.refuteLe _ _ q474 :)
     let q480 := HeckeWeil.Money.scale 2 q31
     let q481 := HeckeWeil.Money.scale 1 q35
     have q482 := HeckeWeil.Money.payLeft _ _ _ q481 _ (HeckeWeil.Money.payLeaf 0 1 q34)
     let q483 := HeckeWeil.Money.scale 0 q34
     let q484 := q483 + q481
     have q485 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payLeaf 2 1 q31)
     have q486 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payLeaf 3 1 q31)
     have q488 := HeckeWeil.Money.payRight _ _ _ q483 _ (HeckeWeil.Money.payLeaf 0 1 q35)
     let q489 := HeckeWeil.Money.scale 4 q31
     let q490 := HeckeWeil.Money.scale 0 q35
     have q491 := HeckeWeil.Money.payLeft _ _ _ q490 _ (HeckeWeil.Money.payLeaf 0 1 q34)
     let q493 := HeckeWeil.Money.scale 1 q34
     let q494 := q493 + q490
     have q495 := HeckeWeil.Money.payScale 1 2 (q480 + q494) (q489 + q494) q31 (@HeckeWeil.Money.payLeft 2 q480 q489 _ q31 (@HeckeWeil.Money.payLeaf 2 2 q31))
     have q496 := HeckeWeil.Money.payRight _ _ _ q493 _ (HeckeWeil.Money.payLeaf 0 1 q35)
     have q497 := HeckeWeil.Money.payRight 1 q494 (q493 + q481) q480 q35 q496
     have q501 := fun (q477 : q34 = q34) (q478 : q35 = q34) => have q487 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q480 _ q482) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q485 q486)
       (HeckeWeil.Money.weakenEq _ _ q477) :); have q492 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q489 _ q488) (HeckeWeil.Money.payRight _ _ _ q489 _ q491) (HeckeWeil.Money.weakenEq _ _ q478) :);
       have q500 := (fun (q479 : q480 < q35) => have q498 := (HeckeWeil.Money.stepLT _ _ _ q492 (HeckeWeil.Money.payLt _ _ _ _ _ _ q495 q497 q479) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q487 q498) :) :);
       (HeckeWeil.Money.refuteLt _ _ q500 :)
     have q507 := HeckeWeil.Money.payRight _ _ _ q466 _ (@HeckeWeil.Money.payRight 362016768 _ q448 q49 _ (@HeckeWeil.Money.payRight 362016768 _ _ q57 _ (@HeckeWeil.Money.payRight 362016768 _ _ _ _ q109)))
     let q508 := q466 + q58
     have q509 := HeckeWeil.Money.payScale 88383 4096 q508 (q466 + (q49 + q448)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q507
     have q510 := HeckeWeil.Money.payLeft _ _ _ q29 _ (@HeckeWeil.Money.payRight 1681221426 _ q12 q62 _ (@HeckeWeil.Money.payLeft 1681221426 _ _ q11 _
       (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485304217600000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648529262778574 1681221426 _)))
     have q511 := HeckeWeil.Money.payScale 88383 19022 q508 q63 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q58 _ q510)
     have q512 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q516 := fun (q1 : ¬q3 ≤ q2 * Param.X u ^ 10) => have q184 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q183 q1) :); have q185 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q147 q184) :);
       have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q146 (HeckeWeil.Money.weakenEq _ _ q185) :); have q209 := (HeckeWeil.Money.stepLL _ _ _ q133 (HeckeWeil.Money.stepLL _ _ _ q186 q208) :);
       have q224 := (HeckeWeil.Money.protectCut _ q223 (HeckeWeil.Money.stepLT _ _ _ q147 q184) :); have q225 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q224) :); have q226 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 70983680 q142 q191 _ q44 (HeckeWeil.Money.payLeft _ _ _ q114 _ q143)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q214 q218) q225 :); have q237 := (HeckeWeil.Money.protectCut _ q236 q224
       (HeckeWeil.Money.DB.evenNN q21 2) :); have q238 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q237) :); have q239 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q218 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q227 q230) q238 :);
       have q252 := (HeckeWeil.Money.protectCut _ q251 q237 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q253 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q252) :);
       have q254 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q230 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q241 q245) q253 :); have q255 := (HeckeWeil.Money.stepLL _ _ _ q226 (HeckeWeil.Money.stepLL _ _ _ q239 q254) :);
       have q256 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q94 q124) (HeckeWeil.Money.stepLL _ _ _ q209 q255) :); have q274 := (HeckeWeil.Money.protectCut _ q273 q252 (HeckeWeil.Money.DB.maxB q34 0) :);
       have q275 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q274 :); have q276 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q275) :); have q277 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q244 _ q259) q267 q276 :); have q293 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q5) (HeckeWeil.Money.relax _ _ q274) :); have q294 := (HeckeWeil.Money.weakenEq _ _
       (HeckeWeil.Money.DB.rpQ _ 0 9 q293) :); have q327 := (HeckeWeil.Money.protectCut _ q323 (HeckeWeil.Money.DB.rpLog _ _ _ q324 q325) q274 q326 :); have q328 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q327) :);
       have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q299 q303) q309 q328 :); have q330 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q287 q292 q294) q329 :);
       have q366 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q361 q365 (@HeckeWeil.Money.DB.logPosLt _ q46 q206 q184) :); have q367 := (HeckeWeil.Money.stepTT _ _ _ q344 (HeckeWeil.Money.stepLT _ _ _ q357 q366) :);
       have q368 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q277 q330) q367 :); have q396 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q378 _ _ _ (HeckeWeil.Money.Bridge.right 1)
       (HeckeWeil.Money.protectCut _ q384 q327 q385) q395 :); have q417 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q51) _ _ _ (HeckeWeil.Money.Bridge.right q5) q327 q416 :);
       have q443 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q401 q404 q417) q442 :); have q444 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q372 q377 q396) q443 :);
       have q459 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q5) 128 q274 :); have q460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q458 (@HeckeWeil.Money.payLeft 709836800 _ _ q449 q5
       (@HeckeWeil.Money.payLeft 709836800 q447 _ q29 q5 (@HeckeWeil.Money.payLeft 709836800 q61 q62 q446 q5 q7))) q459 :); have q476 := (HeckeWeil.Money.protectCut _ q475 q252 (HeckeWeil.Money.relax _ _ q274) :);
       have q502 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 9) q293 :); have q503 := (HeckeWeil.Money.DB.maxL _ _ (HeckeWeil.Money.DB.addNN _ _ q502 q502) :); have q504 := (HeckeWeil.Money.protectCut _ q501
       (HeckeWeil.Money.NormLemma.rr q34) q503 :); have q505 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q35) _ q480 _ (@HeckeWeil.Money.Bridge.dyadic _ q31 q32 (@HeckeWeil.Money.Bridge.right q31) 1) q476 q504 :);
       have q506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q463 _ q462) q469 q505 :); have q513 := (HeckeWeil.Money.stepLL _ _ _ q506 (HeckeWeil.Money.payLe _ _ _ _ _ _ q509 q511 q512) :);
       have q514 := (HeckeWeil.Money.stepTL _ _ _ q444 (HeckeWeil.Money.stepLL _ _ _ q460 q513) :); have q515 := (HeckeWeil.Money.stepLT _ _ _ q256 (HeckeWeil.Money.stepTT _ _ _ q368 q514) :); (HeckeWeil.Money.crash _ q515 :)
     exact Classical.byContradiction q516)

end Duo
end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
