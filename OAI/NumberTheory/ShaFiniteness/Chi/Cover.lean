-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Chi.Walk
public import OAI.NumberTheory.ShaFiniteness.Chi.Rebate
public import OAI.NumberTheory.ShaFiniteness.Activation.Negative

/-!
# Fixed shield and leakage bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Plate
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp} (P : Plate D W s)

lemma paid_pair {A B} (h : IsCompl A B) (ha : P.Cal A) (hb : P.Cal B) (u) {x : ℝ} (hx : 0 ≤ x) :
    let L := P.base u
    let R := P.shift u x L
    len ((P.red u A).cut L R) + len ((P.red u B).cut L R) = len (⊤ : (L.window R).Cut) := by
  have e := len_val A B
  rw [h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add] at e
  have k {C} (hc : P.Cal C) := P.idx_shift u hc.stable x (P.base u)
  have r : ∀ C (hc : P.Cal C), len ((P.red u C).cut (P.base u) (P.shift u x (P.base u))) =
      s.rate * len C * x := by
    intro C hc
    simpa only [hc.eq, Tower.Sub.idx_of_le _ (P.shift_pos u hx), W.unit, div_one] using k hc
  dsimp only
  rw [r A ha, r B hb, ← add_mul, ← mul_add, ← e, ← r ⊤ P.calibrated, P.red_top]
  simp

end Plate

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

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
    have e : 10/u.L * Chi.mult u c.q = 10 * scale c.q * u.P := by
      have := u.L_pos.ne'
      unfold Chi.mult; field_simp
    linarith only [h.lo,k.hi,e,show scale c.q ≤ 2 * scale c.q * u.P by (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2
                                                                        let q2 := scale c.q
                                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q4 := 2 * q2 * Param.P u
                                                                        let q5 : ℝ := Nat.cast (Param.r u)
                                                                        let q6 := Real.log q5
                                                                        have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ (HeckeWeil.Money.payLeaf 0 1000000 q6)
                                                                        let q8 : ℝ := Nat.cast u.t
                                                                        let q9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                                                                        let q10 := HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1000000 q9
                                                                        let q11 := Real.log (q5 ^ 100)
                                                                        let q12 := q5 ^ 100 * q2
                                                                        let q13 := Real.log q12
                                                                        let q14 := HeckeWeil.Money.scale 10000 q13
                                                                        let q15 := HeckeWeil.Money.scale 10000 q11 + q14
                                                                        let q16 := Real.log q2
                                                                        let q17 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * q12)
                                                                        let q18 := HeckeWeil.Money.scale 10000 q17
                                                                        let q19 := HeckeWeil.Money.scale 1000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8))
                                                                        let q20 := HeckeWeil.Money.scale 10000 q16 + (q18 + q19)
                                                                        let q21 := q15 + q20
                                                                        have q22 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q7)
                                                                        let q23 := HeckeWeil.Money.scale 0 q6
                                                                        let q24 := HeckeWeil.Money.scale 48045692 1 + q23
                                                                        let q25 := q24 + q10
                                                                        let q26 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 1000000 q6
                                                                        have q27 := HeckeWeil.Money.payScale 10000 100 (q25 + q21) (q26 + q10 + q21) q6 q22
                                                                        have q28 := HeckeWeil.Money.payRight _ _ _ q25 _ (@HeckeWeil.Money.payLeft 10000 q15 _ q20 q11 (@HeckeWeil.Money.payLeft 10000 _ _ q14 q11
                                                                          (@HeckeWeil.Money.payLeaf 10000 10000 q11)))
                                                                        have q29 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q5 100)
                                                                        let q30 := HeckeWeil.Money.scale 20000 q11 + q14
                                                                        have q31 := HeckeWeil.Money.payLeft _ _ _ (q30 + q20) _ (@HeckeWeil.Money.payRight 1000000 _ q10 q24 q9 (@HeckeWeil.Money.payRight 1000000 _ _ _ q9
                                                                          (@HeckeWeil.Money.payLeaf 0 1000000 q9)))
                                                                        have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q16) _ (@HeckeWeil.Money.payRight 1000000 q19 _ q18 _
                                                                          (@HeckeWeil.Money.payLeaf 1000000 1000000 _))
                                                                        let q33 := HeckeWeil.Money.scale 0 q9
                                                                        let q34 := HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q33
                                                                        let q35 := q24 + q34
                                                                        have q36 := HeckeWeil.Money.payRight _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q32)
                                                                        have q37 := HeckeWeil.Money.NormLemma.ticomm q8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                        have q38 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                        have q39 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q37 q38)
                                                                        have q40 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q27 q28 q29) (HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q36 q39)
                                                                        have q41 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payLeaf 10000 10000 q11)
                                                                        let q42 := HeckeWeil.Money.scale 0 q16
                                                                        let q43 := HeckeWeil.Money.scale 2000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8))
                                                                        let q44 := q18 + q43
                                                                        let q45 := q42 + q44
                                                                        have q46 := HeckeWeil.Money.payRight _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q41)
                                                                        have q47 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payLeaf 0 10000 q16)
                                                                        have q48 := HeckeWeil.Money.payRight 10000 q45 (HeckeWeil.Money.scale 10000 q16 + q44) q30 q16 q47
                                                                        have q49 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q46 (HeckeWeil.Money.payRight _ _ _ q35 _ q48)
                                                                        have q50 := HeckeWeil.Money.payRight 10000 q14 (HeckeWeil.Money.scale 20000 q13) (HeckeWeil.Money.scale 10000 q11) q13 (HeckeWeil.Money.payLeaf 10000 10000 q13)
                                                                        have q51 := HeckeWeil.Money.payRight _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q50)
                                                                        have q52 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                        have q53 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q8)
                                                                        have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q53
                                                                        have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q54
                                                                        have q56 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q55
                                                                        have q57 := HeckeWeil.Money.Translate.yes _ _ q56 (Param.r_eq u)
                                                                        have q58 := HeckeWeil.Money.stepTL _ _ _ q52 (HeckeWeil.Money.flipEq _ _ q57)
                                                                        have q59 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 q58) (scale_pos c.q)
                                                                        have q60 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q59)
                                                                        have q61 := HeckeWeil.Money.payLeft _ _ _ (q15 + q45) _ (@HeckeWeil.Money.payRight 10000 _ q34 q24 _ (@HeckeWeil.Money.payLeft 10000 _ _ q33 _
                                                                          (@HeckeWeil.Money.payLeaf 69310000 10000 _)))
                                                                        have q62 := HeckeWeil.Money.payRight _ _ _ q15 _ (@HeckeWeil.Money.payRight 10000 q44 _ q42 q17 (@HeckeWeil.Money.payLeft 10000 q18 _ q43 q17
                                                                          (@HeckeWeil.Money.payLeaf 10000 10000 q17)))
                                                                        let q63 := HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q33
                                                                        let q64 := q24 + q63
                                                                        have q65 := HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q12 _ (@HeckeWeil.Money.DB.scaleSame 1 0 q12) q59)
                                                                        have q66 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q61 q51) (HeckeWeil.Money.payRight _ _ _ q64 _ q62) (HeckeWeil.Money.flipEq _ _ q65)
                                                                        have q67 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q51 q60) q66
                                                                        let q68 := HeckeWeil.Money.scale 20000 q17
                                                                        let q69 := q15 + (q42 + (q68 + q43))
                                                                        have q70 := HeckeWeil.Money.payLeft _ _ _ q69 _ (@HeckeWeil.Money.payLeft 48045692 _ q24 q63 _ (@HeckeWeil.Money.payLeft 48045692 _ _ q23 _
                                                                          (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                        let q71 := HeckeWeil.Money.scale 0 1 + q23
                                                                        let q72 := q71 + q63 + q69
                                                                        have q73 := HeckeWeil.Money.payScale 6932 6931 q72 (q64 + q69) 1 q70
                                                                        have q74 := HeckeWeil.Money.payLeft _ _ _ q69 _ (@HeckeWeil.Money.payRight 69320000 q63 _ q71 _ (@HeckeWeil.Money.payLeft 69320000 _ _ q33 _
                                                                          (@HeckeWeil.Money.payLeaf 69310000 69320000 _)))
                                                                        let q75 := q71 + (HeckeWeil.Money.scale 138630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q33) + q69
                                                                        have q76 := HeckeWeil.Money.payScale 6932 10000 q72 q75 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q74
                                                                        have q77 := HeckeWeil.Money.payLt _ _ _ _ _ _ q73 q76 HeckeWeil.Money.LogConst.lower
                                                                        have q78 := HeckeWeil.Money.payLeft _ _ _ q69 _ (@HeckeWeil.Money.payRight 69310000 q34 _ q71 _ (@HeckeWeil.Money.payLeft 69310000 _ _ q33 _
                                                                          (@HeckeWeil.Money.payLeaf 69320000 69310000 _)))
                                                                        let q79 := q71 + q34 + q69
                                                                        have q80 := HeckeWeil.Money.payScale 6931 10000 q79 q75 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q78
                                                                        have q81 := HeckeWeil.Money.payLeft _ _ _ q23 _ (HeckeWeil.Money.payLeaf 0 48045692 1)
                                                                        have q82 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q81)
                                                                        have q83 := HeckeWeil.Money.payScale 6931 6932 q79 (q35 + q69) 1 q82
                                                                        have q84 := HeckeWeil.Money.payLt _ _ _ _ _ _ q80 q83 HeckeWeil.Money.LogConst.upper
                                                                        have q85 := HeckeWeil.Money.payRight _ _ _ q15 _ (@HeckeWeil.Money.payRight 1000000 _ _ q42 _ (@HeckeWeil.Money.payRight 1000000 q19 q43 q68 _
                                                                          (@HeckeWeil.Money.payLeaf 1000000 1000000 _)))
                                                                        have q86 := HeckeWeil.Money.DB.logPosLe _ _ q52 (HeckeWeil.Money.flipEq _ _ q57)
                                                                        have q87 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q35 _ q85) (@HeckeWeil.Money.payLeft 1000000 q35 _ _ q6
                                                                          (@HeckeWeil.Money.payLeft 1000000 q24 q26 q34 q6 q7)) q86
                                                                        have q88 := HeckeWeil.Money.payRight _ _ _ q15 _ (@HeckeWeil.Money.payRight 10000 _ _ q42 q17 (@HeckeWeil.Money.payLeft 10000 q18 q68 q19 q17
                                                                          (@HeckeWeil.Money.payLeaf 10000 10000 q17)))
                                                                        let q89 := q26 + q34
                                                                        have q90 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q2)
                                                                        have q91 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                        have q92 := HeckeWeil.Money.NormLemma.tr _ _ _ q91 (HeckeWeil.Money.NormLemma.rpnat q5 99)
                                                                        have q93 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q92
                                                                        have q94 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q90 q93
                                                                        have q95 := HeckeWeil.Money.NormLemma.tr _ _ _ q94 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q2 _)
                                                                          (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q12 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q2 _)))
                                                                        have q96 := HeckeWeil.Money.Translate.r_le _ q4 _ _ (HeckeWeil.Money.NormLemma.rr q2) q95
                                                                        have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1000000 q9)
                                                                        have q101 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payRight _ _ _ q26 _ q100)
                                                                        have q110 := fun (q102 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q103 : HeckeWeil.Money.scale 10000
                                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q105 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                          (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1)))
                                                                          (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q102 :);
                                                                          have q106 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                          (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                          (HeckeWeil.Money.payLeaf 0 48045692 1))) q103 :); have q109 := (fun (q104 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                          have q107 := (HeckeWeil.Money.stepTL _ _ _ q106 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                          (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q104) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q105 q107) :) :);
                                                                          (HeckeWeil.Money.refuteLe _ _ q109 :)
                                                                        have q111 := HeckeWeil.Money.protectCut _ q110 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                        have q112 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                        have q113 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                          (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                        have q114 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q113
                                                                        have q115 := HeckeWeil.Money.NormLemma.tr _ _ _ q114 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                        have q116 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q115
                                                                        have q117 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q116) (HeckeWeil.Money.NormLemma.rr q8)
                                                                        have q118 := HeckeWeil.Money.Translate.yes _ _ q117 (Param.t_big u)
                                                                        have q119 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q118
                                                                        have q120 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1000000 _) q101 (HeckeWeil.Money.DB.mulPP _ _ q111 q119)
                                                                        have q124 := fun (q1 : ¬q2 ≤ q4) => have q97 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q96 q1) :); have q98 := (HeckeWeil.Money.DB.logPosLt _ _
                                                                          (@HeckeWeil.Money.DB.Same.pos q12 _ (@HeckeWeil.Money.DB.scaleSame 1 0 q12) q59) q97 :); have q99 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                          (HeckeWeil.Money.payRight _ _ _ q89 _ q88) (@HeckeWeil.Money.payRight 10000 _ q21 q89 q16 (@HeckeWeil.Money.payRight 10000 _ q20 q15 q16
                                                                          (@HeckeWeil.Money.payLeft 10000 q42 _ _ q16 (HeckeWeil.Money.payLeaf 0 10000 q16)))) q98 :); have q121 := (HeckeWeil.Money.stepLT _ _ _ q87
                                                                          (HeckeWeil.Money.stepTT _ _ _ q99 q120) :); have q122 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q77 q84) q121 :);
                                                                          have q123 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q40 q67) q122 :); (HeckeWeil.Money.crash _ q123 :)
                                                                        exact Classical.byContradiction q124)]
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
   let q3 := Param.P u * (q2 * OfScientific.ofScientific 1 true 1)
   let q4 := q2 * Nat.cast (Param.r u) ^ 100
   let q5 := HeckeWeil.Money.scale 10 q4
   let q6 := HeckeWeil.Money.NormLemma.qp 0 9 * q4
   let q7 := HeckeWeil.Money.scale 0 q6
   let q8 := q5 + q7
   let q9 := HeckeWeil.Money.scale 10 q6
   have q10 := HeckeWeil.Money.payScale 1 10 q8 (q5 + q9) q6 (@HeckeWeil.Money.payRight 10 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10 _))
   have q11 := HeckeWeil.Money.payScale 1 1 q8 (HeckeWeil.Money.scale 11 q4 + q7) q4 (@HeckeWeil.Money.payLeft 1 q5 _ q7 q4 (@HeckeWeil.Money.payLeaf 10 1 q4))
   have q12 := HeckeWeil.Money.weakenEq q9 (HeckeWeil.Money.scale 1 q4) (HeckeWeil.Money.DB.mulScale 0 9 q4)
   have q13 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
   have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q13 (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q15 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
   have q16 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) (HeckeWeil.Money.NormLemma.tr _ _ _ q14 q15)
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q18 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
   have q19 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q20 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q21 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q22 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q20 q21
   have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q19 q22)
   have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q23) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q24
   have q26 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ q18 (HeckeWeil.Money.NormLemma.tr _ _ _ q25 q26)
   have q28 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q27
   have q29 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q28
   have q30 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
   have q31 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q16 (HeckeWeil.Money.NormLemma.tr _ _ _ q29 q30)
   have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ q31 (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ q2 _))
   have q33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q16
   have q34 := HeckeWeil.Money.Translate.r_le q3 (q2 * Param.P u) _ _ q32 q33
   have q37 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q38 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
   have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q38
   have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q39
   have q41 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q13 q40) (Param.r_eq u)
   have q42 := HeckeWeil.Money.stepTL _ _ _ q37 (HeckeWeil.Money.flipEq _ _ q41)
   have q43 := HeckeWeil.Money.DB.mulPP _ _ (scale_pos c.q) (HeckeWeil.Money.DB.evenPos _ 100 q42)
   have q44 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 1 q4 + q9)
   have q45 := HeckeWeil.Money.payLeft 9 (HeckeWeil.Money.scale 1 q4) q5 q9 q4 (HeckeWeil.Money.payLeaf 1 9 q4)
   have q48 := fun (q1 : ¬q3 ≤ q2 * Param.P u) => have q35 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q34 q1) :); have q36 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10 _ _ q7 q4
     (@HeckeWeil.Money.payLeaf 1 10 q4)) (@HeckeWeil.Money.payRight 10 q7 q9 _ q6 (@HeckeWeil.Money.payLeaf 0 10 q6)) q35 :); have q46 := (HeckeWeil.Money.stepTT _ _ _ q36 (HeckeWeil.Money.payLt _ _ _ _ _ _ q44 q45 q43) :);
     have q47 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q10 q11 q12) q46 :); (HeckeWeil.Money.crash _ q47 :)
   exact Classical.byContradiction q48)

namespace Duo
variable {c} (m : c.Duo)

set_option maxHeartbeats 4000000 in
lemma shield (t : ℝ) (ht : t ∈ band u) :
    ∃ x, gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive_nn w t ∧
      len ((c.day w).trace (cut (m.fst w) t) ⊓ c.cover w x)
        ≤ scale c.q * u.P / u.L ^ (0.9:ℝ) := by
  obtain ⟨x,h⟩ := m.sample w (t := t) ⟨by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : ℝ := Nat.cast u.t
                                           let q3 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2
                                           let q4 : ℝ := Nat.cast (Param.r u)
                                           let q5 := Real.log q4
                                           have q6 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                           have q16 := fun (q7 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :); have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :);
                                             have q15 := (fun (q9 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                             (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q12 q9 :); have q14 := (HeckeWeil.Money.stepTT _ _ _ q10 (HeckeWeil.Money.stepTT _ _ _ q11 q13) :);
                                             (HeckeWeil.Money.crash _ q14 :) :); (HeckeWeil.Money.refuteLt _ _ q15 :)
                                           have q17 := HeckeWeil.Money.protectCut _ q16 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q18 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                             (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2) HeckeWeil.Money.DB.onePos q17
                                           have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                           have q21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q20
                                           have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q21 (@HeckeWeil.Money.NormLemma.ti1' _)
                                           have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q22
                                           have q24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q2)
                                           have q25 := HeckeWeil.Money.Translate.yes _ _ q24 (Param.t_big u)
                                           have q26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q25
                                           let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q2)
                                           have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q28) _ (HeckeWeil.Money.payLeaf 0 1 q3)
                                           have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q31
                                           have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3) _ (HeckeWeil.Money.payLeaf 1 1 q28)
                                           have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q33
                                           have q39 := fun (q27 : q28 = q3) (q29 : q28 ≤ q5) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q27) :); have q38 := (fun (q30 : q5 < q3) =>
                                             have q36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q28 q5 q34 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q29)
                                             (@HeckeWeil.Money.payLt 0 _ _ _ q5 q3 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q32 q30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :);
                                             (HeckeWeil.Money.refuteLt _ _ q38 :)
                                           have q40 := HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q42 := HeckeWeil.Money.DB.rpPos _ q2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q2)
                                           have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q43
                                           have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q44
                                           have q46 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q45
                                           have q47 := HeckeWeil.Money.Translate.yes _ _ q46 (Param.r_eq u)
                                           have q48 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
                                           have q49 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q48
                                           have q50 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q3) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q18 q26) q49
                                           let q52 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
                                           have q56 := fun (q51 : q52 ≤ 0) => have q55 := (fun (q53 : 0 < q5) => have q54 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q53 :);
                                             (HeckeWeil.Money.absurdLt _ _ q54 q51 :) :); (HeckeWeil.Money.refuteLt _ _ q55 :)
                                           let q58 := HeckeWeil.Money.scale 1 q52
                                           let q59 := HeckeWeil.Money.scale 100 q5
                                           let q61 := q4 ^ 100
                                           let q62 := Real.log q61
                                           let q63 := q52 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                           let q64 := Real.log q63
                                           let q72 := Real.log q2
                                           have q85 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1) _
                                             (HeckeWeil.Money.payLeaf 0 7098368000 q5)
                                           have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q85
                                           let q87 := Real.log q5
                                           let q88 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q87
                                           let q89 := Real.log q52
                                           let q90 := HeckeWeil.Money.scale 7098368 q89
                                           let q91 := q88 + q90
                                           let q92 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log 1) + HeckeWeil.Money.scale 70983680 q62 + q91
                                           let q93 := HeckeWeil.Money.scale 70983680 q64
                                           let q94 := Real.log q3
                                           let q95 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q94
                                           let q96 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 (Real.log
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q95
                                           let q97 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93 + q96
                                           let q98 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q72
                                           let q99 := q98 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                           let q100 := q97 + (q99 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           have q101 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q86)
                                           let q102 := HeckeWeil.Money.scale 0 q5
                                           let q103 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q102
                                           let q104 := q103 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q105 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + HeckeWeil.Money.scale 7098368000 q5
                                           let q106 := q105 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q92 + q100
                                           have q107 := HeckeWeil.Money.payScale 70983680 100 (q104 + q92 + q100) q106 q5 q101
                                           have q108 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 (Real.log 1)) _
                                             (HeckeWeil.Money.payLeaf 70983680 70983680 q62)
                                           have q109 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q108)
                                           have q111 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                           have q112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q111)
                                           let q113 := HeckeWeil.Money.scale 141967360 q62
                                           let q114 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log 1) + q113 + q91
                                           have q115 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q112)
                                           let q116 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 1 + q102
                                           let q117 := q116 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q118 := q117 + q114
                                           let q119 := q118 + q100
                                           have q120 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q119
                                             (q104 + q114 + q100) 1 q115
                                           have q121 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                           have q122 := HeckeWeil.Money.payLeft _ _ _
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q121
                                           have q123 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q122)
                                           have q124 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 1 q119 (q116 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q114 + q100) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                             (HeckeWeil.Money.payLeft _ _ _ q100 _ q123)
                                           have q126 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                           have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ q98 _ q126)
                                           have q128 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q127)
                                           have q130 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 2415449464315848119017587485406225655616489611264
                                             (Real.log 1)
                                           have q131 := HeckeWeil.Money.payLeft _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q130)
                                           let q132 := q98 + HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                           let q133 := q132 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                           have q134 := HeckeWeil.Money.payLeft _ _ _ (q97 + q133) _ (HeckeWeil.Money.payRight _ _ _ q117 _ q131)
                                           have q137 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                           have q138 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q137)
                                           let q139 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402
                                             (Real.log 1) + q113 + q91
                                           let q140 := q117 + q139
                                           have q141 := HeckeWeil.Money.payRight _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q138)
                                           have q142 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                           have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q142
                                           let q144 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93 + q96
                                           have q145 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q143)
                                           let q146 := q132 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                           let q147 := q144 + q146
                                           let q148 := q140 + q147
                                           have q149 := HeckeWeil.Money.payScale 7098368 1 (q140 + (q144 + q133)) q148 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q140 _ q145)
                                           have q150 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                           have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q150
                                           have q152 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q151)
                                           have q153 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q149 (HeckeWeil.Money.payRight _ _ _ q140 _ q152)
                                           have q155 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 14196736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q155
                                           have q157 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q156)
                                           let q158 := q116 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           have q159 := HeckeWeil.Money.payScale 7098368 2 q148 (q158 + q139 + q147) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q147 _ q157)
                                           have q160 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402 7098368
                                             (Real.log 1)
                                           have q161 := HeckeWeil.Money.payLeft _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q160)
                                           have q162 := HeckeWeil.Money.payLeft _ _ _ q147 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q161)
                                           have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 70983680 q64)
                                           have q165 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q164)
                                           let q166 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                             (Real.log 1) + q113
                                           let q167 := q158 + (q166 + q91)
                                           let q168 := HeckeWeil.Money.scale 0 q64
                                           let q169 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q168 + q96 + q146
                                           let q170 := q167 + q169
                                           have q171 := HeckeWeil.Money.payScale 7098368 10 q170 (q167 + q147) q64 (HeckeWeil.Money.payRight _ _ _ q167 _ q165)
                                           have q172 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 7098368 q91 _ q166 q89 (@HeckeWeil.Money.payRight 7098368 q90 _ q88 q89
                                             (@HeckeWeil.Money.payLeaf 7098368 7098368 q89)))
                                           have q173 := HeckeWeil.Money.payScale 7098368 1 q170 (q158 + (q166 + (q88 + HeckeWeil.Money.scale 14196736 q89)) + q169) q89 (HeckeWeil.Money.payLeft _ _ _ q169 _ q172)
                                           have q175 := HeckeWeil.Money.payRight _ _ _ q167 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q146 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q96 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q168 _ q137)))
                                           have q176 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 7098368 q91 _ q166 q87 (@HeckeWeil.Money.payLeft 7098368 q88 _ q90 q87
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 7098368 q87)))
                                           let q177 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q168
                                           let q178 := q177 + q96
                                           have q179 := HeckeWeil.Money.payLeft _ _ _ (q178 + q146) _ q176
                                           have q186 := fun (q180 : 0 < q63) (q181 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q182 : 0 ≤ q52) => have q185 := (fun (q183 : q52 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                             (HeckeWeil.Money.DB.rpZeroPos _ _ q181 q182 q183) q180 :); (HeckeWeil.Money.refuteLe _ _ q185 :)
                                           let q190 := HeckeWeil.Money.scale 0 q72 + HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                           have q191 := HeckeWeil.Money.payLeft _ _ _ q190 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q96 q177 _
                                             (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ q95 _
                                             (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 2415449464315848119017587485406225655616496709632 _)))
                                           let q192 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616510906368 q87 + q90
                                           let q193 := q166 + q192
                                           let q194 := q158 + q193
                                           have q195 := HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616496709632 q72
                                           have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q195
                                           have q197 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q196
                                           have q198 := HeckeWeil.Money.payRight _ _ _ q194 _ (HeckeWeil.Money.payRight _ _ _ q178 _ q197)
                                           have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q194 _ q191) q198
                                           have q200 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 q94
                                           let q201 := HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 q94
                                           have q202 := HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q95 q201
                                             (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 (Real.log (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)))) q94 q200
                                           have q203 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q177 _ q202)
                                           have q207 := HeckeWeil.Money.payLeaf 14196736 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q207
                                           have q209 := HeckeWeil.Money.payLeft _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q208)
                                           let q210 := q177 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q201)
                                           let q211 := q210 + q190
                                           let q212 := q116 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) + q193 + q211
                                           have q213 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 10000 q212
                                             (q194 + q211) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q211 _ q209)
                                           have q214 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1
                                           have q215 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q214)
                                           have q216 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q193 _ q215)
                                           let q217 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000004830898928631696238035174970812451311233007616000 1 + q102
                                           let q218 := q217 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q219 := q218 + q193
                                           have q220 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 6932 q212
                                             (q219 + q211) 1 q216
                                           have q222 := HeckeWeil.Money.payRight _ _ _ q219 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q190 q210 _
                                             (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ _ _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ _ _ _ q126)))
                                           have q223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q195
                                           have q224 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q223
                                           have q225 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q224)
                                           have q226 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           have q227 := HeckeWeil.Money.payRight _ _ _ q177 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q226)
                                           let q228 := q99 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                           have q229 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q227)
                                           have q230 := HeckeWeil.Money.payRight _ _ _ q218 _
                                             (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 q166 _ q192 _
                                             (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 _ _ q113 _
                                             (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 _)))
                                           let q231 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q201
                                           have q232 := HeckeWeil.Money.payLeft _ _ _ (q177 + q231 + q228) _ q230
                                           have q238 := fun (q233 : 0 < q3) (q234 : 0 ≤ q2) => have q237 := (fun (q235 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                             (HeckeWeil.Money.DB.mulBN _ _ q235 q234) q233 :); (HeckeWeil.Money.refuteLe _ _ q237 :)
                                           have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q200
                                           let q242 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q95
                                           have q243 := HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q242 q231 q177 q94 q241
                                           let q244 := HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                             (Real.log 1) + q113
                                           have q245 := HeckeWeil.Money.payRight _ _ _ (q218 + (q244 + q192)) _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q243)
                                           have q246 := HeckeWeil.Money.payRight _ _ _ q218 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q192 _ q244 q87
                                             (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ q90 q87
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616510906368 2415449464315848119017587485406225655616496709632 q87)))
                                           let q247 := q177 + q242 + q228
                                           let q249 := q103 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           have q250 := HeckeWeil.Money.payRight _ _ _ q249 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808000 q91 _ q244 q87
                                             (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808000 q88 _ q90 q87
                                             (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 q87)))
                                           have q251 := HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 1
                                           have q252 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q251)
                                           let q253 := q244 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616000 q87 + q90)
                                           have q254 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q252)
                                           have q255 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q250) q254
                                           have q256 := HeckeWeil.Money.payLeaf 14196736 309177531432428559234251198131996883918912487424000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q256
                                           have q258 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q257)
                                           let q259 := q218 + q253 + q247
                                           have q260 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808000 128 q259 (q217 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q253 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q247 _ q258)
                                           have q261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q255 (HeckeWeil.Money.payNeg _ _ _ _ q260)
                                           let q262 := q244 + q91
                                           have q263 := HeckeWeil.Money.payScale 7098368000 340282366920938463463374607431768211456 (q249 + q262 + q247) q259 (q87 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) q261
                                           have q268 := fun (q264 : 0 < q52) => have q267 := (fun (q265 : q5 ≤ 0) => have q266 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q5) q265 :);
                                             (HeckeWeil.Money.absurdLe _ _ q266 q264 :) :); (HeckeWeil.Money.refuteLe _ _ q267 :)
                                           let q272 := q105 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           have q273 := HeckeWeil.Money.payRight _ _ _ q272 _
                                             (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ q244 q91 _
                                             (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ _ q113 _
                                             (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _)))
                                           have q274 := HeckeWeil.Money.payLeaf 309177531432428559234251198131996883918912501620736 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q274
                                           have q276 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q275)
                                           let q277 := q105 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q278 := q277 + q114
                                           have q279 := HeckeWeil.Money.payScale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 1
                                             (q272 + q114 + q247) (q278 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q247 _ q276)
                                           have q280 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           have q281 := HeckeWeil.Money.payRight _ _ _ q177 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q280)
                                           have q282 := HeckeWeil.Money.payRight _ _ _ q278 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q281)
                                           have q284 := HeckeWeil.Money.payLeft _ _ _ q228 _ (@HeckeWeil.Money.payLeft 70983680 q177 _ q96 q64 (@HeckeWeil.Money.payRight 70983680 q168 q93 _ q64 (HeckeWeil.Money.payLeaf 0 70983680 q64)))
                                           let q285 := q277 + q92
                                           let q287 := q285 + q100
                                           have q288 := HeckeWeil.Money.payScale 1733 4096 q287 (q285 + (q97 + q228)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 7098368 q100 _ q285 _
                                             (@HeckeWeil.Money.payRight 7098368 _ q228 q97 _ (@HeckeWeil.Money.payRight 7098368 _ _ q99 _ q143)))
                                           have q289 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874 32965126
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q289
                                           have q291 := HeckeWeil.Money.payLeft _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q290)
                                           have q292 := HeckeWeil.Money.payScale 1733 19022 q287 q106 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q100 _ q291)
                                           have q298 := fun (q57 : q58 = q59 → q28 = q3 → 0 < q52 → q5 ≤ q28 → 0 < q3) (q60 : q62 ≤ q64) (q65 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q66 : q3 ≤ q5) (q67 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q68 : 0 < q63) (q69 : q5 ≤ q28) (q70 : q28 = q3) (q71 : Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q72) (q73 : HeckeWeil.Money.scale 4096 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q74 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q75 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0)) (q76 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q77 : Real.log 1 = 0) (q78 : 0 ≤ q2)
                                             (q79 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                             (q80 : HeckeWeil.Money.scale 1
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                             (q81 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q82 : q58 = q59) (q83 : q62 = q59) => have q110 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q107 (HeckeWeil.Money.payLeft _ _ _ q100 _ q109)
                                             (HeckeWeil.Money.flipEq _ _ q83) :); have q125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q120 q124 (@HeckeWeil.Money.flipEq _ _ q80) :); have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (HeckeWeil.Money.payLeft _ _ _ q100 _ q123) q128 (@HeckeWeil.Money.flipEq _ _ q79) :); have q135 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (@HeckeWeil.Money.payZero 2415449464315848119017587485406225655616489611264 _) q134 (HeckeWeil.Money.flipEq _ _ q77) :); have q136 := (HeckeWeil.Money.stepLL _ _ _
                                             (HeckeWeil.Money.stepLL _ _ _ q110 q125) (HeckeWeil.Money.stepLL _ _ _ q129 q135) :); have q154 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q153 (@HeckeWeil.Money.weakenEq _ _ q75) :);
                                             have q163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q140 _ q152) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 q162) (@HeckeWeil.Money.weakenEq _ _ q74) :);
                                             have q283 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q273) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q279 q282) q65 :); have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (@HeckeWeil.Money.payLeft 70983680 _ q278 _ q62 (@HeckeWeil.Money.payRight 70983680 q92 q114 q277 q62 (HeckeWeil.Money.payLeft _ _ _ q91 _ q108)))
                                             (HeckeWeil.Money.payRight _ _ _ q285 _ q284) q60 :); have q293 := (HeckeWeil.Money.stepLL _ _ _ q286 (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 q292 q73) :); have q297 := (fun (q84 : 0 ≤ q52) =>
                                             have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q171 q173 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q52 0 9 q84)) :); have q187 := (HeckeWeil.Money.DB.mulLogP _ _
                                             (HeckeWeil.Money.protectCut _ q186 q68 q81 q84) :); have q188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q169 _ q172) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q175 q179)
                                             (HeckeWeil.Money.weakenEq _ _ q187) :); have q189 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q154 q163) (HeckeWeil.Money.stepLL _ _ _ q174 q188) :); have q204 := (q57 q82 q70
                                             (HeckeWeil.Money.protectCut _ q186 q68 q81 q84) q69 :); have q205 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q204) :); have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q199
                                             (HeckeWeil.Money.payRight _ _ _ q194 _ q203) q205 :); have q221 := (HeckeWeil.Money.stepLT _ _ _ q206 (HeckeWeil.Money.payLt _ _ _ _ _ _ q213 q220 q76) :);
                                             have q239 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q6 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q238 q204 q78) q67 :); have q240 := (HeckeWeil.Money.stepLT _ _ _
                                             (HeckeWeil.Money.payLe _ _ _ _ _ _ q222 q225 q71) (HeckeWeil.Money.payLt _ _ _ _ _ _ q229 q232 q239) :); have q248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q245
                                             (HeckeWeil.Money.payLeft _ _ _ q247 _ q246) (@HeckeWeil.Money.Bridge.cmpLe _ q3 q94 (HeckeWeil.Money.Bridge.right q3) _ q5 q87 (HeckeWeil.Money.Bridge.right q5) q204 q66) :);
                                             have q269 := (HeckeWeil.Money.protectCut _ q268 (HeckeWeil.Money.protectCut _ q186 q68 q81 q84) :); have q270 := (HeckeWeil.Money.Bridge.tangent _ _ _
                                             (HeckeWeil.Money.Bridge.right q5) 128 q269 :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q263 (@HeckeWeil.Money.payLeft 7098368000 _ _ q247 q5
                                             (@HeckeWeil.Money.payLeft 7098368000 q249 _ q262 q5 (@HeckeWeil.Money.payLeft 7098368000 q103 q105 _ q5 q85))) q270 :); have q294 := (HeckeWeil.Money.stepLT _ _ _
                                             (HeckeWeil.Money.stepLL _ _ _ q248 q271) (HeckeWeil.Money.stepTL _ _ _ q283 q293) :); have q295 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q221 q240) q294 :);
                                             have q296 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q136 q189) q295 :); (HeckeWeil.Money.crash _ q296 :) :); (HeckeWeil.Money.refuteLe _ _ q297 :)
                                           let q304 := HeckeWeil.Money.scale 0 q52
                                           let q305 := HeckeWeil.Money.scale 100 q3
                                           let q306 := q305 + HeckeWeil.Money.scale 100 q28
                                           let q307 := q59 + q304 + q306
                                           have q308 := HeckeWeil.Money.payScale 1 1 q307 (q59 + q58 + q306) q52 (@HeckeWeil.Money.payLeft 1 _ _ _ q52 (@HeckeWeil.Money.payRight 1 _ q58 q59 q52 (@HeckeWeil.Money.payLeaf 0 1 q52)))
                                           let q309 := HeckeWeil.Money.scale 200 q5 + q304
                                           have q310 := HeckeWeil.Money.payScale 1 100 q307 (q309 + q306) q5 (@HeckeWeil.Money.payLeft 100 _ _ q306 q5 (@HeckeWeil.Money.payLeft 100 q59 _ q304 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
                                           have q312 := HeckeWeil.Money.payRight _ _ _ q305 _ (HeckeWeil.Money.payLeaf 0 100 q28)
                                           let q313 := HeckeWeil.Money.scale 0 q28
                                           have q314 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payLeaf 100 100 q3)
                                           let q316 := HeckeWeil.Money.scale 200 q3 + q313
                                           have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5) _ (HeckeWeil.Money.payLeaf 0 1 q52)
                                           have q323 := fun (q299 : q58 = q59) (q300 : q28 = q3) (q301 : 0 < q52) (q302 : q5 ≤ q28) => have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q308 q310 (HeckeWeil.Money.weakenEq _ _ q299) :);
                                             have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q309 _ q312) (HeckeWeil.Money.payRight _ _ _ q309 _ q314) (HeckeWeil.Money.weakenEq _ _ q300) :);
                                             have q318 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q309 + q316)) (HeckeWeil.Money.payLeft _ _ _ q316 _ q317) q301 :); have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q59 _ q58 q5 (@HeckeWeil.Money.payLeaf 100 100 q5))) (@HeckeWeil.Money.payRight 100 _ q306 _ q28 q312) q302 :);
                                             have q322 := (fun (q303 : q3 ≤ 0) => have q320 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q3 _ (@HeckeWeil.Money.payRight 100 _ q316 _ q3 q314)
                                             (@HeckeWeil.Money.payZero 100 _) q303) q319 :); have q321 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q311 q315) (HeckeWeil.Money.stepTL _ _ _ q318 q320) :);
                                             (HeckeWeil.Money.crash _ q321 :) :); (HeckeWeil.Money.refuteLe _ _ q322 :)
                                           have q324 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
                                           let q326 := -q61
                                           let q328 := -q63
                                           have q332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q326) _ (HeckeWeil.Money.payLeaf 0 1 q61)
                                           let q333 := HeckeWeil.Money.scale 1 q328
                                           have q334 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 t + (HeckeWeil.Money.scale 1 q63 + q333)) _ q332
                                           have q336 := HeckeWeil.Money.payLeft _ _ _ q333 _ (HeckeWeil.Money.payLeaf 1 1 q63)
                                           have q337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 t) _ q336
                                           let q338 := HeckeWeil.Money.scale 0 q61
                                           let q339 := q338 + HeckeWeil.Money.scale 0 q326
                                           have q340 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q339 _ q337)
                                           let q341 := HeckeWeil.Money.scale 2 q63
                                           have q342 := HeckeWeil.Money.payRight _ _ _ q341 _ (HeckeWeil.Money.payLeaf 1 1 q328)
                                           have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 t) _ q342
                                           let q345 := q341 + HeckeWeil.Money.scale 2 q328
                                           have q346 := HeckeWeil.Money.payLeft _ _ _ q345 _ (HeckeWeil.Money.payLeaf 0 1 t)
                                           have q347 := HeckeWeil.Money.payRight _ _ _ q338 _ (HeckeWeil.Money.payLeaf 0 1 q326)
                                           have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 t + q345) _ q347
                                           have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 t) _ q342
                                           let q351 := q338 + HeckeWeil.Money.scale 1 q326
                                           have q352 := HeckeWeil.Money.payLeft _ _ _ (q341 + q333) _ (HeckeWeil.Money.payLeaf 0 1 t)
                                           have q358 := fun (q325 : q326 = q326) (q327 : q328 = q328) (q329 : t < q326) (q330 : q328 ≤ t) => have q335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q326
                                             (@HeckeWeil.Money.payRight 1 _ _ _ q326 (@HeckeWeil.Money.payLeaf 0 1 q326))) (HeckeWeil.Money.payNeg _ _ _ _ q334) (HeckeWeil.Money.weakenEq _ _ q325) :);
                                             have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q340 (HeckeWeil.Money.payRight _ _ _ q339 _ q343) (HeckeWeil.Money.flipEq _ _ q327) :); have q349 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                             (HeckeWeil.Money.payRight _ _ _ q339 _ q346) q348 q329 :); have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q351 _ q350)
                                             (HeckeWeil.Money.payRight _ _ _ q351 _ q352) q330 :); have q357 := (fun (q331 : q63 < q61) => have q354 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q351 q63 q337)
                                             (@HeckeWeil.Money.payLeft 1 q351 _ _ q61 (@HeckeWeil.Money.payLeft 1 q338 _ _ q61 (HeckeWeil.Money.payLeaf 0 1 q61))) q331 :); have q355 := (HeckeWeil.Money.stepTT _ _ _ q349
                                             (HeckeWeil.Money.stepLT _ _ _ q353 q354) :); have q356 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q335 q344) q355 :); (HeckeWeil.Money.crash _ q356 :) :);
                                             (HeckeWeil.Money.refuteLt _ _ q357 :)
                                           have q359 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                           have q360 := HeckeWeil.Money.NormLemma.tr _ _ _ q359 (HeckeWeil.Money.NormLemma.rpnat q4 99)
                                           have q361 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q360
                                           have q362 := HeckeWeil.Money.Translate.r_le (-Param.P u) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q361) (HeckeWeil.Money.NormLemma.rr t)
                                           have q364 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                           have q365 := HeckeWeil.Money.NormLemma.ticomm q5 (HeckeWeil.Money.NormLemma.qp 99 0)
                                           have q366 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                           have q367 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                           have q368 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                           have q369 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                           have q370 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q368 q369
                                           have q371 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q367 q370)
                                           have q372 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q371) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                           have q373 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q372
                                           have q374 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                           have q375 := HeckeWeil.Money.NormLemma.tr _ _ _ q366 (HeckeWeil.Money.NormLemma.tr _ _ _ q373 q374)
                                           have q376 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q375
                                           have q377 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q364 q365) q376
                                           have q378 := HeckeWeil.Money.Translate.r_le (-scope u) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q377) (HeckeWeil.Money.NormLemma.rr t)
                                           have q379 := HeckeWeil.Money.Translate.yes _ _ q378 (And.left ht)
                                           have q387 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                           have q391 := fun (q382 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q383 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q385 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q382 :); have q386 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q383 :);
                                             have q390 := (fun (q384 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q388 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _
                                             (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q387 q384 :); have q389 := (HeckeWeil.Money.stepTT _ _ _ q385 (HeckeWeil.Money.stepTL _ _ _ q386 q388) :);
                                             (HeckeWeil.Money.crash _ q389 :) :); (HeckeWeil.Money.refuteLe _ _ q390 :)
                                           have q392 := HeckeWeil.Money.protectCut _ q391 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q393 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                             (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 1) HeckeWeil.Money.DB.onePos q392
                                           have q402 := fun (q394 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q395 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q397 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q394 :); have q398 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q395 :);
                                             have q401 := (fun (q396 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q399 := (HeckeWeil.Money.stepTL _ _ _ q398 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                             (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q396) :);
                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q397 q399) :) :); (HeckeWeil.Money.refuteLe _ _ q401 :)
                                           have q403 := HeckeWeil.Money.protectCut _ q402 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q415 := fun (q404 : q326 = q326) (q405 : q328 = q328) (q406 : t < q326) (q407 : q328 ≤ t) (q408 : 0 < q61) => have q410 := (HeckeWeil.Money.stepLT _ _ _
                                             (@HeckeWeil.Money.payLe 1 _ _ _ q326 q326 (@HeckeWeil.Money.payLeft 1 _ _ _ q326 (@HeckeWeil.Money.payRight 1 _ _ _ q326 (HeckeWeil.Money.payLeaf 0 1 q326))) (HeckeWeil.Money.payNeg _ _ _ _ q334)
                                             (@HeckeWeil.Money.weakenEq q326 q326 q404)) (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q328 q328 q340 (HeckeWeil.Money.payRight _ _ _ q339 _ q343)
                                             (@HeckeWeil.Money.flipEq q328 q328 q405)) (@HeckeWeil.Money.payLt 0 _ _ _ t q326 (HeckeWeil.Money.payRight _ _ _ q339 _ q346) q348 q406)) :); have q414 := (fun (q409 : q63 ≤ 0) =>
                                             have q411 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q61 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q351 _ _ q61 (@HeckeWeil.Money.payLeft 1 q338 _ _ q61
                                             (HeckeWeil.Money.payLeaf 0 1 q61))) q408) (@HeckeWeil.Money.payLe 1 _ _ _ q63 _ (@HeckeWeil.Money.payRight 1 _ _ _ q63 q337) (@HeckeWeil.Money.payZero 1 _) q409) :);
                                             have q412 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q328 t (HeckeWeil.Money.payRight _ _ _ q351 _ q350) (HeckeWeil.Money.payRight _ _ _ q351 _ q352) q407) q411 :);
                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q410 q412) :) :); (HeckeWeil.Money.refuteLe _ _ q414 :)
                                           have q417 := HeckeWeil.Money.DB.logPosLe _ _ q324 (HeckeWeil.Money.weakenEq _ _ q47)
                                           have q418 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                           have q419 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                           have q420 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                           have q423 := fun (q1 : ¬-Param.P u ≤ t) => have q363 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q362 q1) :); have q380 := (HeckeWeil.Money.protectCut _ q358
                                             (HeckeWeil.Money.NormLemma.rr q326) (HeckeWeil.Money.NormLemma.rr q328) q363 q379 :); have q381 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q61) _ _ _
                                             (HeckeWeil.Money.Bridge.right q63) (HeckeWeil.Money.DB.evenPos _ 100 q324) q380 :); have q416 := (HeckeWeil.Money.protectCut _ q415 (HeckeWeil.Money.NormLemma.rr q326)
                                             (HeckeWeil.Money.NormLemma.rr q328) q363 q379 (HeckeWeil.Money.DB.evenPos _ 100 q324) :); have q421 := (HeckeWeil.Money.protectCut _ q298
                                             (HeckeWeil.Money.protectCut _ q323) q381 q393 q49 q403 q416 q417 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) (@HeckeWeil.Money.DB.logPosLe _ q2 (@Real.exp_pos _) q25) q418
                                             (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q419 (@Real.log_exp _) q420
                                             (HeckeWeil.Money.NormLemma.qp_pos 0 9) (HeckeWeil.Money.DB.mulScale 99 0 q5) (HeckeWeil.Money.DB.powLog q4 100) :); have q422 := (HeckeWeil.Money.protectCut _ q56
                                             (HeckeWeil.Money.relax _ _ q421) :); (HeckeWeil.Money.badPair _ _ q50 q422 :)
                                           exact Classical.byContradiction q423), by (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 : ℝ := Nat.cast u.t
                                                                                      let q3 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2
                                                                                      let q4 : ℝ := Nat.cast (Param.r u)
                                                                                      let q5 := Real.log q4
                                                                                      have q6 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                        (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                                      have q16 := fun (q7 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                        (q8 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                        have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :); have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :); have q15 := (fun (q9 : HeckeWeil.Money.scale 4 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q12 q9 :); have q14 := (HeckeWeil.Money.stepTT _ _ _ q10
                                                                                        (HeckeWeil.Money.stepTT _ _ _ q11 q13) :); (HeckeWeil.Money.crash _ q14 :) :); (HeckeWeil.Money.refuteLt _ _ q15 :)
                                                                                      have q17 := HeckeWeil.Money.protectCut _ q16 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                      have q18 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2) HeckeWeil.Money.DB.onePos q17
                                                                                      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                      have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                        (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                      have q21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q20
                                                                                      have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q21 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                                      have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q22
                                                                                      have q24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q2)
                                                                                      have q25 := HeckeWeil.Money.Translate.yes _ _ q24 (Param.t_big u)
                                                                                      have q26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q25
                                                                                      let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q2)
                                                                                      have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q28) _ (HeckeWeil.Money.payLeaf 0 1 q3)
                                                                                      have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q31
                                                                                      have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3) _ (HeckeWeil.Money.payLeaf 1 1 q28)
                                                                                      have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q33
                                                                                      have q39 := fun (q27 : q28 = q3) (q29 : q28 ≤ q5) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q27) :);
                                                                                        have q38 := (fun (q30 : q5 < q3) => have q36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q28 q5 q34
                                                                                        (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q3 (@HeckeWeil.Money.payLeft 1 _ _ _ q5
                                                                                        (@HeckeWeil.Money.payLeaf 1 1 q5)) q32 q30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :);
                                                                                        (HeckeWeil.Money.refuteLt _ _ q38 :)
                                                                                      have q40 := HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                      have q42 := HeckeWeil.Money.DB.rpPos _ q2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                      have q43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q2)
                                                                                      have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q43
                                                                                      have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q44
                                                                                      have q46 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q45
                                                                                      have q47 := HeckeWeil.Money.Translate.yes _ _ q46 (Param.r_eq u)
                                                                                      have q48 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
                                                                                      have q49 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q48
                                                                                      have q50 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q3) _ _ _ (HeckeWeil.Money.Bridge.right q5)
                                                                                        (HeckeWeil.Money.DB.mulPP _ _ q18 q26) q49
                                                                                      let q52 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
                                                                                      have q56 := fun (q51 : q52 ≤ 0) => have q55 := (fun (q53 : 0 < q5) => have q54 := (HeckeWeil.Money.DB.Same.pos
                                                                                        (HeckeWeil.Money.DB.scaleSame 99 0 q5) q53 :); (HeckeWeil.Money.absurdLt _ _ q54 q51 :) :); (HeckeWeil.Money.refuteLt _ _ q55 :)
                                                                                      let q58 := HeckeWeil.Money.scale 1 q52
                                                                                      let q59 := HeckeWeil.Money.scale 100 q5
                                                                                      let q61 := q4 ^ 100
                                                                                      let q62 := Real.log q61
                                                                                      let q63 := q52 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                                                      let q64 := Real.log q63
                                                                                      let q72 := Real.log q2
                                                                                      have q85 := HeckeWeil.Money.payRight _ _ _
                                                                                        (HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1) _
                                                                                        (HeckeWeil.Money.payLeaf 0 7098368000 q5)
                                                                                      have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q85
                                                                                      let q87 := Real.log q5
                                                                                      let q88 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q87
                                                                                      let q89 := Real.log q52
                                                                                      let q90 := HeckeWeil.Money.scale 7098368 q89
                                                                                      let q91 := q88 + q90
                                                                                      let q92 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1) + HeckeWeil.Money.scale 70983680 q62 + q91
                                                                                      let q93 := HeckeWeil.Money.scale 70983680 q64
                                                                                      let q94 := Real.log q3
                                                                                      let q95 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q94
                                                                                      let q96 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q95
                                                                                      let q97 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93 + q96
                                                                                      let q98 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q72
                                                                                      let q99 := q98 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                      let q100 := q97 + (q99 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                      have q101 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q86)
                                                                                      let q102 := HeckeWeil.Money.scale 0 q5
                                                                                      let q103 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q102
                                                                                      let q104 := q103 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      let q105 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + HeckeWeil.Money.scale 7098368000 q5
                                                                                      let q106 := q105 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q92 + q100
                                                                                      have q107 := HeckeWeil.Money.payScale 70983680 100 (q104 + q92 + q100) q106 q5 q101
                                                                                      have q108 := HeckeWeil.Money.payRight _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1)) _ (HeckeWeil.Money.payLeaf 70983680 70983680 q62)
                                                                                      have q109 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q108)
                                                                                      have q111 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                                      have q112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q111)
                                                                                      let q113 := HeckeWeil.Money.scale 141967360 q62
                                                                                      let q114 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log 1) + q113 + q91
                                                                                      have q115 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q112)
                                                                                      let q116 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 1 + q102
                                                                                      let q117 := q116 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      let q118 := q117 + q114
                                                                                      let q119 := q118 + q100
                                                                                      have q120 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q119
                                                                                        (q104 + q114 + q100) 1 q115
                                                                                      have q121 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                      have q122 := HeckeWeil.Money.payLeft _ _ _
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q121
                                                                                      have q123 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q122)
                                                                                      have q124 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616496709632 1 q119
                                                                                        (q116 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q114 + q100)
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q100 _ q123)
                                                                                      have q126 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 (Real.log
                                                                                        (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                      have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ q98 _ q126)
                                                                                      have q128 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q127)
                                                                                      have q130 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 2415449464315848119017587485406225655616489611264
                                                                                        (Real.log 1)
                                                                                      have q131 := HeckeWeil.Money.payLeft _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q130)
                                                                                      let q132 := q98 + HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                      let q133 := q132 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                      have q134 := HeckeWeil.Money.payLeft _ _ _ (q97 + q133) _ (HeckeWeil.Money.payRight _ _ _ q117 _ q131)
                                                                                      have q137 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                      have q138 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q137)
                                                                                      let q139 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402
                                                                                        (Real.log 1) + q113 + q91
                                                                                      let q140 := q117 + q139
                                                                                      have q141 := HeckeWeil.Money.payRight _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q138)
                                                                                      have q142 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                      have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q142
                                                                                      let q144 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93 + q96
                                                                                      have q145 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q143)
                                                                                      let q146 := q132 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                      let q147 := q144 + q146
                                                                                      let q148 := q140 + q147
                                                                                      have q149 := HeckeWeil.Money.payScale 7098368 1 (q140 + (q144 + q133)) q148 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                        (HeckeWeil.Money.payRight _ _ _ q140 _ q145)
                                                                                      have q150 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                      have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q150
                                                                                      have q152 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q151)
                                                                                      have q153 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q149 (HeckeWeil.Money.payRight _ _ _ q140 _ q152)
                                                                                      have q155 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q155
                                                                                      have q157 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q156)
                                                                                      let q158 := q116 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309454196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      have q159 := HeckeWeil.Money.payScale 7098368 2 q148 (q158 + q139 + q147) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q147 _ q157)
                                                                                      have q160 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013395025402 7098368
                                                                                        (Real.log 1)
                                                                                      have q161 := HeckeWeil.Money.payLeft _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q160)
                                                                                      have q162 := HeckeWeil.Money.payLeft _ _ _ q147 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q161)
                                                                                      have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                        (HeckeWeil.Money.payLeaf 0 70983680 q64)
                                                                                      have q165 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q164)
                                                                                      let q166 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770
                                                                                        (Real.log 1) + q113
                                                                                      let q167 := q158 + (q166 + q91)
                                                                                      let q168 := HeckeWeil.Money.scale 0 q64
                                                                                      let q169 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q168 + q96 + q146
                                                                                      let q170 := q167 + q169
                                                                                      have q171 := HeckeWeil.Money.payScale 7098368 10 q170 (q167 + q147) q64 (HeckeWeil.Money.payRight _ _ _ q167 _ q165)
                                                                                      have q172 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 7098368 q91 _ q166 q89 (@HeckeWeil.Money.payRight 7098368 q90 _ q88 q89
                                                                                        (@HeckeWeil.Money.payLeaf 7098368 7098368 q89)))
                                                                                      have q173 := HeckeWeil.Money.payScale 7098368 1 q170 (q158 + (q166 + (q88 + HeckeWeil.Money.scale 14196736 q89)) + q169) q89
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q169 _ q172)
                                                                                      have q175 := HeckeWeil.Money.payRight _ _ _ q167 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q146 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q96 _
                                                                                        (@HeckeWeil.Money.payLeft 7098368 _ _ q168 _ q137)))
                                                                                      have q176 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 7098368 q91 _ q166 q87 (@HeckeWeil.Money.payLeft 7098368 q88 _ q90 q87
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 7098368 q87)))
                                                                                      let q177 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q168
                                                                                      let q178 := q177 + q96
                                                                                      have q179 := HeckeWeil.Money.payLeft _ _ _ (q178 + q146) _ q176
                                                                                      have q186 := fun (q180 : 0 < q63) (q181 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q182 : 0 ≤ q52) => have q185 := (fun (q183 : q52 ≤ 0) =>
                                                                                        HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q181 q182 q183) q180 :); (HeckeWeil.Money.refuteLe _ _ q185 :)
                                                                                      let q190 := HeckeWeil.Money.scale 0 q72 + HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                      have q191 := HeckeWeil.Money.payLeft _ _ _ q190 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q96 q177 _
                                                                                        (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ q95 _
                                                                                        (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 2415449464315848119017587485406225655616496709632 _)))
                                                                                      let q192 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616510906368 q87 + q90
                                                                                      let q193 := q166 + q192
                                                                                      let q194 := q158 + q193
                                                                                      have q195 := HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616496709632 q72
                                                                                      have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q195
                                                                                      have q197 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q196
                                                                                      have q198 := HeckeWeil.Money.payRight _ _ _ q194 _ (HeckeWeil.Money.payRight _ _ _ q178 _ q197)
                                                                                      have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q194 _ q191) q198
                                                                                      have q200 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616496709632 2415449464315848119017587485406225655616496709632 q94
                                                                                      let q201 := HeckeWeil.Money.scale 4830898928631696238035174970812451311232993419264 q94
                                                                                      have q202 := HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q95 q201
                                                                                        (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q94 q200
                                                                                      have q203 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q177 _ q202)
                                                                                      have q207 := HeckeWeil.Money.payLeaf 14196736 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q207
                                                                                      have q209 := HeckeWeil.Money.payLeft _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q208)
                                                                                      let q210 := q177 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q201)
                                                                                      let q211 := q210 + q190
                                                                                      let q212 := q116 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q193 + q211
                                                                                      have q213 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 10000 q212
                                                                                        (q194 + q211) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q211 _ q209)
                                                                                      have q214 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1
                                                                                      have q215 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q214)
                                                                                      have q216 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q193 _ q215)
                                                                                      let q217 := HeckeWeil.Money.scale 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000004830898928631696238035174970812451311233007616000 1 + q102
                                                                                      let q218 := q217 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      let q219 := q218 + q193
                                                                                      have q220 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309429760000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000 6932 q212
                                                                                        (q219 + q211) 1 q216
                                                                                      have q222 := HeckeWeil.Money.payRight _ _ _ q219 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ q190 q210 _
                                                                                        (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ _ _
                                                                                        (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 _ _ _ _ q126)))
                                                                                      have q223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q195
                                                                                      have q224 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q223
                                                                                      have q225 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q224)
                                                                                      have q226 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      have q227 := HeckeWeil.Money.payRight _ _ _ q177 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q226)
                                                                                      let q228 := q99 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                      have q229 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q227)
                                                                                      have q230 := HeckeWeil.Money.payRight _ _ _ q218 _
                                                                                        (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 q166 _ q192 _
                                                                                        (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 _ _ q113 _
                                                                                        (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999696722409469157698750631345333510648222013402123770 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780408704506 _)))
                                                                                      let q231 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q201
                                                                                      have q232 := HeckeWeil.Money.payLeft _ _ _ (q177 + q231 + q228) _ q230
                                                                                      have q238 := fun (q233 : 0 < q3) (q234 : 0 ≤ q2) => have q237 := (fun (q235 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                                        HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q235 q234) q233 :); (HeckeWeil.Money.refuteLe _ _ q237 :)
                                                                                      have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q200
                                                                                      let q242 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q95
                                                                                      have q243 := HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q242 q231 q177 q94 q241
                                                                                      let q244 := HeckeWeil.Money.scale 69689828745408197317299119602026129706188595199999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132793810828276
                                                                                        (Real.log 1) + q113
                                                                                      have q245 := HeckeWeil.Money.payRight _ _ _ (q218 + (q244 + q192)) _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q243)
                                                                                      have q246 := HeckeWeil.Money.payRight _ _ _ q218 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616496709632 q192 _ q244 q87
                                                                                        (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616496709632 _ _ q90 q87
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616510906368 2415449464315848119017587485406225655616496709632 q87)))
                                                                                      let q247 := q177 + q242 + q228
                                                                                      let q249 := q103 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      have q250 := HeckeWeil.Money.payRight _ _ _ q249 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808000 q91 _ q244 q87
                                                                                        (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808000 q88 _ q90 q87
                                                                                        (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 q87)))
                                                                                      have q251 := HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556164967096320000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 2415449464315848119017587485406225655616503808000 1
                                                                                      have q252 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q251)
                                                                                      let q253 := q244 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616000 q87 + q90)
                                                                                      have q254 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q252)
                                                                                      have q255 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q250) q254
                                                                                      have q256 := HeckeWeil.Money.payLeaf 14196736 309177531432428559234251198131996883918912487424000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q256
                                                                                      have q258 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q257)
                                                                                      let q259 := q218 + q253 + q247
                                                                                      have q260 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808000 128 q259
                                                                                        (q217 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q253 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q247 _ q258)
                                                                                      have q261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q255 (HeckeWeil.Money.payNeg _ _ _ _ q260)
                                                                                      let q262 := q244 + q91
                                                                                      have q263 := HeckeWeil.Money.payScale 7098368000 340282366920938463463374607431768211456 (q249 + q262 + q247) q259 (q87 + 1 + -HeckeWeil.Money.scale 128
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q261
                                                                                      have q268 := fun (q264 : 0 < q52) => have q267 := (fun (q265 : q5 ≤ 0) => have q266 := (HeckeWeil.Money.DB.Same.np
                                                                                        (HeckeWeil.Money.DB.scaleSame 99 0 q5) q265 :); (HeckeWeil.Money.absurdLe _ _ q266 q264 :) :); (HeckeWeil.Money.refuteLe _ _ q267 :)
                                                                                      let q272 := q105 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 309177531432428559234251198131996883918912501620736
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      have q273 := HeckeWeil.Money.payRight _ _ _ q272 _
                                                                                        (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ q244 q91 _
                                                                                        (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _ _ q113 _
                                                                                        (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 _)))
                                                                                      have q274 := HeckeWeil.Money.payLeaf 309177531432428559234251198131996883918912501620736 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q274
                                                                                      have q276 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q275)
                                                                                      let q277 := q105 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      let q278 := q277 + q114
                                                                                      have q279 := HeckeWeil.Money.payScale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138 1
                                                                                        (q272 + q114 + q247) (q278 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q247 _ q276)
                                                                                      have q280 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396905414138
                                                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                      have q281 := HeckeWeil.Money.payRight _ _ _ q177 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q280)
                                                                                      have q282 := HeckeWeil.Money.payRight _ _ _ q278 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q281)
                                                                                      have q284 := HeckeWeil.Money.payLeft _ _ _ q228 _ (@HeckeWeil.Money.payLeft 70983680 q177 _ q96 q64 (@HeckeWeil.Money.payRight 70983680 q168 q93 _ q64
                                                                                        (HeckeWeil.Money.payLeaf 0 70983680 q64)))
                                                                                      let q285 := q277 + q92
                                                                                      let q287 := q285 + q100
                                                                                      have q288 := HeckeWeil.Money.payScale 1733 4096 q287 (q285 + (q97 + q228)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                        (@HeckeWeil.Money.payRight 7098368 q100 _ q285 _ (@HeckeWeil.Money.payRight 7098368 _ q228 q97 _ (@HeckeWeil.Money.payRight 7098368 _ _ q99 _ q143)))
                                                                                      have q289 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094297600000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309407034874 32965126
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                      have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q289
                                                                                      have q291 := HeckeWeil.Money.payLeft _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q290)
                                                                                      have q292 := HeckeWeil.Money.payScale 1733 19022 q287 q106 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q100 _ q291)
                                                                                      have q298 := fun (q57 : q58 = q59 → q28 = q3 → 0 < q52 → q5 ≤ q28 → 0 < q3) (q60 : q62 ≤ q64) (q65 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q66 : q3 ≤ q5) (q67 : Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q68 : q5 ≤ q28) (q69 : q28 = q3) (q70 : 0 < q63) (q71 : Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q72)
                                                                                        (q73 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) (q74 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q75 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q76 : HeckeWeil.Money.scale 10000 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q77 : Real.log 1 = 0) (q78 : 0 ≤ q2) (q79 : Real.log (Real.exp
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                        (q80 : HeckeWeil.Money.scale 1
                                                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                                        (q81 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q82 : q58 = q59) (q83 : q62 = q59) => have q110 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q107
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q100 _ q109) (HeckeWeil.Money.flipEq _ _ q83) :); have q125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q120 q124
                                                                                        (@HeckeWeil.Money.flipEq _ _ q80) :); have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q100 _ q123) q128
                                                                                        (@HeckeWeil.Money.flipEq _ _ q79) :); have q135 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                        (@HeckeWeil.Money.payZero 2415449464315848119017587485406225655616489611264 _) q134 (HeckeWeil.Money.flipEq _ _ q77) :);
                                                                                        have q136 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q110 q125) (HeckeWeil.Money.stepLL _ _ _ q129 q135) :);
                                                                                        have q154 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q153 (@HeckeWeil.Money.weakenEq _ _ q75) :); have q163 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                        (HeckeWeil.Money.payRight _ _ _ q140 _ q152) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 q162) (@HeckeWeil.Money.weakenEq _ _ q74) :);
                                                                                        have q283 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q273) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q279 q282) q65 :);
                                                                                        have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 70983680 _ q278 _ q62 (@HeckeWeil.Money.payRight 70983680 q92 q114 q277 q62
                                                                                        (HeckeWeil.Money.payLeft _ _ _ q91 _ q108))) (HeckeWeil.Money.payRight _ _ _ q285 _ q284) q60 :); have q293 := (HeckeWeil.Money.stepLL _ _ _ q286
                                                                                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 q292 q73) :); have q297 := (fun (q84 : 0 ≤ q52) => have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q171 q173
                                                                                        (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q52 0 9 q84)) :); have q187 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                                        (HeckeWeil.Money.protectCut _ q186 q70 q81 q84) :); have q188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q169 _ q172)
                                                                                        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q175 q179) (HeckeWeil.Money.weakenEq _ _ q187) :); have q189 := (HeckeWeil.Money.stepLL _ _ _
                                                                                        (HeckeWeil.Money.stepLL _ _ _ q154 q163) (HeckeWeil.Money.stepLL _ _ _ q174 q188) :); have q204 := (q57 q82 q69
                                                                                        (HeckeWeil.Money.protectCut _ q186 q70 q81 q84) q68 :); have q205 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q204) :);
                                                                                        have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q199 (HeckeWeil.Money.payRight _ _ _ q194 _ q203) q205 :);
                                                                                        have q221 := (HeckeWeil.Money.stepLT _ _ _ q206 (HeckeWeil.Money.payLt _ _ _ _ _ _ q213 q220 q76) :);
                                                                                        have q239 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q6 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q238 q204 q78) q67 :);
                                                                                        have q240 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q222 q225 q71) (HeckeWeil.Money.payLt _ _ _ _ _ _ q229 q232 q239) :);
                                                                                        have q248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q245 (HeckeWeil.Money.payLeft _ _ _ q247 _ q246) (@HeckeWeil.Money.Bridge.cmpLe _ q3 q94
                                                                                        (HeckeWeil.Money.Bridge.right q3) _ q5 q87 (HeckeWeil.Money.Bridge.right q5) q204 q66) :); have q269 := (HeckeWeil.Money.protectCut _ q268
                                                                                        (HeckeWeil.Money.protectCut _ q186 q70 q81 q84) :); have q270 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q5) 128 q269 :);
                                                                                        have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q263 (@HeckeWeil.Money.payLeft 7098368000 _ _ q247 q5
                                                                                        (@HeckeWeil.Money.payLeft 7098368000 q249 _ q262 q5 (@HeckeWeil.Money.payLeft 7098368000 q103 q105 _ q5 q85))) q270 :);
                                                                                        have q294 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q248 q271) (HeckeWeil.Money.stepTL _ _ _ q283 q293) :);
                                                                                        have q295 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q221 q240) q294 :); have q296 := (HeckeWeil.Money.stepLT _ _ _
                                                                                        (HeckeWeil.Money.stepLL _ _ _ q136 q189) q295 :); (HeckeWeil.Money.crash _ q296 :) :); (HeckeWeil.Money.refuteLe _ _ q297 :)
                                                                                      let q304 := HeckeWeil.Money.scale 0 q52
                                                                                      let q305 := HeckeWeil.Money.scale 100 q3
                                                                                      let q306 := q305 + HeckeWeil.Money.scale 100 q28
                                                                                      let q307 := q59 + q304 + q306
                                                                                      have q308 := HeckeWeil.Money.payScale 1 1 q307 (q59 + q58 + q306) q52 (@HeckeWeil.Money.payLeft 1 _ _ _ q52 (@HeckeWeil.Money.payRight 1 _ q58 q59 q52
                                                                                        (@HeckeWeil.Money.payLeaf 0 1 q52)))
                                                                                      let q309 := HeckeWeil.Money.scale 200 q5 + q304
                                                                                      have q310 := HeckeWeil.Money.payScale 1 100 q307 (q309 + q306) q5 (@HeckeWeil.Money.payLeft 100 _ _ q306 q5 (@HeckeWeil.Money.payLeft 100 q59 _ q304 q5
                                                                                        (@HeckeWeil.Money.payLeaf 100 100 q5)))
                                                                                      have q312 := HeckeWeil.Money.payRight _ _ _ q305 _ (HeckeWeil.Money.payLeaf 0 100 q28)
                                                                                      let q313 := HeckeWeil.Money.scale 0 q28
                                                                                      have q314 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payLeaf 100 100 q3)
                                                                                      let q316 := HeckeWeil.Money.scale 200 q3 + q313
                                                                                      have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5) _ (HeckeWeil.Money.payLeaf 0 1 q52)
                                                                                      have q323 := fun (q299 : q58 = q59) (q300 : q28 = q3) (q301 : 0 < q52) (q302 : q5 ≤ q28) => have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q308 q310
                                                                                        (HeckeWeil.Money.weakenEq _ _ q299) :); have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q309 _ q312)
                                                                                        (HeckeWeil.Money.payRight _ _ _ q309 _ q314) (HeckeWeil.Money.weakenEq _ _ q300) :); have q318 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                        (HeckeWeil.Money.payZero 1 (q309 + q316)) (HeckeWeil.Money.payLeft _ _ _ q316 _ q317) q301 :); have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q59 _ q58 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
                                                                                        (@HeckeWeil.Money.payRight 100 _ q306 _ q28 q312) q302 :); have q322 := (fun (q303 : q3 ≤ 0) => have q320 := (HeckeWeil.Money.stepLL _ _ _
                                                                                        (@HeckeWeil.Money.payLe 100 _ _ _ q3 _ (@HeckeWeil.Money.payRight 100 _ q316 _ q3 q314) (@HeckeWeil.Money.payZero 100 _) q303) q319 :);
                                                                                        have q321 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q311 q315) (HeckeWeil.Money.stepTL _ _ _ q318 q320) :);
                                                                                        (HeckeWeil.Money.crash _ q321 :) :); (HeckeWeil.Money.refuteLe _ _ q322 :)
                                                                                      have q324 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
                                                                                      let q328 := HeckeWeil.Money.scale 1 q63
                                                                                      have q329 := HeckeWeil.Money.payLeft _ _ _ q328 _ (HeckeWeil.Money.payLeaf 0 1 q61)
                                                                                      have q330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 t) _ q329
                                                                                      have q331 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q61 + q328) _ (HeckeWeil.Money.payLeaf 1 1 t)
                                                                                      have q336 := fun (q325 : q61 < t) (q326 : t ≤ q63) => have q332 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q331 (@HeckeWeil.Money.payRight 1 _ _ _ q63
                                                                                        (@HeckeWeil.Money.payRight 1 q328 _ _ q63 (@HeckeWeil.Money.payLeaf 1 1 q63))) q326 :); have q335 := (fun (q327 : q63 < q61) =>
                                                                                        have q333 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q63 (@HeckeWeil.Money.payRight 1 q328 _ _ q63
                                                                                        (@HeckeWeil.Money.payLeaf 1 1 q63))) q330 q327 :); have q334 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q330 q331 q325)
                                                                                        (HeckeWeil.Money.stepLT _ _ _ q332 q333) :); (HeckeWeil.Money.crash _ q334 :) :); (HeckeWeil.Money.refuteLt _ _ q335 :)
                                                                                      have q337 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                                      have q338 := HeckeWeil.Money.NormLemma.tr _ _ _ q337 (HeckeWeil.Money.NormLemma.rpnat q4 99)
                                                                                      have q339 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                                        (Param.X u) 100) q338
                                                                                      have q340 := HeckeWeil.Money.Translate.r_le _ (Param.P u) _ _ (HeckeWeil.Money.NormLemma.rr t) q339
                                                                                      have q342 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                                      have q343 := HeckeWeil.Money.NormLemma.ticomm q5 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                                                      have q344 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                                                                      have q345 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                                                      have q346 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                                                      have q347 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                                                      have q348 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q346 q347
                                                                                      have q349 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q345 q348)
                                                                                      have q350 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q349) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                                      have q351 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q350
                                                                                      have q352 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                                      have q353 := HeckeWeil.Money.NormLemma.tr _ _ _ q344 (HeckeWeil.Money.NormLemma.tr _ _ _ q351 q352)
                                                                                      have q354 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q353
                                                                                      have q355 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q342 q343) q354
                                                                                      have q356 := HeckeWeil.Money.Translate.r_le _ (scope u) _ _ (HeckeWeil.Money.NormLemma.rr t) q355
                                                                                      have q357 := HeckeWeil.Money.Translate.yes _ _ q356 (And.right ht)
                                                                                      have q364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                        (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                                                      have q368 := fun (q359 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                        (q360 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                        have q362 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q359 :); have q363 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q360 :); have q367 := (fun (q361 : HeckeWeil.Money.scale 2
                                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q364 q361 :); have q366 := (HeckeWeil.Money.stepTT _ _ _ q362
                                                                                        (HeckeWeil.Money.stepTL _ _ _ q363 q365) :); (HeckeWeil.Money.crash _ q366 :) :); (HeckeWeil.Money.refuteLe _ _ q367 :)
                                                                                      have q369 := HeckeWeil.Money.protectCut _ q368 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                      have q370 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 1) HeckeWeil.Money.DB.onePos q369
                                                                                      have q379 := fun (q371 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                        (q372 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                        have q374 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q371 :); have q375 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
                                                                                        (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q372 :); have q378 := (fun (q373 : 1 ≤ Real.log
                                                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) => have q376 := (HeckeWeil.Money.stepTL _ _ _ q375 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                        (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q373) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q374 q376) :) :);
                                                                                        (HeckeWeil.Money.refuteLe _ _ q378 :)
                                                                                      have q380 := HeckeWeil.Money.protectCut _ q379 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                      have q381 := HeckeWeil.Money.DB.logPosLe _ _ q324 (HeckeWeil.Money.weakenEq _ _ q47)
                                                                                      have q383 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                                                      have q384 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                                                      have q385 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                                      have q388 := fun (q1 : ¬t ≤ Param.P u) => have q341 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q340 q1) :);
                                                                                        have q358 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q61) _ _ _ (HeckeWeil.Money.Bridge.right q63)
                                                                                        (HeckeWeil.Money.DB.evenPos _ 100 q324) (HeckeWeil.Money.protectCut _ q336 q341 q357) :); have q382 := (HeckeWeil.Money.stepLT _ _ _
                                                                                        (HeckeWeil.Money.DB.evenNN q4 50) q341 :); have q386 := (HeckeWeil.Money.protectCut _ q298 (HeckeWeil.Money.protectCut _ q323) q358 q370 q49 q380 q381
                                                                                        (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) (HeckeWeil.Money.stepTL _ _ _ q382 q357) (@HeckeWeil.Money.DB.logPosLe _ q2 (@Real.exp_pos _) q25) q383
                                                                                        (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q384
                                                                                        (@Real.log_exp _) q385 (HeckeWeil.Money.NormLemma.qp_pos 0 9) (HeckeWeil.Money.DB.mulScale 99 0 q5) (HeckeWeil.Money.DB.powLog q4 100) :);
                                                                                        have q387 := (HeckeWeil.Money.protectCut _ q56 (HeckeWeil.Money.relax _ _ q386) :); (HeckeWeil.Money.badPair _ _ q50 q387 :)
                                                                                      exact Classical.byContradiction q388)⟩
  obtain ⟨y,k⟩ := m.sample w (t := t + 10/u.L) ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                    let q3 : ℝ := Nat.cast (Param.r u)
                                                    let q4 := Real.log q3
                                                    have q5 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1) _
                                                      (HeckeWeil.Money.payLeaf 0 3549184000 q4)
                                                    have q6 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q5
                                                    let q7 := Real.log q4
                                                    let q8 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 q7
                                                    let q9 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                                    let q10 := Real.log q9
                                                    let q11 := HeckeWeil.Money.scale 3549184 q10
                                                    let q12 := q11 + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                    let q13 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1) + q8 + q12
                                                    let q14 := q3 ^ 100
                                                    let q15 := Real.log q14
                                                    let q16 := q9 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                    let q17 := Real.log q16
                                                    let q18 := HeckeWeil.Money.scale 35491840 q17
                                                    let q19 : ℝ := Nat.cast u.t
                                                    let q20 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q19
                                                    let q21 := Real.log q20
                                                    let q22 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 q21
                                                    let q23 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q22
                                                    let q24 := HeckeWeil.Money.scale 35491840 q15 + q18 + q23
                                                    let q25 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log q19)
                                                    let q26 := q25 + HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                    let q27 := q26 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                    let q28 := q24 + q27
                                                    have q29 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q6)
                                                    let q30 := HeckeWeil.Money.scale 0 q4
                                                    let q31 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + q30
                                                    let q32 := q31 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q13
                                                    let q33 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + HeckeWeil.Money.scale 3549184000 q4
                                                    let q34 := q33 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q13 + q28
                                                    have q35 := HeckeWeil.Money.payScale 35491840 100 (q32 + q28) q34 q4 q29
                                                    have q36 := HeckeWeil.Money.payLeft _ _ _ q27 _ (@HeckeWeil.Money.payLeft 35491840 _ _ q23 q15 (@HeckeWeil.Money.payLeft 35491840 _ _ q18 q15
                                                      (@HeckeWeil.Money.payLeaf 35491840 35491840 q15)))
                                                    have q37 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q3 100)
                                                    have q38 := HeckeWeil.Money.payLe _ _ _ _ _ _ q35 (HeckeWeil.Money.payRight _ _ _ q32 _ q36) q37
                                                    have q39 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                    have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q39)
                                                    let q41 := HeckeWeil.Money.scale 70983680 q15
                                                    let q42 := q41 + q18
                                                    let q43 := q42 + q23
                                                    let q44 := q43 + q27
                                                    have q45 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q40)
                                                    let q46 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 1 + q30
                                                    let q47 := q46 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    let q48 := q47 + q13
                                                    let q49 := q48 + q44
                                                    have q50 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q49
                                                      (q32 + q44) 1 q45
                                                    have q51 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                    have q52 := HeckeWeil.Money.payLeft _ _ _
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) _ q51
                                                    have q53 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q52)
                                                    have q54 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 1 q49 (q46 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q13 + q44)
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q44 _ q53)
                                                    have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ q50 q54 (@HeckeWeil.Money.flipEq _ _
                                                      (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                    have q56 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                    have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ q25 _ q56)
                                                    have q58 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q57)
                                                    have q59 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q53) q58 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                    have q60 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1207724732157924059508793742703112827808244805632
                                                      (Real.log 1)
                                                    have q61 := HeckeWeil.Money.payLeft _ _ _ q12 _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q60)
                                                    let q62 := q25 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                    let q63 := q43 + (q62 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                    have q64 := HeckeWeil.Money.payLeft _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q61)
                                                    have q65 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1207724732157924059508793742703112827808244805632 _) q64 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                    have q66 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q38 q55) (HeckeWeil.Money.stepLL _ _ _ q59 q65)
                                                    have q67 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                    let q68 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                      (Real.log 1) + q8
                                                    have q69 := HeckeWeil.Money.payRight _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q67)
                                                    have q70 := HeckeWeil.Money.payLeft _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q69)
                                                    have q71 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                    have q72 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q71
                                                    have q73 := HeckeWeil.Money.payRight _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q72)
                                                    let q74 := q11 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                    let q75 := q68 + q74
                                                    let q76 := q47 + q75
                                                    let q77 := q43 + (q62 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                    let q78 := q76 + q77
                                                    have q79 := HeckeWeil.Money.payScale 3549184 2 (q76 + q63) q78 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q76 _ q73)
                                                    have q80 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                    have q81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q80
                                                    have q82 := HeckeWeil.Money.payRight _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q81)
                                                    have q83 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q79 (HeckeWeil.Money.payRight _ _ _ q76 _ q82)
                                                    have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ q70 q83 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl))
                                                    have q85 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000 7098368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q85
                                                    have q87 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q86)
                                                    let q88 := q46 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    have q89 := HeckeWeil.Money.payScale 3549184 2 q78 (q88 + q75 + q77) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q77 _ q87)
                                                    have q90 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861 3549184
                                                      (Real.log 1)
                                                    have q91 := HeckeWeil.Money.payLeft _ _ _ q74 _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q90)
                                                    have q92 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q88 _ q91)
                                                    have q93 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q76 _ q82) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q89 q92) (@HeckeWeil.Money.weakenEq _ _
                                                      (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                    let q94 := HeckeWeil.Money.scale 0 (Real.log q19) + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                    have q95 := HeckeWeil.Money.payLeft _ _ _ q94 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q23 q42 _
                                                      (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ q22 _
                                                      (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 1207724732157924059508793742703112827808248354816 _)))
                                                    let q96 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1) + q8
                                                    let q97 := q88 + (q96 + q74)
                                                    have q98 := HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827808248354816 (Real.log q19)
                                                    have q99 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q98
                                                    have q100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 3 0))) _ q99
                                                    have q101 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q100)
                                                    have q102 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q97 _ q95) q101
                                                    have q103 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 q21
                                                    let q104 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q21
                                                    have q105 := HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 q22 q104
                                                      (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 (Real.log
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q21 q103
                                                    have q106 := HeckeWeil.Money.payLeft _ _ _ q94 _ (HeckeWeil.Money.payRight _ _ _ q42 _ q105)
                                                    have q115 := fun (q107 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q108 : HeckeWeil.Money.scale 10000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q110 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                      (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q107 :); have q111 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                      (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 0 48045692 _))) q108 :); have q114 := (fun (q109 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q112 := (HeckeWeil.Money.stepTL _ _ _ q111
                                                      (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q109) :);
                                                      (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q110 q112) :) :); (HeckeWeil.Money.refuteLe _ _ q114 :)
                                                    have q116 := HeckeWeil.Money.protectCut _ q115 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                    have q117 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                      (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                      (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                    have q118 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q117
                                                    have q119 := HeckeWeil.Money.NormLemma.tr _ _ _ q118 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                    have q120 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q119
                                                    have q121 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q120) (HeckeWeil.Money.NormLemma.rr q19)
                                                    have q122 := HeckeWeil.Money.Translate.yes _ _ q121 (Param.t_big u)
                                                    have q123 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q122
                                                    have q124 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q116 q123)
                                                    have q125 := HeckeWeil.Money.payLe _ _ _ _ _ _ q102 (HeckeWeil.Money.payRight _ _ _ q97 _ q106) (HeckeWeil.Money.flipEq _ _ q124)
                                                    have q126 := HeckeWeil.Money.payRight _ _ _ q41 _ (HeckeWeil.Money.payLeaf 0 35491840 q17)
                                                    let q127 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q104
                                                    have q128 := HeckeWeil.Money.payLeft _ _ _ q94 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q126)
                                                    let q129 := HeckeWeil.Money.scale 0 q17
                                                    let q130 := q41 + q129
                                                    let q131 := q130 + q127
                                                    let q132 := q131 + q94
                                                    let q133 := q97 + q132
                                                    have q134 := HeckeWeil.Money.payScale 3549184 10 q133 (q97 + (q42 + q127 + q94)) q17 (HeckeWeil.Money.payRight _ _ _ q97 _ q128)
                                                    have q135 := HeckeWeil.Money.payRight _ _ _ q88 _ (@HeckeWeil.Money.payRight 3549184 q74 _ q96 q10 (@HeckeWeil.Money.payLeft 3549184 q11 _ _ q10
                                                      (@HeckeWeil.Money.payLeaf 3549184 3549184 q10)))
                                                    have q136 := HeckeWeil.Money.payScale 3549184 1 q133 (q88 + (q96 + (HeckeWeil.Money.scale 7098368 q10 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + q132) q10
                                                      (HeckeWeil.Money.payLeft _ _ _ q132 _ q135)
                                                    let q139 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q19)
                                                    let q142 := HeckeWeil.Money.scale 1 q9
                                                    let q143 := HeckeWeil.Money.scale 100 q4
                                                    let q145 := HeckeWeil.Money.scale 100 q139
                                                    let q146 := HeckeWeil.Money.scale 100 q20 + q145
                                                    let q147 := q30 + q142 + q146
                                                    let q148 := q143 + q142
                                                    have q149 := HeckeWeil.Money.payScale 1 100 q147 (q148 + q146) q4 (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 q30 q143 q142 q4
                                                      (@HeckeWeil.Money.payLeaf 0 100 q4)))
                                                    let q150 := q30 + HeckeWeil.Money.scale 2 q9
                                                    have q151 := HeckeWeil.Money.payScale 1 1 q147 (q150 + q146) q9 (@HeckeWeil.Money.payLeft 1 _ _ q146 q9 (@HeckeWeil.Money.payRight 1 q142 _ q30 q9 (@HeckeWeil.Money.payLeaf 1 1 q9)))
                                                    have q153 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payLeaf 0 100 q20)
                                                    let q154 := HeckeWeil.Money.scale 0 q20
                                                    have q155 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payLeaf 100 100 q139)
                                                    let q158 := q154 + q145
                                                    have q159 := HeckeWeil.Money.payLeft _ _ _ q158 _ (@HeckeWeil.Money.payRight 1 q142 _ q143 q9 (@HeckeWeil.Money.payLeaf 1 1 q9))
                                                    have q164 := fun (q137 : 0 < q20) (q138 : q139 ≤ q4) (q140 : q139 = q20) (q141 : q142 = q143) => have q152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q149 q151
                                                      (HeckeWeil.Money.flipEq _ _ q141) :); have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q150 _ q153) (HeckeWeil.Money.payRight _ _ _ q150 _ q155)
                                                      (HeckeWeil.Money.flipEq _ _ q140) :); have q157 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q150 _ q155) (@HeckeWeil.Money.payLeft 100 q150 _ _ q4
                                                      (@HeckeWeil.Money.payLeft 100 q30 q143 _ q4 (@HeckeWeil.Money.payLeaf 0 100 q4))) q138 :); have q163 := (fun (q144 : q9 < 0) => have q160 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q159
                                                      (HeckeWeil.Money.payZero 1 (q148 + q158)) q144 :); have q161 := (HeckeWeil.Money.stepTT _ _ _ q160 (@HeckeWeil.Money.payLt 99 _ _ _ _ q20 (@HeckeWeil.Money.payZero 100 _)
                                                      (@HeckeWeil.Money.payRight 100 q158 q146 q148 q20 q153) q137) :); have q162 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q152 q156)
                                                      (HeckeWeil.Money.stepLT _ _ _ q157 q161) :); (HeckeWeil.Money.crash _ q162 :) :); (HeckeWeil.Money.refuteLt _ _ q163 :)
                                                    have q165 := HeckeWeil.Money.DB.rpPos _ q19 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                    have q166 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q19)
                                                    have q167 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q166
                                                    have q168 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q167
                                                    have q169 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q168
                                                    have q170 := HeckeWeil.Money.Translate.yes _ _ q169 (Param.r_eq u)
                                                    have q171 := HeckeWeil.Money.DB.logPosLe _ _ q165 (HeckeWeil.Money.flipEq _ _ q170)
                                                    have q172 := HeckeWeil.Money.NormLemma.ticomm q19 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q173 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                    have q174 := HeckeWeil.Money.protectCut _ q164 (HeckeWeil.Money.DB.mulPP _ _ q116 q123) q171 (HeckeWeil.Money.DB.rpLog _ _ _ q172 q173) (HeckeWeil.Money.DB.mulScale 99 0 q4)
                                                    have q175 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 9 q174)
                                                    have q176 := HeckeWeil.Money.stepLL _ _ _ q125 (HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q136 q175)
                                                    have q177 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q84 q93) q176
                                                    have q178 := HeckeWeil.Money.payRight _ _ _ q88 _ (@HeckeWeil.Money.payLeft 3549184 q96 _ q12 q7 (@HeckeWeil.Money.payRight 3549184 q8 _ _ q7
                                                      (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 3549184 q7)))
                                                    have q179 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 3549184 q97 _ q132 _ (@HeckeWeil.Money.payRight 3549184 _ _ q88 _
                                                      (@HeckeWeil.Money.payRight 3549184 q74 q12 q96 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q67)))) (HeckeWeil.Money.payLeft _ _ _ q132 _ q178)
                                                    have q190 := fun (q180 : q142 = q143) (q181 : q139 = q20) (q182 : q139 ≤ q4) (q183 : 0 < q20) => have q185 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                      (HeckeWeil.Money.payRight _ _ _ q150 _ q155) (@HeckeWeil.Money.payLeft 100 q150 _ q158 q4 (@HeckeWeil.Money.payLeft 100 q30 q143 _ q4 (@HeckeWeil.Money.payLeaf 0 100 q4))) q182 :);
                                                      have q189 := (fun (q184 : q9 ≤ 0) => have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q148 _ q146 q9 (@HeckeWeil.Money.payRight 1 q142 _ q143 q9
                                                      (@HeckeWeil.Money.payLeaf 1 1 q9))) (@HeckeWeil.Money.payZero 1 _) q184 :); have q187 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q20
                                                      (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 q158 q146 _ q20 q153) q183) q186 :); have q188 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                                                      (@HeckeWeil.Money.payLe 1 _ q147 _ q143 q142 q149 q151 (@HeckeWeil.Money.flipEq q142 q143 q180)) (@HeckeWeil.Money.payLe 100 _ _ _ q20 q139 (HeckeWeil.Money.payRight _ _ _ q150 _ q153)
                                                      (HeckeWeil.Money.payRight _ _ _ q150 _ q155) (@HeckeWeil.Money.flipEq q139 q20 q181))) (HeckeWeil.Money.stepLT _ _ _ q185 q187) :); (HeckeWeil.Money.crash _ q188 :) :);
                                                      (HeckeWeil.Money.refuteLe _ _ q189 :)
                                                    have q191 := HeckeWeil.Money.protectCut _ q190 (HeckeWeil.Money.DB.mulScale 99 0 q4) (HeckeWeil.Money.DB.rpLog _ _ _ q172 q173) q171 (HeckeWeil.Money.DB.mulPP _ _ q116 q123)
                                                    have q192 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q191)
                                                    have q193 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q135) q179 q192
                                                    have q194 := HeckeWeil.Money.payLeaf 7098368 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q194
                                                    let q196 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808255453184 q7
                                                    let q197 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                      (Real.log 1) + q196 + q12
                                                    have q198 := HeckeWeil.Money.payLeft _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q195)
                                                    let q199 := q46 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) + q197 + q132
                                                    have q200 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 10000 q199
                                                      (q88 + q197 + q132) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q132 _ q198)
                                                    have q201 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1
                                                    have q202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q201)
                                                    have q203 := HeckeWeil.Money.payLeft _ _ _ q132 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q202)
                                                    let q204 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q30
                                                    let q205 := q204 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    let q206 := q205 + q197
                                                    have q207 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 6932 q199
                                                      (q206 + q132) 1 q203
                                                    have q208 := HeckeWeil.Money.payLt _ _ _ _ _ _ q200 q207 HeckeWeil.Money.LogConst.upper
                                                    have q209 := HeckeWeil.Money.payRight _ _ _ q206 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q94 q131 _
                                                      (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ _ _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ _ _ q56)))
                                                    have q210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q98
                                                    have q211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 3 0))) _ q210
                                                    have q212 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q131 _ q211)
                                                    have q213 := HeckeWeil.Money.payLe _ _ _ _ _ _ q209 q212 (@HeckeWeil.Money.DB.logPosLe _ q19 (@Real.exp_pos _) q122)
                                                    let q214 := q26 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                    have q215 := HeckeWeil.Money.payLeft _ _ _ q214 _
                                                      (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 _ q127 q130 _
                                                      (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 _ _ q104 _
                                                      (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 _)))
                                                    have q216 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                      (Real.log 1)
                                                    have q217 := HeckeWeil.Money.payLeft _ _ _ q12 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q216)
                                                    let q218 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q104
                                                    have q219 := HeckeWeil.Money.payLeft _ _ _ (q130 + q218 + q214) _ (HeckeWeil.Money.payRight _ _ _ q205 _ q217)
                                                    have q220 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q229 := fun (q221 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q222 : HeckeWeil.Money.scale 10000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q224 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                                      (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q221 :); have q225 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
                                                      (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q222 :); have q228 := (fun (q223 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q226 := (HeckeWeil.Money.stepTL _ _ _ q225
                                                      (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q223) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q224 q226) :) :); (HeckeWeil.Money.refuteLe _ _ q228 :)
                                                    have q230 := HeckeWeil.Money.protectCut _ q229 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                    have q231 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q220 _ _ _ (HeckeWeil.Money.Bridge.right 1) q116 q230
                                                    have q232 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q206 _ q215) q219 q231
                                                    have q233 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q193 q208) (HeckeWeil.Money.stepLT _ _ _ q213 q232)
                                                    have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q103
                                                    let q235 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q22
                                                    have q236 := HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 q235 q218 q130 q21 q234
                                                    have q237 := HeckeWeil.Money.payRight _ _ _
                                                      (q205 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1) + q196 + q12)) _ (HeckeWeil.Money.payLeft _ _ _ q214 _ q236)
                                                    have q238 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808255453184 1207724732157924059508793742703112827808248354816 q7
                                                    have q239 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1)) _ q238
                                                    have q240 := HeckeWeil.Money.payRight _ _ _ q205 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q239)
                                                    let q241 := q130 + q235 + q214
                                                    have q245 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q139) _ (HeckeWeil.Money.payLeaf 0 1 q20)
                                                    have q246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q245
                                                    have q247 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payLeaf 1 1 q139)
                                                    have q248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q247
                                                    have q253 := fun (q242 : q139 = q20) (q243 : q139 ≤ q4) => have q249 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q246 q248 (HeckeWeil.Money.flipEq _ _ q242) :); have q252 := (fun
                                                      (q244 : q4 < q20) => have q250 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q139 q4 q248 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q243)
                                                      (@HeckeWeil.Money.payLt 0 _ _ _ q4 q20 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q246 q244) :); (HeckeWeil.Money.crash _
                                                      (HeckeWeil.Money.stepLT _ _ _ q249 q250) :) :); (HeckeWeil.Money.refuteLt _ _ q252 :)
                                                    have q254 := HeckeWeil.Money.protectCut _ q253 (HeckeWeil.Money.DB.rpLog _ _ _ q172 q173) q171
                                                    have q255 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q20) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q116 q123) q254
                                                    have q256 := HeckeWeil.Money.payLe _ _ _ _ _ _ q237 (HeckeWeil.Money.payLeft _ _ _ q241 _ q240) q255
                                                    have q257 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 q7
                                                    have q258 := HeckeWeil.Money.payRight _ _ _
                                                      (HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1)) _ q257
                                                    let q259 := q31 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    have q260 := HeckeWeil.Money.payRight _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q258)
                                                    have q261 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 1
                                                    have q262 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q261)
                                                    let q263 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1) + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q7 + q12
                                                    have q264 := HeckeWeil.Money.payLeft _ _ _ q241 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q262)
                                                    have q265 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q260) q264
                                                    have q266 := HeckeWeil.Money.payLeaf 7098368 154588765716214279617125599065998441959456243712000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q266
                                                    have q268 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q204 _ q267)
                                                    let q269 := q205 + q263 + q241
                                                    have q270 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808251904000 128 q269 (q204 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q263 + q241) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q241 _ q268)
                                                    have q271 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q265 (HeckeWeil.Money.payNeg _ _ _ _ q270)
                                                    let q272 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                      (Real.log 1) + q8 + q12
                                                    have q273 := HeckeWeil.Money.payScale 3549184000 340282366920938463463374607431768211456 (q259 + q272 + q241) q269 (q7 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0))) q271
                                                    have q278 := fun (q274 : 0 < q9) => have q277 := (fun (q275 : q4 ≤ 0) => have q276 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q4) q275 :);
                                                      (HeckeWeil.Money.absurdLe _ _ q276 q274 :) :); (HeckeWeil.Money.refuteLe _ _ q277 :)
                                                    have q279 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q4) 128 (HeckeWeil.Money.protectCut _ q278 q191)
                                                    have q280 := HeckeWeil.Money.payLe _ _ _ _ _ _ q273 (@HeckeWeil.Money.payLeft 3549184000 _ _ q241 q4 (@HeckeWeil.Money.payLeft 3549184000 q259 _ q272 q4
                                                      (@HeckeWeil.Money.payLeft 3549184000 q31 q33 _ q4 q5))) q279
                                                    have q281 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log 1)
                                                    have q282 := HeckeWeil.Money.payLeft _ _ _ q12 _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q281)
                                                    let q283 := q33 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    have q284 := HeckeWeil.Money.payLeft _ _ _ q241 _ (HeckeWeil.Money.payRight _ _ _ q283 _ q282)
                                                    have q285 := HeckeWeil.Money.payLeaf 154588765716214279617125599065998441959456250810368 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q285
                                                    have q287 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q286)
                                                    let q288 := q33 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q13
                                                    have q289 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1
                                                      (q283 + q13 + q241) (q288 + q241) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q241 _ q287)
                                                    have q290 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                      (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    have q291 := HeckeWeil.Money.payRight _ _ _ q130 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q290)
                                                    have q292 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payLeft _ _ _ q214 _ q291)
                                                    have q298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                    have q302 := fun (q293 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q294 : HeckeWeil.Money.scale 10000 (Real.log
                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q296 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                                      (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q293 :); have q297 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                      (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 0 13385692 _))) q294 :); have q301 := (fun (q295 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                      have q299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                      (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q298 q295 :); have q300 := (HeckeWeil.Money.stepTT _ _ _ q296 (HeckeWeil.Money.stepTL _ _ _ q297 q299) :);
                                                      (HeckeWeil.Money.crash _ q300 :) :); (HeckeWeil.Money.refuteLe _ _ q301 :)
                                                    have q303 := HeckeWeil.Money.protectCut _ q302 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                    have q304 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                      (HeckeWeil.Money.Bridge.dyadic _ _ _ q220 1) HeckeWeil.Money.DB.onePos q303
                                                    have q305 := HeckeWeil.Money.payLt _ _ _ _ _ _ q284 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q289 q292) q304
                                                    have q306 := HeckeWeil.Money.payLeft _ _ _ q214 _ (@HeckeWeil.Money.payLeft 35491840 _ q130 q23 q15 (@HeckeWeil.Money.payLeft 35491840 _ q41 q129 q15
                                                      (@HeckeWeil.Money.payLeaf 35491840 35491840 q15)))
                                                    have q307 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597 35491840
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q307
                                                    have q309 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q308)
                                                    let q310 := HeckeWeil.Money.scale 35491840 q15 + q129 + q23 + q214
                                                    let q311 := q33 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q13
                                                    have q312 := HeckeWeil.Money.payScale 35491840 1 (q288 + q310) (q311 + q310) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q310 _ q309)
                                                    have q313 := HeckeWeil.Money.payRight _ _ _ q311 _ (@HeckeWeil.Money.payLeft 35491840 _ q24 q214 q17 (@HeckeWeil.Money.payLeft 35491840 _ _ q23 q17
                                                      (@HeckeWeil.Money.payRight 35491840 q129 q18 _ q17 (HeckeWeil.Money.payLeaf 0 35491840 q17))))
                                                    have q314 := HeckeWeil.Money.stepTL _ _ _ q165 (HeckeWeil.Money.flipEq _ _ q170)
                                                    let q316 := q9⁻¹
                                                    let q317 := HeckeWeil.Money.NormLemma.qp 9 0 * q316
                                                    let q319 := t + q317
                                                    let q321 := -q14
                                                    let q323 := -q16
                                                    let q329 := HeckeWeil.Money.scale 2 q16
                                                    have q330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 t) _ (HeckeWeil.Money.payLeaf 0 20 q316)
                                                    let q331 := HeckeWeil.Money.scale 2 q321
                                                    let q332 := HeckeWeil.Money.scale 2 q14 + q331
                                                    let q333 := HeckeWeil.Money.scale 2 q317
                                                    let q334 := HeckeWeil.Money.scale 2 q319
                                                    let q335 := q333 + q334
                                                    let q336 := HeckeWeil.Money.scale 2 q323
                                                    let q337 := q329 + q336
                                                    let q338 := q335 + q337
                                                    have q339 := HeckeWeil.Money.payLeft _ _ _ q338 _ (HeckeWeil.Money.payRight _ _ _ q332 _ q330)
                                                    let q340 := HeckeWeil.Money.scale 0 q316
                                                    let q341 := HeckeWeil.Money.scale 2 t + q340
                                                    let q342 := q332 + q341
                                                    let q343 := q342 + q338
                                                    let q344 := HeckeWeil.Money.scale 2 t + HeckeWeil.Money.scale 20 q316
                                                    have q345 := HeckeWeil.Money.payScale 2 10 q343 (q332 + q344 + q338) q316 q339
                                                    have q346 := HeckeWeil.Money.payRight _ _ _ q342 _ (@HeckeWeil.Money.payLeft 2 q335 _ q337 q317 (@HeckeWeil.Money.payLeft 2 q333 _ q334 q317 (@HeckeWeil.Money.payLeaf 2 2 q317)))
                                                    have q347 := HeckeWeil.Money.payScale 2 1 q343 (q342 + (HeckeWeil.Money.scale 4 q317 + q334 + q337)) q317 q346
                                                    have q349 := HeckeWeil.Money.payLeft _ _ _ q338 _ (@HeckeWeil.Money.payRight 2 _ q341 q332 t (@HeckeWeil.Money.payLeft 2 _ _ q340 t (@HeckeWeil.Money.payLeaf 0 2 t)))
                                                    let q350 := HeckeWeil.Money.scale 0 t + q340
                                                    have q351 := HeckeWeil.Money.payRight _ _ _ (q332 + q350) _ (@HeckeWeil.Money.payLeft 2 q335 _ q337 q319 (@HeckeWeil.Money.payRight 2 q334 _ q333 q319 (@HeckeWeil.Money.payLeaf 2 2 q319)))
                                                    let q353 := q333 + HeckeWeil.Money.scale 4 q319
                                                    let q354 := q353 + q337
                                                    have q355 := HeckeWeil.Money.payLeft _ _ _ q354 _ (@HeckeWeil.Money.payLeft 2 _ q332 q350 q321 (@HeckeWeil.Money.payRight 2 _ q331 _ q321 (@HeckeWeil.Money.payLeaf 0 2 q321)))
                                                    have q356 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q321) _ (HeckeWeil.Money.payLeaf 0 2 q14)
                                                    have q357 := HeckeWeil.Money.payLeft _ _ _ q354 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q356)
                                                    have q359 := HeckeWeil.Money.payRight _ _ _ q353 _ (@HeckeWeil.Money.payLeft 2 q329 _ q336 q16 (@HeckeWeil.Money.payLeaf 2 2 q16))
                                                    let q360 := HeckeWeil.Money.scale 0 q14
                                                    let q361 := q360 + HeckeWeil.Money.scale 0 q321 + q350
                                                    have q362 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q361 _ q359)
                                                    let q363 := HeckeWeil.Money.scale 4 q16
                                                    have q364 := HeckeWeil.Money.payRight _ _ _ q363 _ (HeckeWeil.Money.payLeaf 2 2 q323)
                                                    have q365 := HeckeWeil.Money.payRight _ _ _ q361 _ (HeckeWeil.Money.payRight _ _ _ q353 _ q364)
                                                    let q368 := q363 + HeckeWeil.Money.scale 4 q323
                                                    have q369 := HeckeWeil.Money.payLeft _ _ _ q368 _ (@HeckeWeil.Money.payRight 2 q334 _ q333 q319 (@HeckeWeil.Money.payLeaf 2 2 q319))
                                                    have q370 := HeckeWeil.Money.payRight _ _ _ q360 _ (HeckeWeil.Money.payLeaf 0 2 q321)
                                                    have q371 := HeckeWeil.Money.payLeft _ _ _ (q335 + q368) _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q370)
                                                    have q373 := HeckeWeil.Money.payLeft _ _ _ q340 _ (HeckeWeil.Money.payLeaf 0 2 t)
                                                    have q374 := HeckeWeil.Money.payRight _ _ _ (q360 + q331) _ q373
                                                    let q375 := q335 + (q363 + q336)
                                                    have q377 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeaf 0 1 q14)
                                                    have q378 := HeckeWeil.Money.payLeft _ _ _ q375 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q377)
                                                    let q380 := HeckeWeil.Money.scale 1 q14 + q331 + q344
                                                    have q381 := HeckeWeil.Money.payRight _ _ _ q380 _ (@HeckeWeil.Money.payRight 2 q337 _ q335 q16 (@HeckeWeil.Money.payLeft 2 q329 q363 q336 q16 (@HeckeWeil.Money.payLeaf 2 2 q16)))
                                                    have q382 := HeckeWeil.Money.payScale 1 2 (q380 + q338) (q380 + q375) q16 q381
                                                    have q383 := HeckeWeil.Money.payLeft _ _ _ q338 _ (@HeckeWeil.Money.payLeft 1 _ q332 q344 q14 (@HeckeWeil.Money.payLeft 1 _ _ q331 q14 (@HeckeWeil.Money.payLeaf 1 1 q14)))
                                                    have q388 := fun (q315 : HeckeWeil.Money.scale 1 q317 = HeckeWeil.Money.scale 10 q316) (q318 : q319 = q319) (q320 : q321 = q321) (q322 : q323 = q323) (q324 : q319 < q321) (q325 : q323 ≤ t)
                                                      (q326 : 0 < q14) (q327 : 0 < q316) => have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q347 (@HeckeWeil.Money.flipEq _ _ q315) :); have q352 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                      (HeckeWeil.Money.payPlus _ _ _ _ _ _ q349 q346) q351 (HeckeWeil.Money.flipEq _ _ q318) :); have q358 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q355 (HeckeWeil.Money.payNeg _ _ _ _ q357)
                                                      (HeckeWeil.Money.weakenEq _ _ q320) :); have q366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q362 q365 (HeckeWeil.Money.flipEq _ _ q322) :); have q367 := (HeckeWeil.Money.stepLL _ _ _
                                                      (HeckeWeil.Money.stepLL _ _ _ q348 q352) (HeckeWeil.Money.stepLL _ _ _ q358 q366) :); have q372 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                      (HeckeWeil.Money.payRight _ _ _ q361 _ q369) q371 q324 :); have q376 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q323
                                                      (@HeckeWeil.Money.payRight 2 _ q368 q335 q323 q364)) (HeckeWeil.Money.payLeft _ _ _ q375 _ q374) q325 :); have q379 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                      (@HeckeWeil.Money.payZero 1 _) q378 q326 :); have q387 := (fun (q328 : q329 < q14) => have q384 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 19 _ _ _ _ q316
                                                      (@HeckeWeil.Money.payZero 20 _) (@HeckeWeil.Money.payLeft 20 _ _ q375 q316 (@HeckeWeil.Money.payRight 20 q341 q344 _ q316 q330)) q327)
                                                      (HeckeWeil.Money.payLt _ _ _ _ _ _ q382 q383 q328) :); have q385 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q372 q376) (HeckeWeil.Money.stepTT _ _ _ q379 q384) :);
                                                      (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q367 q385) :) :); (HeckeWeil.Money.refuteLt _ _ q387 :)
                                                    have q389 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                    have q390 := HeckeWeil.Money.NormLemma.tr _ _ _ q389 (HeckeWeil.Money.NormLemma.rpnat q3 99)
                                                    have q391 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q390
                                                    have q392 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                    have q393 := HeckeWeil.Money.NormLemma.ticomm q4 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                    have q394 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q392 q393)
                                                    have q395 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q394
                                                    have q396 := HeckeWeil.Money.NormLemma.tr _ (10 * (q4 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (Param.L u)) q395
                                                    have q397 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q396
                                                    have q398 := HeckeWeil.Money.Translate.r_le (-Param.P u) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q391) q397
                                                    have q400 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                                    have q401 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                    have q402 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                    have q403 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                    have q404 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q402 q403
                                                    have q405 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q401 q404)
                                                    have q406 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q405) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                    have q407 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q406
                                                    have q408 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                    have q409 := HeckeWeil.Money.NormLemma.tr _ _ _ q400 (HeckeWeil.Money.NormLemma.tr _ _ _ q407 q408)
                                                    have q410 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q409
                                                    have q411 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q392 q393) q410
                                                    have q412 := HeckeWeil.Money.Translate.r_le (-scope u) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q411) (HeckeWeil.Money.NormLemma.rr t)
                                                    have q413 := HeckeWeil.Money.Translate.yes _ _ q412 (And.left ht)
                                                    have q414 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q9) q191
                                                    let q418 := q311 + q28
                                                    have q419 := HeckeWeil.Money.payScale 1733 4096 q418 (q311 + (q24 + q214)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (@HeckeWeil.Money.payRight 7098368 q28 _ q311 _
                                                      (@HeckeWeil.Money.payRight 7098368 q27 q214 q24 _ (@HeckeWeil.Money.payRight 7098368 _ _ q26 _ q72)))
                                                    have q420 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437 16482563
                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q420
                                                    have q422 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q421)
                                                    have q423 := HeckeWeil.Money.payScale 1733 9511 q418 q34 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q28 _ q422)
                                                    have q424 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
                                                    have q428 := fun (q1 : ¬-Param.P u ≤ t + 10 / Param.L u) => have q399 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q398 q1) :);
                                                      have q415 := (HeckeWeil.Money.protectCut _ q388 (HeckeWeil.Money.DB.mulScale 9 0 q316) (HeckeWeil.Money.NormLemma.rr q319) (HeckeWeil.Money.NormLemma.rr q321)
                                                      (HeckeWeil.Money.NormLemma.rr q323) q399 q413 (HeckeWeil.Money.DB.evenPos _ 100 q314) q414 :); have q416 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                      (HeckeWeil.Money.Bridge.right q14) _ q329 _ (@HeckeWeil.Money.Bridge.dyadic _ q16 q17 (@HeckeWeil.Money.Bridge.right q16) 1) (HeckeWeil.Money.DB.evenPos _ 100 q314) q415 :);
                                                      have q417 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q288 _ q306) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q312 q313) q416 :);
                                                      have q425 := (HeckeWeil.Money.stepLL _ _ _ q417 (HeckeWeil.Money.payLe _ _ _ _ _ _ q419 q423 q424) :); have q426 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q256 q280)
                                                      (HeckeWeil.Money.stepTL _ _ _ q305 q425) :); have q427 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q66 q177) (HeckeWeil.Money.stepTT _ _ _ q233 q426) :);
                                                      (HeckeWeil.Money.crash _ q427 :)
                                                    exact Classical.byContradiction q428), by (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                               let q3 : ℝ := Nat.cast u.t
                                                                                               let q4 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3
                                                                                               let q5 : ℝ := Nat.cast (Param.r u)
                                                                                               let q6 := Real.log q5
                                                                                               have q7 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                                               have q17 := fun (q8 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                 (q9 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                 have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q8 :); have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                                                                                                 (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q9 :);
                                                                                                 have q16 := (fun (q10 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                                                                 have q14 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q10 :); have q15 := (HeckeWeil.Money.stepTT _ _ _ q11
                                                                                                 (HeckeWeil.Money.stepTT _ _ _ q12 q14) :); (HeckeWeil.Money.crash _ q15 :) :); (HeckeWeil.Money.refuteLt _ _ q16 :)
                                                                                               have q18 := HeckeWeil.Money.protectCut _ q17 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                               have q19 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 2) HeckeWeil.Money.DB.onePos q18
                                                                                               have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                               have q21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q20
                                                                                               have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q21 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                                               have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q22
                                                                                               have q24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q3)
                                                                                               have q25 := HeckeWeil.Money.Translate.yes _ _ q24 (Param.t_big u)
                                                                                               have q26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q25
                                                                                               let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3)
                                                                                               have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q28) _ (HeckeWeil.Money.payLeaf 0 1 q4)
                                                                                               have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q31
                                                                                               have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4) _ (HeckeWeil.Money.payLeaf 1 1 q28)
                                                                                               have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q33
                                                                                               have q39 := fun (q27 : q28 = q4) (q29 : q28 ≤ q6) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q27) :);
                                                                                                 have q38 := (fun (q30 : q6 < q4) => have q36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q28 q6 q34
                                                                                                 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q6 q4
                                                                                                 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q32 q30) :); (HeckeWeil.Money.crash _
                                                                                                 (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :); (HeckeWeil.Money.refuteLt _ _ q38 :)
                                                                                               have q40 := HeckeWeil.Money.NormLemma.ticomm q3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                               have q42 := HeckeWeil.Money.DB.rpPos _ q3 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                               have q43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q3)
                                                                                               have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q43
                                                                                               have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q44
                                                                                               have q46 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q45
                                                                                               have q47 := HeckeWeil.Money.Translate.yes _ _ q46 (Param.r_eq u)
                                                                                               have q48 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
                                                                                               have q49 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q48
                                                                                               have q50 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q4) _ _ _ (HeckeWeil.Money.Bridge.right q6)
                                                                                                 (HeckeWeil.Money.DB.mulPP _ _ q19 q26) q49
                                                                                               let q52 := HeckeWeil.Money.NormLemma.qp 99 0 * q6
                                                                                               have q56 := fun (q51 : q52 ≤ 0) => have q55 := (fun (q53 : 0 < q6) => have q54 := (HeckeWeil.Money.DB.Same.pos
                                                                                                 (HeckeWeil.Money.DB.scaleSame 99 0 q6) q53 :); (HeckeWeil.Money.absurdLt _ _ q54 q51 :) :); (HeckeWeil.Money.refuteLt _ _ q55 :)
                                                                                               let q58 := q52⁻¹
                                                                                               have q62 := fun (q57 : q58 ≤ 0) => have q61 := (fun (q59 : 0 < q52) => have q60 := (HeckeWeil.Money.DB.Same.pos
                                                                                                 (HeckeWeil.Money.DB.invSame q52) q59 :); (HeckeWeil.Money.absurdLt _ _ q60 q57 :) :); (HeckeWeil.Money.refuteLt _ _ q61 :)
                                                                                               let q64 := HeckeWeil.Money.scale 1 q52
                                                                                               let q65 := HeckeWeil.Money.scale 100 q6
                                                                                               let q67 := Real.log q6
                                                                                               let q68 := q67 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               let q69 := Real.log q4
                                                                                               let q70 := Real.log q3
                                                                                               let q71 := HeckeWeil.Money.NormLemma.qp 9 0 * q58
                                                                                               let q72 := Real.log q71
                                                                                               let q73 := Real.log q58
                                                                                               let q74 := Real.log q52
                                                                                               let q75 := -q74
                                                                                               let q76 := q5 ^ 100
                                                                                               let q77 := Real.log q76
                                                                                               let q78 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q72
                                                                                               let q80 := t + q71
                                                                                               let q81 := q52 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                                                               let q82 := HeckeWeil.Money.scale 2 q71
                                                                                               let q83 := HeckeWeil.Money.scale 2 q81
                                                                                               have q108 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 3549184000 q6)
                                                                                               have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q108
                                                                                               let q110 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 q67
                                                                                               let q111 := HeckeWeil.Money.scale 3549184 q74
                                                                                               let q112 := q110 + q111
                                                                                               let q113 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1) + HeckeWeil.Money.scale 35491840 q77 + q112
                                                                                               let q114 := Real.log q81
                                                                                               let q115 := HeckeWeil.Money.scale 35491840 q114
                                                                                               let q116 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 q69
                                                                                               let q117 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q116
                                                                                               let q118 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q115 + q117
                                                                                               let q119 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 q70
                                                                                               let q120 := q119 + HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                               let q121 := q118 + (q120 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q122 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q109)
                                                                                               let q123 := HeckeWeil.Money.scale 0 q6
                                                                                               let q124 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + q123
                                                                                               let q125 := q124 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q126 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1 + HeckeWeil.Money.scale 3549184000 q6
                                                                                               let q127 := q126 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q113 + q121
                                                                                               have q128 := HeckeWeil.Money.payScale 35491840 100 (q125 + q113 + q121) q127 q6 q122
                                                                                               have q129 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 35491840 35491840 q77)
                                                                                               have q130 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q129)
                                                                                               have q132 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                                               have q133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q132)
                                                                                               let q134 := HeckeWeil.Money.scale 70983680 q77
                                                                                               let q135 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log 1) + q134 + q112
                                                                                               have q136 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q133)
                                                                                               let q137 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904000 1 + q123
                                                                                               let q138 := q137 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q139 := q138 + q135
                                                                                               let q140 := q139 + q121
                                                                                               have q141 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q140
                                                                                                 (q125 + q135 + q121) 1 q136
                                                                                               have q142 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                               have q143 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q142
                                                                                               have q144 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q143)
                                                                                               have q145 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808248354816 1 q140
                                                                                                 (q137 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q135 + q121)
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q121 _ q144)
                                                                                               have q147 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816
                                                                                                 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                               have q148 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q119 _ q147)
                                                                                               have q149 := HeckeWeil.Money.payRight _ _ _ q139 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q148)
                                                                                               have q151 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1207724732157924059508793742703112827808244805632
                                                                                                 (Real.log 1)
                                                                                               have q152 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q151)
                                                                                               let q153 := q119 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                               let q154 := q153 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                               have q155 := HeckeWeil.Money.payLeft _ _ _ (q118 + q154) _ (HeckeWeil.Money.payRight _ _ _ q138 _ q152)
                                                                                               have q158 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               have q159 := HeckeWeil.Money.payLeft _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q158)
                                                                                               let q160 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861
                                                                                                 (Real.log 1) + q134 + q112
                                                                                               let q161 := q138 + q160
                                                                                               have q162 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q159)
                                                                                               have q163 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                               have q164 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q163
                                                                                               let q165 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q115 + q117
                                                                                               have q166 := HeckeWeil.Money.payRight _ _ _ q165 _ (HeckeWeil.Money.payRight _ _ _ q153 _ q164)
                                                                                               let q167 := q153 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                               let q168 := q165 + q167
                                                                                               let q169 := q161 + q168
                                                                                               have q170 := HeckeWeil.Money.payScale 3549184 2 (q161 + (q165 + q154)) q169 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q161 _ q166)
                                                                                               have q171 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                               have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q171
                                                                                               have q173 := HeckeWeil.Money.payRight _ _ _ q165 _ (HeckeWeil.Money.payRight _ _ _ q153 _ q172)
                                                                                               have q174 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q170 (HeckeWeil.Money.payRight _ _ _ q161 _ q173)
                                                                                               have q176 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q176
                                                                                               have q178 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q177)
                                                                                               let q179 := q137 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654727098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q180 := HeckeWeil.Money.payScale 3549184 2 q169 (q179 + q160 + q168) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q168 _ q178)
                                                                                               have q181 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006662020861 3549184
                                                                                                 (Real.log 1)
                                                                                               have q182 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q181)
                                                                                               have q183 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q182)
                                                                                               let q185 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045
                                                                                                 (Real.log 1) + q134
                                                                                               have q186 := HeckeWeil.Money.payRight _ _ _ q185 _ (@HeckeWeil.Money.payRight 3549184 _ q111 q110 q74 (@HeckeWeil.Money.payLeaf 0 3549184 q74))
                                                                                               have q187 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q186)
                                                                                               have q188 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 3549184 q67
                                                                                               let q189 := HeckeWeil.Money.scale 0 q74
                                                                                               have q190 := HeckeWeil.Money.payRight _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q188)
                                                                                               let q191 := q118 + q167
                                                                                               have q192 := HeckeWeil.Money.payLeft _ _ _ q191 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q190)
                                                                                               have q193 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3549184 q168 _ _ _
                                                                                                 (@HeckeWeil.Money.payLeft 3549184 q165 q118 q167 _ q159)) q192
                                                                                               have q198 := fun (q194 : 0 < q58) => have q197 := (fun (q195 : q52 ≤ 0) => have q196 := (HeckeWeil.Money.DB.Same.np
                                                                                                 (HeckeWeil.Money.DB.invSame q52) q195 :); (HeckeWeil.Money.absurdLe _ _ q196 q194 :) :); (HeckeWeil.Money.refuteLe _ _ q197 :)
                                                                                               have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 35491840 q114)
                                                                                               have q202 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q201)
                                                                                               let q203 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808255453184 q67
                                                                                               let q204 := q179 + (q185 + (q203 + q189))
                                                                                               let q205 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 0 q114
                                                                                               let q206 := q205 + q117
                                                                                               let q207 := q206 + q167
                                                                                               let q208 := q204 + q207
                                                                                               have q209 := HeckeWeil.Money.payScale 3549184 10 q208 (q204 + q191) q114 (HeckeWeil.Money.payRight _ _ _ q204 _ q202)
                                                                                               have q210 := HeckeWeil.Money.payRight _ _ _ q179 _ (@HeckeWeil.Money.payRight 3549184 _ _ q185 q74
                                                                                                 (@HeckeWeil.Money.payRight 3549184 q189 q111 q203 q74 (@HeckeWeil.Money.payLeaf 0 3549184 q74)))
                                                                                               let q211 := q203 + q111
                                                                                               let q212 := q185 + q211
                                                                                               let q213 := q179 + q212
                                                                                               have q214 := HeckeWeil.Money.payScale 3549184 1 q208 (q213 + q207) q74 (HeckeWeil.Money.payLeft _ _ _ q207 _ q210)
                                                                                               let q217 := HeckeWeil.Money.scale 0 q70
                                                                                               let q218 := q217 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                               have q219 := HeckeWeil.Money.payLeft _ _ _ q218 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q117 q205 _
                                                                                                 (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ q116 _
                                                                                                 (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 1207724732157924059508793742703112827808248354816 _)))
                                                                                               have q220 := HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827808248354816 q70
                                                                                               have q221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q220
                                                                                               have q222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q221
                                                                                               have q223 := HeckeWeil.Money.payRight _ _ _ q213 _ (HeckeWeil.Money.payRight _ _ _ q206 _ q222)
                                                                                               have q224 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q213 _ q219) q223
                                                                                               have q225 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808248354816 1207724732157924059508793742703112827808248354816 q69
                                                                                               have q226 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q225
                                                                                               have q227 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q205 _ q226)
                                                                                               have q231 := HeckeWeil.Money.payLeaf 7098368 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q232 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q231
                                                                                               have q233 := HeckeWeil.Money.payLeft _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q232)
                                                                                               let q234 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616496709632 q69
                                                                                               let q235 := q205 + (HeckeWeil.Money.scale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q234)
                                                                                               let q236 := q235 + q218
                                                                                               let q237 := q137 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q212 + q236
                                                                                               have q238 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 10000 q237
                                                                                                 (q213 + q236) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q236 _ q233)
                                                                                               have q239 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1
                                                                                               have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q239)
                                                                                               have q241 := HeckeWeil.Money.payLeft _ _ _ q236 _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q240)
                                                                                               let q242 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808000 1 + q123
                                                                                               let q243 := q242 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q244 := q243 + q212
                                                                                               have q245 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654714880000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000 6932 q237
                                                                                                 (q244 + q236) 1 q241
                                                                                               have q247 := HeckeWeil.Money.payRight _ _ _ q244 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ q218 q235 _
                                                                                                 (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 _ _ q217 _ q147)))
                                                                                               have q248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q220
                                                                                               have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q248
                                                                                               have q250 := HeckeWeil.Money.payRight _ _ _ q244 _ (HeckeWeil.Money.payRight _ _ _ q235 _ q249)
                                                                                               have q251 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q252 := HeckeWeil.Money.payRight _ _ _ q205 _ (HeckeWeil.Money.payLeft _ _ _ q234 _ q251)
                                                                                               let q253 := q120 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                               have q254 := HeckeWeil.Money.payRight _ _ _ q244 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q252)
                                                                                               have q255 := HeckeWeil.Money.payRight _ _ _ q243 _
                                                                                                 (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 q185 _ q211 _
                                                                                                 (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 _ _ q134 _
                                                                                                 (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999848361204734578849375315672666755324111006665570045 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390168860413 _)))
                                                                                               have q256 := HeckeWeil.Money.payLeft _ _ _ (q205 + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) + q234) + q253) _ q255
                                                                                               have q262 := fun (q257 : 0 < q4) (q258 : 0 ≤ q3) => have q261 := (fun (q259 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                                                 HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q259 q258) q257 :); (HeckeWeil.Money.refuteLe _ _ q261 :)
                                                                                               have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q225
                                                                                               have q266 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q205 _ q265)
                                                                                               let q267 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094297599999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566396834430458
                                                                                                 (Real.log 1) + q134
                                                                                               have q268 := HeckeWeil.Money.payRight _ _ _ (q243 + (q267 + q211)) _ q266
                                                                                               have q269 := HeckeWeil.Money.payRight _ _ _ q243 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808248354816 q211 _ q267 q67
                                                                                                 (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808248354816 q203 _ q111 q67
                                                                                                 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808255453184 1207724732157924059508793742703112827808248354816 q67)))
                                                                                               let q270 := q205 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q116) + q253
                                                                                               let q272 := q124 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q273 := HeckeWeil.Money.payRight _ _ _ q272 _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808251904000 q112 _ q267 q67
                                                                                                 (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808251904000 q110 _ q111 q67
                                                                                                 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 q67)))
                                                                                               have q274 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082483548160000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904000 1207724732157924059508793742703112827808251904000 1
                                                                                               have q275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q274)
                                                                                               let q276 := q267 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000 q67 + q111)
                                                                                               have q277 := HeckeWeil.Money.payLeft _ _ _ q270 _ (HeckeWeil.Money.payLeft _ _ _ q276 _ q275)
                                                                                               have q278 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q273) q277
                                                                                               have q279 := HeckeWeil.Money.payLeaf 7098368 154588765716214279617125599065998441959456243712000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q279
                                                                                               have q281 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q242 _ q280)
                                                                                               let q282 := q243 + q276 + q270
                                                                                               have q283 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808251904000 128 q282
                                                                                                 (q242 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q276 + q270) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q270 _ q281)
                                                                                               have q284 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q278 (HeckeWeil.Money.payNeg _ _ _ _ q283)
                                                                                               let q285 := q267 + q112
                                                                                               have q286 := HeckeWeil.Money.payScale 3549184000 340282366920938463463374607431768211456 (q272 + q285 + q270) q282 q68 q284
                                                                                               have q291 := fun (q287 : 0 < q52) => have q290 := (fun (q288 : q6 ≤ 0) => have q289 := (HeckeWeil.Money.DB.Same.np
                                                                                                 (HeckeWeil.Money.DB.scaleSame 99 0 q6) q288 :); (HeckeWeil.Money.absurdLe _ _ q289 q287 :) :); (HeckeWeil.Money.refuteLe _ _ q290 :)
                                                                                               let q295 := q126 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 154588765716214279617125599065998441959456250810368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q296 := HeckeWeil.Money.payRight _ _ _ q295 _
                                                                                                 (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ q267 q112 _
                                                                                                 (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ _ q134 _
                                                                                                 (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _)))
                                                                                               have q297 := HeckeWeil.Money.payLeaf 154588765716214279617125599065998441959456250810368 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q297
                                                                                               have q299 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q298)
                                                                                               let q300 := q126 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q301 := q300 + q135
                                                                                               have q302 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 1
                                                                                                 (q295 + q135 + q270) (q301 + q270) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q270 _ q299)
                                                                                               have q303 := HeckeWeil.Money.payLeft _ _ _ q253 _
                                                                                                 (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ q117 q205 _
                                                                                                 (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _ _ q116 _
                                                                                                 (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547148799999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283198417215229 _)))
                                                                                               have q304 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q302 (HeckeWeil.Money.payRight _ _ _ q301 _ q303)
                                                                                               have q306 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654668025597 35491840
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q306
                                                                                               have q308 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q307)
                                                                                               let q309 := q206 + q253
                                                                                               let q310 := q126 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q113
                                                                                               have q311 := HeckeWeil.Money.payScale 35491840 1 (q300 + q113 + q309) (q310 + q309) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q309 _ q308)
                                                                                               have q312 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q311 (@HeckeWeil.Money.payRight 35491840 q309 _ q310 q114
                                                                                                 (@HeckeWeil.Money.payLeft 35491840 q206 q118 q253 q114 (HeckeWeil.Money.payLeft _ _ _ q117 _ q201)))
                                                                                               have q318 := fun (q313 : q78 < q77) (q314 : 0 < q76) => have q317 := (fun (q315 : q76 ≤ q82) => HeckeWeil.Money.absurdLe _ _
                                                                                                 (@HeckeWeil.Money.Bridge.cmpLe _ q76 q77 (HeckeWeil.Money.Bridge.right q76) _ q82 q78 (@HeckeWeil.Money.Bridge.dyadic _ q71 q72
                                                                                                 (@HeckeWeil.Money.Bridge.right q71) 1) q314 q315) q313 :); (HeckeWeil.Money.refuteLe _ _ q317 :)
                                                                                               let q324 := q310 + q121
                                                                                               have q325 := HeckeWeil.Money.payScale 1733 4096 q324 (q310 + (q118 + q253)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                                 (@HeckeWeil.Money.payRight 7098368 q121 _ q310 _ (@HeckeWeil.Money.payRight 7098368 _ q253 q118 _
                                                                                                 (@HeckeWeil.Money.payRight 7098368 _ _ q120 _ q164)))
                                                                                               have q326 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547148800000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654703517437 16482563
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808248354816
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q326
                                                                                               have q328 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q327)
                                                                                               have q329 := HeckeWeil.Money.payScale 1733 9511 q324 q127 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q121 _ q328)
                                                                                               have q335 := fun (q63 : q64 = q65 → q28 = q4 → 0 < q52 → q6 ≤ q28 → 0 < q4) (q66 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 340282366920938463463374607431768211456 q68 ≤ q6 → q69 ≤ q67 → Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → q69 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q70 → q72 = Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0) + q73 → q74 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q67 → Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q70 → HeckeWeil.Money.scale 9510
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → HeckeWeil.Money.scale 10000 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q73 = q75 → q77 = q65 → q78 < q77)
                                                                                                 (q79 : q80 = q80 → q76 < q80 → t ≤ q81 → q82 < q76 → q76 ≤ q83) (q84 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q85 : q4 ≤ q6) (q86 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q87 : 0 < q76) (q88 : q6 ≤ q28) (q89 : q28 = q4) (q90 : Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q70)
                                                                                                 (q91 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) (q92 : HeckeWeil.Money.scale 9510 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q93 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q94 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 3 0)) (q95 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q96 : HeckeWeil.Money.scale 10000 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q97 : Real.log 1 = 0) (q98 : 0 ≤ q3) (q99 : t ≤ q81) (q100 : q76 < q80)
                                                                                                 (q101 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (q102 : HeckeWeil.Money.scale 1
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                                                 (q103 : q80 = q80) (q104 : q73 = q75) (q105 : q64 = q65) (q106 : q77 = q65) => have q131 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q128
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q121 _ q130) (HeckeWeil.Money.flipEq _ _ q106) :); have q146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q145
                                                                                                 (@HeckeWeil.Money.flipEq _ _ q102) :); have q150 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q144) q149
                                                                                                 (@HeckeWeil.Money.flipEq _ _ q101) :); have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payZero 1207724732157924059508793742703112827808244805632 _) q155 (HeckeWeil.Money.flipEq _ _ q97) :);
                                                                                                 have q157 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q131 q146) (HeckeWeil.Money.stepLL _ _ _ q150 q156) :);
                                                                                                 have q175 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q162 q174 (@HeckeWeil.Money.weakenEq _ _ q94) :);
                                                                                                 have q184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q161 _ q173) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q180 q183)
                                                                                                 (@HeckeWeil.Money.weakenEq _ _ q93) :); have q305 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q270 _ q296) q304 q84 :); have q334 := (fun (q107 : 0 < q58) => have q199 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                                                 (HeckeWeil.Money.protectCut _ q198 q107) :); have q200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q187 q193 (HeckeWeil.Money.weakenEq _ _ q199) :);
                                                                                                 have q215 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q209 q214 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q52 0 9
                                                                                                 (@HeckeWeil.Money.relax _ q52 (HeckeWeil.Money.protectCut _ q198 q107)))) :); have q216 := (HeckeWeil.Money.stepLL _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q175 q184) (HeckeWeil.Money.stepLL _ _ _ q200 q215) :); have q228 := (q63 q105 q89
                                                                                                 (HeckeWeil.Money.protectCut _ q198 q107) q88 :); have q229 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q228) :);
                                                                                                 have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224 (HeckeWeil.Money.payRight _ _ _ q213 _ q227) q229 :);
                                                                                                 have q246 := (HeckeWeil.Money.stepLT _ _ _ q230 (HeckeWeil.Money.payLt _ _ _ _ _ _ q238 q245 q96) :);
                                                                                                 have q263 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q7 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q262 q228 q98) q86 :);
                                                                                                 have q264 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q247 q250 q90)
                                                                                                 (HeckeWeil.Money.payLt _ _ _ _ _ _ q254 q256 q263) :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q268
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q270 _ q269) (@HeckeWeil.Money.Bridge.cmpLe _ q4 q69 (HeckeWeil.Money.Bridge.right q4) _ q6 q67
                                                                                                 (HeckeWeil.Money.Bridge.right q6) q228 q85) :); have q292 := (HeckeWeil.Money.protectCut _ q291 (HeckeWeil.Money.protectCut _ q198 q107) :);
                                                                                                 have q293 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q6) 128 q292 :);
                                                                                                 have q294 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q286 (@HeckeWeil.Money.payLeft 3549184000 _ _ q270 q6
                                                                                                 (@HeckeWeil.Money.payLeft 3549184000 q272 _ q285 q6 (@HeckeWeil.Money.payLeft 3549184000 q124 q126 _ q6 q108))) q293 :);
                                                                                                 have q319 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 9 0 q58) q107 :); have q320 := (q66 q84 q293
                                                                                                 (@HeckeWeil.Money.Bridge.cmpLe _ q4 q69 (HeckeWeil.Money.Bridge.right q4) _ q6 q67 (HeckeWeil.Money.Bridge.right q6) q228 q85) q263
                                                                                                 (HeckeWeil.Money.DB.mulLogP _ _ q228) (HeckeWeil.Money.DB.mulLogP _ _ q319) q199 q90 q92 q93 q94 q95 q96 q97 q101 q102 q104 q106 :);
                                                                                                 have q321 := (q79 q103 q100 q99 (HeckeWeil.Money.protectCut _ q318 q320 q87) :); have q322 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                                                                 (HeckeWeil.Money.Bridge.right q76) _ q83 _ (@HeckeWeil.Money.Bridge.dyadic _ q81 q114 (@HeckeWeil.Money.Bridge.right q81) 1) q87 q321 :);
                                                                                                 have q323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 35491840 _ q301 _ q77
                                                                                                 (@HeckeWeil.Money.payRight 35491840 q113 q135 q300 q77 (HeckeWeil.Money.payLeft _ _ _ q112 _ q129))) q312 q322 :);
                                                                                                 have q330 := (HeckeWeil.Money.stepLL _ _ _ q323 (HeckeWeil.Money.payLe _ _ _ _ _ _ q325 q329 q91) :);
                                                                                                 have q331 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q271 q294) (HeckeWeil.Money.stepTL _ _ _ q305 q330) :);
                                                                                                 have q332 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q246 q264) q331 :); have q333 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q157 q216) q332 :); (HeckeWeil.Money.crash _ q333 :) :); (HeckeWeil.Money.refuteLt _ _ q334 :)
                                                                                               let q341 := HeckeWeil.Money.scale 0 q52
                                                                                               let q342 := HeckeWeil.Money.scale 100 q4
                                                                                               let q343 := q342 + HeckeWeil.Money.scale 100 q28
                                                                                               let q344 := q65 + q341 + q343
                                                                                               have q345 := HeckeWeil.Money.payScale 1 1 q344 (q65 + q64 + q343) q52 (@HeckeWeil.Money.payLeft 1 _ _ _ q52
                                                                                                 (@HeckeWeil.Money.payRight 1 _ q64 q65 q52 (@HeckeWeil.Money.payLeaf 0 1 q52)))
                                                                                               let q346 := HeckeWeil.Money.scale 200 q6 + q341
                                                                                               have q347 := HeckeWeil.Money.payScale 1 100 q344 (q346 + q343) q6 (@HeckeWeil.Money.payLeft 100 _ _ q343 q6
                                                                                                 (@HeckeWeil.Money.payLeft 100 q65 _ q341 q6 (@HeckeWeil.Money.payLeaf 100 100 q6)))
                                                                                               have q349 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payLeaf 0 100 q28)
                                                                                               let q350 := HeckeWeil.Money.scale 0 q28
                                                                                               have q351 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payLeaf 100 100 q4)
                                                                                               let q353 := HeckeWeil.Money.scale 200 q4 + q350
                                                                                               have q354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6) _ (HeckeWeil.Money.payLeaf 0 1 q52)
                                                                                               have q360 := fun (q336 : q64 = q65) (q337 : q28 = q4) (q338 : 0 < q52) (q339 : q6 ≤ q28) =>
                                                                                                 have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q347 (HeckeWeil.Money.weakenEq _ _ q336) :);
                                                                                                 have q352 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q346 _ q349) (HeckeWeil.Money.payRight _ _ _ q346 _ q351)
                                                                                                 (HeckeWeil.Money.weakenEq _ _ q337) :); have q355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q346 + q353))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q353 _ q354) q338 :); have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q6
                                                                                                 (@HeckeWeil.Money.payLeft 100 q65 _ q64 q6 (@HeckeWeil.Money.payLeaf 100 100 q6))) (@HeckeWeil.Money.payRight 100 _ q343 _ q28 q349) q339 :);
                                                                                                 have q359 := (fun (q340 : q4 ≤ 0) => have q357 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q4 _
                                                                                                 (@HeckeWeil.Money.payRight 100 _ q353 _ q4 q351) (@HeckeWeil.Money.payZero 100 _) q340) q356 :); have q358 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q348 q352) (HeckeWeil.Money.stepTL _ _ _ q355 q357) :); (HeckeWeil.Money.crash _ q358 :) :);
                                                                                                 (HeckeWeil.Money.refuteLe _ _ q359 :)
                                                                                               have q380 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 709836800 q6)
                                                                                               have q381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q380
                                                                                               let q382 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 q67
                                                                                               let q383 := HeckeWeil.Money.scale 7098368 q74 + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               let q384 := q382 + q383
                                                                                               let q385 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1) + HeckeWeil.Money.scale 7098368 q77 + q384
                                                                                               let q386 := HeckeWeil.Money.scale 7098368 q73
                                                                                               let q387 := HeckeWeil.Money.scale 7098368 q72
                                                                                               let q388 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 q69
                                                                                               let q389 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 q70
                                                                                               let q390 := q388 + q389
                                                                                               let q391 := q390 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               let q392 := q386 + q387 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q391
                                                                                               have q393 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q381)
                                                                                               let q394 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + q123
                                                                                               let q395 := q394 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q396 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1 + HeckeWeil.Money.scale 709836800 q6
                                                                                               let q397 := q396 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q385
                                                                                               have q398 := HeckeWeil.Money.payScale 7098368 100 (q395 + q385 + q392) (q397 + q392) q6 q393
                                                                                               have q399 := HeckeWeil.Money.payRight _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 7098368 7098368 q77)
                                                                                               have q400 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payLeft _ _ _ q384 _ q399)
                                                                                               have q402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 7098368 _ q386 q387 q73
                                                                                                 (@HeckeWeil.Money.payLeaf 0 7098368 q73))
                                                                                               let q403 := HeckeWeil.Money.scale 14196736 q77
                                                                                               let q404 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798
                                                                                                 (Real.log 1) + q403
                                                                                               let q405 := q404 + q384
                                                                                               have q406 := HeckeWeil.Money.payRight _ _ _ (q395 + q405) _ (HeckeWeil.Money.payLeft _ _ _ q391 _ q402)
                                                                                               have q407 := HeckeWeil.Money.payRight _ _ _ q404 _ (@HeckeWeil.Money.payRight 7098368 _ q383 q382 q74
                                                                                                 (@HeckeWeil.Money.payLeft 7098368 q189 _ _ q74 (@HeckeWeil.Money.payLeaf 0 7098368 q74)))
                                                                                               let q408 := HeckeWeil.Money.scale 0 q73
                                                                                               let q409 := q408 + q387
                                                                                               let q410 := q409 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                               let q411 := q410 + q391
                                                                                               have q412 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q395 _ q407)
                                                                                               have q414 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                                               have q415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q414)
                                                                                               let q416 := q382 + (q189 + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                                                               let q417 := q404 + q416
                                                                                               have q418 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payLeft _ _ _ q417 _ q415)
                                                                                               let q419 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 1 + q123
                                                                                               let q420 := q419 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q421 := q420 + q417
                                                                                               let q422 := q421 + q411
                                                                                               have q423 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561657479168 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q422
                                                                                                 (q395 + q417 + q411) 1 q418
                                                                                               have q424 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                               have q425 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q424
                                                                                               have q426 := HeckeWeil.Money.payLeft _ _ _ q417 _ (HeckeWeil.Money.payRight _ _ _ q419 _ q425)
                                                                                               have q427 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561657479168 1 q422
                                                                                                 (q419 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q417 + q411)
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q411 _ q426)
                                                                                               have q429 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561657479168 (Real.log
                                                                                                 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                               have q430 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q429
                                                                                               have q431 := HeckeWeil.Money.payRight _ _ _ q410 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q430)
                                                                                               have q434 := HeckeWeil.Money.payRight _ _ _ q420 _ (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561664577536 q404 _ q416 _
                                                                                                 (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561664577536 _ _ q403 _
                                                                                                 (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798 241544946431584811901758748540622565561664577536 _)))
                                                                                               let q435 := q390 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q436 := HeckeWeil.Money.payLeft _ _ _ (q410 + q435) _ q434
                                                                                               have q438 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
                                                                                               have q439 := HeckeWeil.Money.payLeft _ _ _
                                                                                                 (HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q438
                                                                                               have q440 := HeckeWeil.Money.payLeft _ _ _ q435 _ (HeckeWeil.Money.payRight _ _ _ q409 _ q439)
                                                                                               let q441 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201383414334
                                                                                                 (Real.log 1) + q403
                                                                                               let q442 := q441 + q416
                                                                                               let q443 := q420 + q442
                                                                                               have q444 := HeckeWeil.Money.payLeaf 14196736 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                               have q445 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q444
                                                                                               have q446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q445
                                                                                               let q447 := q409 + (HeckeWeil.Money.scale 0 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                               have q448 := HeckeWeil.Money.payRight _ _ _ q447 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q446)
                                                                                               let q449 := q447 + (q390 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21295104
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               have q450 := HeckeWeil.Money.payScale 7098368 1 (q443 + (q447 + q435)) (q443 + q449) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q443 _ q448)
                                                                                               have q451 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530974677566 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q451
                                                                                               have q453 := HeckeWeil.Money.payLeft _ _ _ q442 _ (HeckeWeil.Money.payRight _ _ _ q419 _ q452)
                                                                                               have q454 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q450 (HeckeWeil.Money.payLeft _ _ _ q449 _ q453)
                                                                                               have q456 := HeckeWeil.Money.payLeaf 7098368 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                                               have q457 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q456
                                                                                               have q458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q457
                                                                                               have q459 := HeckeWeil.Money.payRight _ _ _ q447 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q458)
                                                                                               let q460 := q419 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530981775934
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q461 := q460 + q442
                                                                                               let q462 := q447 + (q390 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               have q463 := HeckeWeil.Money.payScale 7098368 2 (q461 + q462)
                                                                                                 (q461 + (q447 + (q390 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 21295104
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q461 _ q459)
                                                                                               have q464 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                               have q465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q464
                                                                                               have q466 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q465
                                                                                               have q467 := HeckeWeil.Money.payRight _ _ _ q447 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q466)
                                                                                               have q468 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q463 (HeckeWeil.Money.payRight _ _ _ q461 _ q467)
                                                                                               have q469 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               have q470 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q189 _ q469)
                                                                                               have q471 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payRight _ _ _ q441 _ q470)
                                                                                               have q473 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q474 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q473
                                                                                               let q475 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966
                                                                                                 (Real.log 1) + q403
                                                                                               let q476 := q189 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                               let q477 := q382 + q476
                                                                                               let q478 := q475 + q477
                                                                                               have q479 := HeckeWeil.Money.payLeft _ _ _ q478 _ (HeckeWeil.Money.payRight _ _ _ q419 _ q474)
                                                                                               let q480 := q419 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q481 := q480 + q478
                                                                                               have q482 := HeckeWeil.Money.payScale 7098368 2 (q481 + q462) (q460 + q478 + q462) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q462 _ q479)
                                                                                               have q483 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966 7098368
                                                                                                 (Real.log 1)
                                                                                               have q484 := HeckeWeil.Money.payLeft _ _ _ q477 _ (HeckeWeil.Money.payLeft _ _ _ q403 _ q483)
                                                                                               have q485 := HeckeWeil.Money.payRight 7098368 q478 (q441 + q477) q460 (Real.log 1) q484
                                                                                               have q486 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q482 (HeckeWeil.Money.payLeft _ _ _ q462 _ q485)
                                                                                               have q487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q464
                                                                                               have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q487
                                                                                               have q489 := HeckeWeil.Money.payRight _ _ _ q447 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q488)
                                                                                               let q491 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800 q67
                                                                                               have q492 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payRight _ _ _ q189 _ q469)
                                                                                               have q493 := HeckeWeil.Money.payRight _ _ _ q480 _ (HeckeWeil.Money.payRight _ _ _ q475 _ q492)
                                                                                               let q494 := q390 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               let q495 := q447 + q494
                                                                                               have q496 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 7098368 q67
                                                                                               have q497 := HeckeWeil.Money.payRight 7098368 (q491 + q476) q477 q475 q67 (HeckeWeil.Money.payLeft _ _ _ q476 _ q496)
                                                                                               have q498 := HeckeWeil.Money.payLeft _ _ _ q495 _ (HeckeWeil.Money.payRight _ _ _ q480 _ q497)
                                                                                               have q499 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q495 _ q493) q498
                                                                                               have q500 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 0 7098368 q74)
                                                                                               have q501 := HeckeWeil.Money.payRight _ _ _ q475 _ (HeckeWeil.Money.payRight _ _ _ q491 _ q500)
                                                                                               have q502 := HeckeWeil.Money.payLeft _ _ _ q495 _ (HeckeWeil.Money.payRight _ _ _ q480 _ q501)
                                                                                               have q506 := HeckeWeil.Money.payRight _ _ _ q408 _ (HeckeWeil.Money.payLeaf 0 7098368 q72)
                                                                                               have q507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q506
                                                                                               let q508 := q491 + q383
                                                                                               let q509 := q475 + q508
                                                                                               let q510 := q480 + q509
                                                                                               have q511 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q507)
                                                                                               let q512 := HeckeWeil.Money.scale 0 q72
                                                                                               have q513 := HeckeWeil.Money.payLeft _ _ _ q512 _ (HeckeWeil.Money.payLeaf 0 7098368 q73)
                                                                                               have q514 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q513
                                                                                               have q515 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q514)
                                                                                               have q516 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 7098368 _ _ q510 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q494 _
                                                                                                 (@HeckeWeil.Money.payRight 7098368 _ _ _ _ q439))) q515
                                                                                               have q518 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262 241544946431584811901758748540622565561657479168
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q519 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q518
                                                                                               let q520 := q386 + q512
                                                                                               have q521 := HeckeWeil.Money.payLeft _ _ _ (q388 + q217 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log
                                                                                                 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q520 _ q519)
                                                                                               have q522 := HeckeWeil.Money.payLeaf 0 241544946431584811901758748540622565561657479168 q70
                                                                                               have q523 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q388 _ q522)
                                                                                               let q524 := q520 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                               have q525 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payRight _ _ _ q524 _ q523)
                                                                                               have q526 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q510 _ q521) q525
                                                                                               have q527 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561657479168 q388 _ q217 q69
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561657479168 q69))
                                                                                               let q528 := q520 + (HeckeWeil.Money.scale 7098368 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                               have q529 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payRight _ _ _ q528 _ q527)
                                                                                               have q531 := HeckeWeil.Money.payLeaf 23579198 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q532 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q531
                                                                                               have q533 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q419 _ q532)
                                                                                               let q534 := HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 q69
                                                                                               let q535 := q534 + q217
                                                                                               let q536 := q528 + (q535 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                               let q537 := q419 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 23579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q509 + q536
                                                                                               have q538 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530954240000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 10000 q537
                                                                                                 (q510 + q536) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q536 _ q533)
                                                                                               have q539 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 1
                                                                                               have q540 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 23579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q539)
                                                                                               have q541 := HeckeWeil.Money.payLeft _ _ _ q536 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q540)
                                                                                               let q542 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600 1 + q123
                                                                                               let q543 := q542 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 23579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q509 + q536
                                                                                               have q544 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530954240000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400 6932 q537 q543 1 q541
                                                                                               have q545 := HeckeWeil.Money.payLeaf 7098368 16480830 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q545
                                                                                               have q547 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q542 _ q546)
                                                                                               let q548 := q542 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q549 := q548 + q509
                                                                                               let q550 := q549 + q536
                                                                                               have q551 := HeckeWeil.Money.payScale 1733 9510 q550 q543 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q536 _ q547)
                                                                                               have q552 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q163
                                                                                               have q553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q552
                                                                                               have q554 := HeckeWeil.Money.payRight _ _ _ q528 _ (HeckeWeil.Money.payRight _ _ _ q535 _ q553)
                                                                                               have q555 := HeckeWeil.Money.payScale 1733 4096 q550
                                                                                                 (q549 + (q528 + (q535 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123314958336 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q549 _ q554)
                                                                                               have q556 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q534 _ q522)
                                                                                               have q557 := HeckeWeil.Money.payRight _ _ _ q549 _ (HeckeWeil.Money.payRight _ _ _ q528 _ q556)
                                                                                               have q562 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q563 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q562
                                                                                               let q564 := q534 + q389 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                               have q565 := HeckeWeil.Money.payLeft _ _ _ q564 _ (HeckeWeil.Money.payRight _ _ _ q520 _ q563)
                                                                                               have q566 := HeckeWeil.Money.payRight _ _ _ q548 _
                                                                                                 (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262 q475 _ q508 _
                                                                                                 (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262 _ _ q403 _
                                                                                                 (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969672240946915769875063134533351064822201376315966 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078054259262 _)))
                                                                                               let q567 := q520 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                               have q568 := HeckeWeil.Money.payLeft _ _ _ (q567 + q564) _ q566
                                                                                               have q570 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561657479168 q69
                                                                                               have q571 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168 (Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q389 _ q570)
                                                                                               let q572 := HeckeWeil.Money.scale 6968982874540819731729911960202612970619084799999999999999999999999999999999999999999999999999999938861392000968370126322751569620884513279430575228
                                                                                                 (Real.log 1) + q403
                                                                                               have q573 := HeckeWeil.Money.payRight _ _ _ (q548 + (q572 + q508)) _ (HeckeWeil.Money.payRight _ _ _ q567 _ q571)
                                                                                               have q574 := HeckeWeil.Money.payRight _ _ _ q548 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 q508 _ q572 q67
                                                                                                 (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561657479168 q491 _ q383 q67
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561657479168 q67)))
                                                                                               let q575 := q567 + q391
                                                                                               let q577 := q394 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q578 := HeckeWeil.Money.payRight _ _ _ q577 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800 q384 _ q572 q67
                                                                                                 (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650380800 q382 _ q383 q67
                                                                                                 (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561657479168 241544946431584811901758748540622565561650380800 q67)))
                                                                                               have q579 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616574791680000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800 241544946431584811901758748540622565561650380800 1
                                                                                               have q580 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q579)
                                                                                               let q581 := q572 + (HeckeWeil.Money.scale 483089892863169623803517497081245131123307859968 q67 + q383)
                                                                                               have q582 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payLeft _ _ _ q581 _ q580)
                                                                                               have q583 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q575 _ q578) q582
                                                                                               have q584 := HeckeWeil.Money.payLeaf 7098368 30917753143242855923425119813199688391891248742400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q585 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q584
                                                                                               have q586 := HeckeWeil.Money.payLeft _ _ _ q581 _ (HeckeWeil.Money.payRight _ _ _ q542 _ q585)
                                                                                               let q587 := q548 + q581 + q575
                                                                                               have q588 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561650380800 128 q587
                                                                                                 (q542 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q581 + q575) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q575 _ q586)
                                                                                               have q589 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q583 (HeckeWeil.Money.payNeg _ _ _ _ q588)
                                                                                               let q590 := q572 + q384
                                                                                               have q591 := HeckeWeil.Money.payScale 709836800 340282366920938463463374607431768211456 (q577 + q590 + q575) q587 q68 q589
                                                                                               have q593 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639718836798 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log 1)
                                                                                               have q594 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q403 _ q593)
                                                                                               let q595 := q396 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 30917753143242855923425119813199688391891255840768
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q596 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payRight _ _ _ q595 _ q594)
                                                                                               have q597 := HeckeWeil.Money.payLeaf 30917753143242855923425119813199688391891255840768 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q598 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q597
                                                                                               have q599 := HeckeWeil.Money.payLeft _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q396 _ q598)
                                                                                               let q600 := q396 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               let q601 := q600 + q405
                                                                                               have q602 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430 1
                                                                                                 (q595 + q405 + q575) (q601 + q575) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q575 _ q599)
                                                                                               have q603 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309542399999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639711738430
                                                                                                 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                               have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q603
                                                                                               have q605 := HeckeWeil.Money.payLeft _ _ _ q391 _ (HeckeWeil.Money.payRight _ _ _ q520 _ q604)
                                                                                               have q606 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q602 (HeckeWeil.Money.payRight _ _ _ q601 _ q605)
                                                                                               have q607 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309542400000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530967579198 7098368
                                                                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                               have q608 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q607
                                                                                               have q609 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q396 _ q608)
                                                                                               let q610 := q524 + q391
                                                                                               have q611 := HeckeWeil.Money.payScale 7098368 1 (q600 + q385 + q610) (q397 + q610) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q610 _ q609)
                                                                                               have q612 := HeckeWeil.Money.payRight _ _ _ q397 _ (@HeckeWeil.Money.payLeft 7098368 q524 _ q391 q72
                                                                                                 (@HeckeWeil.Money.payLeft 7098368 q520 _ _ q72 (@HeckeWeil.Money.payRight 7098368 q512 q387 q386 q72 (HeckeWeil.Money.payLeaf 0 7098368 q72))))
                                                                                               have q618 := fun (q361 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) (q362 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q68 ≤ q6) (q363 : q69 ≤ q67)
                                                                                                 (q364 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q365 : q69 = Real.log (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + q70) (q366 : q72 = Real.log (HeckeWeil.Money.NormLemma.qp 9 0) + q73) (q367 : q74 = Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 99 0) + q67) (q368 : Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q70)
                                                                                                 (q369 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0))) (q370 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q371 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q372 : Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) (q373 : HeckeWeil.Money.scale 10000 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q374 : Real.log 1 = 0) (q375 : Real.log (Real.exp
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                 (q376 : HeckeWeil.Money.scale 1
                                                                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                                                 (q377 : q73 = q75) (q378 : q77 = q65) => have q401 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q398 (HeckeWeil.Money.payLeft _ _ _ q392 _ q400)
                                                                                                 (HeckeWeil.Money.flipEq _ _ q378) :); have q413 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q406 (HeckeWeil.Money.payNeg _ _ _ _ q412)
                                                                                                 (HeckeWeil.Money.weakenEq _ _ q377) :); have q428 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q423 q427 (@HeckeWeil.Money.flipEq _ _ q376) :);
                                                                                                 have q432 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q411 _ q426) (HeckeWeil.Money.payRight _ _ _ q421 _ q431)
                                                                                                 (@HeckeWeil.Money.flipEq _ _ q375) :); have q433 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q401 q413)
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q428 q432) :); have q437 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payZero 241544946431584811901758748540622565561664577536 _) q436 (HeckeWeil.Money.flipEq _ _ q374) :);
                                                                                                 have q455 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q443 _ q440) q454 (@HeckeWeil.Money.weakenEq _ _ q372) :);
                                                                                                 have q472 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q468 (HeckeWeil.Money.payLeft _ _ _ q462 _ q471) (@HeckeWeil.Money.flipEq _ _ q371) :);
                                                                                                 have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q486 (HeckeWeil.Money.payRight _ _ _ q481 _ q489) (@HeckeWeil.Money.flipEq _ _ q370) :);
                                                                                                 have q503 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q499 q502 (@HeckeWeil.Money.flipEq q74 _ q367) :);
                                                                                                 have q504 := (HeckeWeil.Money.stepLL _ _ _ q472 (HeckeWeil.Money.stepLL _ _ _ q490 q503) :); have q505 := (HeckeWeil.Money.stepLL _ _ _
                                                                                                 (HeckeWeil.Money.stepLL _ _ _ q437 q455) q504 :); have q517 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q511 q516
                                                                                                 (@HeckeWeil.Money.weakenEq q72 _ q366) :); have q530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q526 q529 (@HeckeWeil.Money.flipEq q69 _ q365) :);
                                                                                                 have q558 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q549 _
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q528 _
                                                                                                 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561657479168 _ _ q535 _ q430))) q557 q368 :);
                                                                                                 have q559 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q551 q555 q369) q558 :);
                                                                                                 have q560 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q538 q544 q373) q559 :);
                                                                                                 have q561 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q517 q530) q560 :); have q569 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (HeckeWeil.Money.payRight _ _ _ q549 _ q565) q568 q364 :); have q576 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q573
                                                                                                 (HeckeWeil.Money.payLeft _ _ _ q575 _ q574) q363 :); have q592 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q591
                                                                                                 (@HeckeWeil.Money.payLeft 709836800 _ _ q575 q6 (@HeckeWeil.Money.payLeft 709836800 q577 _ q590 q6
                                                                                                 (@HeckeWeil.Money.payLeft 709836800 q394 q396 _ q6 q380))) q362 :); have q617 := (fun (q379 : q77 ≤ q78) =>
                                                                                                 have q613 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 7098368 _ q601 _ q77
                                                                                                 (@HeckeWeil.Money.payRight 7098368 q385 q405 q600 q77 (HeckeWeil.Money.payLeft _ _ _ q384 _ q399)))
                                                                                                 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q611 q612) q379 :); have q614 := (HeckeWeil.Money.stepTL _ _ _
                                                                                                 (HeckeWeil.Money.payLt _ _ _ _ _ _ q596 q606 q361) q613 :); have q615 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q569 q576)
                                                                                                 (HeckeWeil.Money.stepLT _ _ _ q592 q614) :); have q616 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q433 q505)
                                                                                                 (HeckeWeil.Money.stepTT _ _ _ q561 q615) :); (HeckeWeil.Money.crash _ q616 :) :); (HeckeWeil.Money.refuteLe _ _ q617 :)
                                                                                               have q624 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payLeaf 2 2 t)
                                                                                               let q625 := HeckeWeil.Money.scale 0 q80
                                                                                               let q626 := q625 + (HeckeWeil.Money.scale 2 q76 + q83)
                                                                                               have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 t) _ (HeckeWeil.Money.payLeaf 2 2 q71)
                                                                                               have q628 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q626 _ q624) (HeckeWeil.Money.payLeft _ _ _ q626 _ q627)
                                                                                               have q630 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeaf 0 2 q76)
                                                                                               let q631 := HeckeWeil.Money.scale 4 q71
                                                                                               have q632 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 t + q631) _ (HeckeWeil.Money.payRight _ _ _ q625 _ q630)
                                                                                               have q634 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q76) _ (HeckeWeil.Money.payLeaf 2 2 q81)
                                                                                               let q635 := HeckeWeil.Money.scale 2 q80
                                                                                               let q636 := HeckeWeil.Money.scale 2 t + q631
                                                                                               have q637 := HeckeWeil.Money.payRight _ _ _ q636 _ (HeckeWeil.Money.payRight _ _ _ q635 _ q634)
                                                                                               let q639 := HeckeWeil.Money.scale 4 q81
                                                                                               have q640 := HeckeWeil.Money.payLeft _ _ _ q639 _ (HeckeWeil.Money.payLeaf 0 1 q76)
                                                                                               let q641 := HeckeWeil.Money.scale 2 t + q82
                                                                                               have q642 := HeckeWeil.Money.payRight _ _ _ q641 _ (HeckeWeil.Money.payRight _ _ _ q635 _ q640)
                                                                                               have q644 := HeckeWeil.Money.payScale 1 2 (q641 + (q635 + (HeckeWeil.Money.scale 1 q76 + q83)))
                                                                                                 (q641 + (q635 + (HeckeWeil.Money.scale 1 q76 + q639))) q81 (@HeckeWeil.Money.payRight 2 _ _ q641 q81 (@HeckeWeil.Money.payRight 2 _ _ q635 q81
                                                                                                 (@HeckeWeil.Money.payRight 2 q83 q639 _ q81 (HeckeWeil.Money.payLeaf 2 2 q81))))
                                                                                               have q645 := HeckeWeil.Money.payRight _ _ _ q641 _ (@HeckeWeil.Money.payRight 1 _ _ q635 q76 (@HeckeWeil.Money.payLeft 1 _ _ q83 q76
                                                                                                 (@HeckeWeil.Money.payLeaf 1 1 q76)))
                                                                                               have q649 := fun (q619 : q80 = q80) (q620 : q76 < q80) (q621 : t ≤ q81) (q622 : q82 < q76) => have q629 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payRight 2 _ _ _ q80 (@HeckeWeil.Money.payLeft 2 _ _ _ q80 (@HeckeWeil.Money.payLeaf 0 2 q80))) q628
                                                                                                 (HeckeWeil.Money.weakenEq _ _ q619) :); have q633 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q632 (@HeckeWeil.Money.payRight 2 _ _ _ q80
                                                                                                 (@HeckeWeil.Money.payLeft 2 q625 _ _ q80 (@HeckeWeil.Money.payLeaf 0 2 q80))) q620 :); have q638 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeft 2 _ _ _ t (@HeckeWeil.Money.payLeft 2 _ _ q631 t (HeckeWeil.Money.payLeaf 2 2 t))) q637 q621 :);
                                                                                                 have q643 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q71 (@HeckeWeil.Money.payLeft 2 _ q636 _ q71
                                                                                                 (@HeckeWeil.Money.payRight 2 q82 q631 _ q71 (HeckeWeil.Money.payLeaf 2 2 q71)))) q642 q622 :); have q648 := (fun (q623 : q83 < q76) =>
                                                                                                 have q646 := (HeckeWeil.Money.stepTT _ _ _ q643 (HeckeWeil.Money.payLt _ _ _ _ _ _ q644 q645 q623) :);
                                                                                                 have q647 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q629 q633) (HeckeWeil.Money.stepLT _ _ _ q638 q646) :);
                                                                                                 (HeckeWeil.Money.crash _ q647 :) :); (HeckeWeil.Money.refuteLt _ _ q648 :)
                                                                                               have q655 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                 (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                                                               have q659 := fun (q650 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                 (q651 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                 have q653 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q650 :); have q654 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                                                                                 (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q651 :);
                                                                                                 have q658 := (fun (q652 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                                                                 have q656 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q655 q652 :); have q657 := (HeckeWeil.Money.stepTT _ _ _ q653
                                                                                                 (HeckeWeil.Money.stepTL _ _ _ q654 q656) :); (HeckeWeil.Money.crash _ q657 :) :); (HeckeWeil.Money.refuteLe _ _ q658 :)
                                                                                               have q660 := HeckeWeil.Money.protectCut _ q659 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                               have q661 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 1) HeckeWeil.Money.DB.onePos q660
                                                                                               have q670 := fun (q662 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                 (q663 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                 have q665 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                                                                 (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q662 :); have q666 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                 (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                                                                                                 (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q663 :);
                                                                                                 have q669 := (fun (q664 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q667 := (HeckeWeil.Money.stepTL _ _ _ q666
                                                                                                 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _))
                                                                                                 (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q664) :); (HeckeWeil.Money.crash _
                                                                                                 (HeckeWeil.Money.stepTT _ _ _ q665 q667) :) :); (HeckeWeil.Money.refuteLe _ _ q669 :)
                                                                                               have q671 := HeckeWeil.Money.protectCut _ q670 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                               have q672 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
                                                                                               have q673 := HeckeWeil.Money.DB.logPosLe _ _ q672 (HeckeWeil.Money.weakenEq _ _ q47)
                                                                                               have q674 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
                                                                                               have q675 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
                                                                                               have q676 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
                                                                                               have q677 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                                               have q678 := HeckeWeil.Money.NormLemma.ticomm q6 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                                                               have q679 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                                                                               have q680 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                                                               have q681 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                                                               have q682 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                                                               have q683 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q681 q682
                                                                                               have q684 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q680 q683)
                                                                                               have q685 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q684) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                                               have q686 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q685
                                                                                               have q687 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                                               have q688 := HeckeWeil.Money.NormLemma.tr _ _ _ q679 (HeckeWeil.Money.NormLemma.tr _ _ _ q686 q687)
                                                                                               have q689 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q688
                                                                                               have q690 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q677 q678) q689
                                                                                               have q691 := HeckeWeil.Money.Translate.r_le _ (scope u) _ _ (HeckeWeil.Money.NormLemma.rr t) q690
                                                                                               have q692 := HeckeWeil.Money.Translate.yes _ _ q691 (And.right ht)
                                                                                               have q693 := HeckeWeil.Money.NormLemma.tr _ (10 * (q6 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (Param.L u))
                                                                                                 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q58 (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.co _ _ q52
                                                                                                 (HeckeWeil.Money.NormLemma.tr _ _ _ q677 q678)))
                                                                                               have q694 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q693
                                                                                               have q695 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                                               have q696 := HeckeWeil.Money.NormLemma.tr _ _ _ q695 (HeckeWeil.Money.NormLemma.rpnat q5 99)
                                                                                               have q697 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                                                 (Param.X u) 100) q696
                                                                                               have q698 := HeckeWeil.Money.Translate.r_le _ (Param.P u) _ _ q694 q697
                                                                                               have q700 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                                               have q703 := fun (q1 : ¬t + 10 / Param.L u ≤ Param.P u) => have q699 := (HeckeWeil.Money.refuteLe _ _
                                                                                                 (HeckeWeil.Money.Translate.no _ _ q698 q1) :); have q701 := (HeckeWeil.Money.protectCut _ q335 (HeckeWeil.Money.protectCut _ q360)
                                                                                                 (HeckeWeil.Money.protectCut _ q618) (HeckeWeil.Money.protectCut _ q649) q661 q49 q671 (HeckeWeil.Money.DB.evenPos _ 100 q672) q673
                                                                                                 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) (@HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _) q25) q674 q675
                                                                                                 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
                                                                                                 (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q676 q692 q699 (@Real.log_exp _) q700
                                                                                                 (HeckeWeil.Money.NormLemma.rr q80) (Real.log_inv q52) (HeckeWeil.Money.DB.mulScale 99 0 q6) (HeckeWeil.Money.DB.powLog q5 100) :);
                                                                                                 have q702 := (HeckeWeil.Money.protectCut _ q56 (HeckeWeil.Money.protectCut _ q62 q701) :); (HeckeWeil.Money.badPair _ _ q50 q702 :)
                                                                                               exact Classical.byContradiction q703)⟩
  refine ⟨x,h.gap_le,?_⟩
  have le : t ≤ t + 10/u.L := le_add_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                          let q3 := Real.log (Nat.cast (Param.r u))
                                                          let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                          let q5 := HeckeWeil.Money.scale 1 q4
                                                          let q6 : ℝ := Nat.cast u.t
                                                          let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6
                                                          let q8 := HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ q6))
                                                          let q9 := HeckeWeil.Money.scale (nat_lit 100) q7 + q8
                                                          let q10 := HeckeWeil.Money.scale 0 q3 + q5 + q9
                                                          let q11 := HeckeWeil.Money.scale 100 q3 + q5
                                                          have q12 := HeckeWeil.Money.payScale 1 100 q10 (q11 + q9) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                          let q13 := HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4
                                                          have q14 := HeckeWeil.Money.payScale 1 1 q10 (q13 + q9) q4 (@HeckeWeil.Money.payLeft 1 _ _ q9 q4 (@HeckeWeil.Money.payRight 1 q5 _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                                          have q15 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                          have q16 := HeckeWeil.Money.NormLemma.ticomm q6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q17 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have q18 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q16 q17)
                                                          have q19 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payLeaf 0 100 q7)
                                                          have q20 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ q6))
                                                          let q21 := HeckeWeil.Money.scale 0 q7
                                                          have q22 := HeckeWeil.Money.payRight _ _ _ q13 _ (HeckeWeil.Money.payRight _ _ _ q21 _ q20)
                                                          have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q13 _ q19) q22 q18
                                                          have q24 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q12 q14 q15) q23
                                                          have q25 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have q26 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                                          have q27 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q6)
                                                          have q28 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q27
                                                          have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q28
                                                          have q30 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q26 q29) (Param.r_eq u)
                                                          have q31 := HeckeWeil.Money.DB.logPosLe _ _ q25 (HeckeWeil.Money.flipEq _ _ q30)
                                                          have q32 := HeckeWeil.Money.payLe _ _ _ _ _ _ q22 (@HeckeWeil.Money.payLeft 100 q13 _ _ q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 100 q3))) q31
                                                          let q34 := q4⁻¹
                                                          have q38 := fun (q33 : q34 < 0) => have q37 := (fun (q35 : 0 ≤ q4) => have q36 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q4) q35 :);
                                                            (HeckeWeil.Money.absurdLe _ _ q36 q33 :) :); (HeckeWeil.Money.refuteLe _ _ q37 :)
                                                          have q43 := fun (q39 : HeckeWeil.Money.NormLemma.qp 9 0 * q34 < 0) => have q42 := (fun (q40 : 0 ≤ q34) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q34 _
                                                            (@HeckeWeil.Money.DB.scaleSame 9 0 q34) q40) q39 :); (HeckeWeil.Money.refuteLe _ _ q42 :)
                                                          have q44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                          have q45 := HeckeWeil.Money.NormLemma.ticomm q3 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                          have q46 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q44 q45)
                                                          have q47 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q46
                                                          have q48 := HeckeWeil.Money.NormLemma.tr _ (10 * (q3 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (Param.L u)) q47
                                                          have q49 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q48
                                                          have q52 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q3) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                          let q53 := q21 + q8
                                                          let q54 := q11 + q53
                                                          have q64 := fun (q56 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q57 : HeckeWeil.Money.scale 10000 (Real.log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q59 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                            (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q56 :); have q60 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                            (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) q57 :); have q63 := (fun (q58 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q61 := (HeckeWeil.Money.stepTL _ _ _ q60
                                                            (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q58) :);
                                                            (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q59 q61) :) :); (HeckeWeil.Money.refuteLe _ _ q63 :)
                                                          have q65 := HeckeWeil.Money.protectCut _ q64 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                          have q66 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                            (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                          have q67 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q66
                                                          have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ q67 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                          have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q68
                                                          have q70 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q69) (HeckeWeil.Money.NormLemma.rr q6)
                                                          have q71 := HeckeWeil.Money.Translate.yes _ _ q70 (Param.t_big u)
                                                          have q72 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q71
                                                          have q73 := HeckeWeil.Money.payLt 99 q54 q54 (q11 + q9) 0 q7 (HeckeWeil.Money.payZero 100 q54) (HeckeWeil.Money.payRight _ _ _ q11 _ q19) (HeckeWeil.Money.DB.mulPP _ _ q65 q72)
                                                          have q76 := fun (q1 : ¬0 ≤ 10 / Param.L u) => have q50 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q49 q1) :); have q51 := (HeckeWeil.Money.protectCut _ q38
                                                            (HeckeWeil.Money.protectCut _ q43 q50) :); have q55 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q52) (HeckeWeil.Money.payZero 1 q54) q51 :);
                                                            have q74 := (HeckeWeil.Money.stepLT _ _ _ q32 (HeckeWeil.Money.stepTT _ _ _ q55 q73) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q24 q74) :)
                                                          exact Classical.byContradiction q76))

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
   let q4 := Param.P u * (q2 * OfScientific.ofScientific 1 true 1 * (10 / Param.L u))
   let q6 : ℝ := Nat.cast (Param.r u)
   let q7 := Real.log q6
   let q8 := HeckeWeil.Money.NormLemma.qp 99 0 * q7
   have q12 := fun (q5 : q8 < 0) => have q11 := (fun (q9 : 0 ≤ q7) => have q10 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q7) q9 :); (HeckeWeil.Money.absurdLe _ _ q10 q5 :) :); (HeckeWeil.Money.refuteLe _ _ q11 :)
   let q14 := q8 ^ HeckeWeil.Money.NormLemma.qp 8 9
   have q18 := fun (q13 : q14 < 0) => have q17 := (fun (q15 : 0 ≤ q8) => have q16 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 8 9) q15 :); (HeckeWeil.Money.absurdLe _ _ q16 q13 :) :); (HeckeWeil.Money.refuteLe _ _ q17 :)
   let q20 := q14⁻¹
   have q24 := fun (q19 : q20 < 0) => have q23 := (fun (q21 : 0 ≤ q14) => have q22 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q14) q21 :); (HeckeWeil.Money.absurdLe _ _ q22 q19 :) :); (HeckeWeil.Money.refuteLe _ _ q23 :)
   let q26 := q2 * q6 ^ 100
   let q27 := q20 * q26
   have q32 := fun (q25 : q27 < 0) (q28 : 0 ≤ q26) => have q31 := (fun (q29 : 0 ≤ q20) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q29 q28) q25 :); (HeckeWeil.Money.refuteLe _ _ q31 :)
   let q34 := HeckeWeil.Money.scale 1 q8
   let q35 := HeckeWeil.Money.scale 100 q7
   let q36 : ℝ := Nat.cast u.t
   let q37 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q36)
   let q38 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q36
   let q46 := q8⁻¹
   let q47 := q46 * q26
   let q49 := Real.log q36
   let q60 := Real.log q46
   let q61 := Real.log q8
   let q63 := Real.log q20
   let q64 := Real.log q14
   let q67 := HeckeWeil.Money.scale 20480000 q63
   have q68 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q64)
   have q69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q68
   let q70 := Real.log q7
   let q71 := HeckeWeil.Money.scale 2048000 q70
   let q72 := HeckeWeil.Money.scale 20480000 q61
   let q73 := q71 + q72
   have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q73 _ q69)
   let q75 := Real.log q26
   let q76 := HeckeWeil.Money.scale 20480000 q75
   let q77 := Real.log q27
   let q78 := HeckeWeil.Money.scale 20480000 q77
   let q79 := q76 + q78
   let q80 := HeckeWeil.Money.scale 20480000 q60
   let q81 := Real.log q47
   let q82 := HeckeWeil.Money.scale 20480000 q81
   let q83 := q82 + HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q84 := Real.log q38
   let q85 := HeckeWeil.Money.scale 2048000 q84
   let q86 := HeckeWeil.Money.scale 2048000 q49
   let q87 := q85 + q86
   let q88 := q87 + (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q89 := q79 + (q80 + q83) + q88
   have q90 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q89 _ q74)
   let q91 := HeckeWeil.Money.scale 40960000 q64
   have q92 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q63)
   have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q92
   have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q73 _ q93)
   have q96 := HeckeWeil.Money.payLeft _ _ _ q88 _ (@HeckeWeil.Money.payRight 20480000 _ _ q79 q60 (@HeckeWeil.Money.payLeft 20480000 _ q80 q83 q60 (@HeckeWeil.Money.payLeaf 0 20480000 q60)))
   let q97 := HeckeWeil.Money.scale 40960000 q63
   let q98 := q91 + q97
   let q99 := HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q98
   have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + (q73 + q99)) _ q96
   have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 20480000 _ q73 q99 q61 (@HeckeWeil.Money.payRight 20480000 _ q72 q71 q61
     (@HeckeWeil.Money.payLeaf 0 20480000 q61)))
   let q102 := HeckeWeil.Money.scale 0 q60
   let q103 := q79 + (q102 + q83)
   let q104 := q103 + q88
   have q105 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q101)
   have q107 := HeckeWeil.Money.payLeaf 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q107
   have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q108
   let q110 := q71 + HeckeWeil.Money.scale 0 q61
   let q111 := q110 + q99
   have q112 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q109)
   let q113 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q111
   let q114 := q113 + q104
   have q115 := HeckeWeil.Money.payScale 2048000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q114
     (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q111 + q104) 1 q112
   have q116 := HeckeWeil.Money.payLeaf 2048000 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1) _ q116
   have q118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q117
   have q119 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q118)
   have q120 := HeckeWeil.Money.payScale 2048000 1 q114 (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 4096000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q111 + q104)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q119
   have q122 := HeckeWeil.Money.payLeaf 2048000 2048000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q122
   have q124 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q123)
   have q127 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log 1)
   have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q127
   have q129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q128
   have q130 := HeckeWeil.Money.payLeft _ _ _ (q103 + (q87 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q129)
   have q132 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q132
   have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q133
   have q135 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q134)
   let q136 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1)) + q111
   let q137 := q103 + (q87 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q138 := HeckeWeil.Money.payScale 2048000 2 (q136 + q137) (q136 + (q103 + (q87 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q136 _ q135)
   have q139 := HeckeWeil.Money.payLeaf 0 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q139
   have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q140
   have q142 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q141)
   have q143 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q138 (HeckeWeil.Money.payRight _ _ _ q136 _ q142)
   have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 2048000 q99 _ q110 _ (@HeckeWeil.Money.payLeft 2048000 _ _ q98 _ (@HeckeWeil.Money.payLeaf 2048000 2048000 _)))
   have q146 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q147 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q146
   have q148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q147
   let q149 := q110 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q98)
   have q150 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q149 _ q148)
   let q151 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q149
   have q152 := HeckeWeil.Money.payScale 2048000 2 (q151 + q137) (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q149 + q137) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q150
   have q153 := HeckeWeil.Money.payLeaf 6144000 2048000 (Real.log 1)
   have q154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q153
   have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q154
   have q156 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q149 _ q155)
   have q157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q139
   have q158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q157
   have q159 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q158)
   have q161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 20480000 q81)
   have q162 := HeckeWeil.Money.payRight _ _ _ q79 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q161)
   let q163 := q87 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q164 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q162)
   let q165 := HeckeWeil.Money.scale 0 q81
   let q166 := q165 + HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q167 := HeckeWeil.Money.payLeft _ _ _ q166 _ (HeckeWeil.Money.payLeaf 0 20480000 q60)
   have q168 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q79 _ q167)
   let q169 := q80 + q166
   have q170 := HeckeWeil.Money.payLeft _ _ _ q169 _ (@HeckeWeil.Money.payLeft 20480000 q76 _ q78 q75 (@HeckeWeil.Money.payLeaf 20480000 20480000 q75))
   have q171 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q170)
   have q172 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q151 _ q168) q171
   have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 20480000 _ q91 q97 q64 (HeckeWeil.Money.payLeaf 20480000 20480000 q64))
   have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q110 _ q174)
   let q176 := HeckeWeil.Money.scale 40960000 q75 + q78 + q169 + q163
   let q177 := HeckeWeil.Money.scale 20480000 q64
   let q178 := q177 + q97
   let q179 := HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q178
   let q180 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + (q110 + q179) + q176
   have q181 := HeckeWeil.Money.payScale 2048000 10 q180 (q151 + q176) q64 (HeckeWeil.Money.payLeft _ _ _ q176 _ q175)
   have q182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 18432000 q110 _ q179 q61 (@HeckeWeil.Money.payRight 18432000 _ _ q71 q61
     (@HeckeWeil.Money.payLeaf 0 18432000 q61)))
   let q183 := HeckeWeil.Money.scale 18432000 q61
   let q184 := q71 + q183
   have q185 := HeckeWeil.Money.payScale 2048000 9 q180 (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + (q184 + q179) + q176) q61 (HeckeWeil.Money.payLeft _ _ _ q176 _ q182)
   have q190 := fun (q186 : 0 ≤ q46) => have q189 := (fun (q187 : q8 < 0) => have q188 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q8) q187 :); (HeckeWeil.Money.absurdLt _ _ q188 q186 :) :);
     (HeckeWeil.Money.refuteLt _ _ q189 :)
   have q196 := fun (q191 : 0 ≤ q47) (q192 : 0 < q26) => have q195 := (fun (q193 : q46 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q193 q192) q191 :); (HeckeWeil.Money.refuteLt _ _ q195 :)
   have q202 := HeckeWeil.Money.payLeaf 2048000 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q203 := HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q178
   let q204 := HeckeWeil.Money.scale 0 q70
   let q205 := q204 + q183
   have q206 := HeckeWeil.Money.payRight 2048000 q203 q179 q205 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) (HeckeWeil.Money.payLeft _ _ _ q178 _ q202)
   have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ q206
   have q208 := HeckeWeil.Money.payLeft _ _ _ q183 _ (HeckeWeil.Money.payLeaf 0 2048000 q70)
   have q209 := HeckeWeil.Money.payLeft 2048000 q205 q184 q179 q70 q208
   have q210 := HeckeWeil.Money.payRight 2048000 (q205 + q179) (q184 + q179)
     (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) q70 q209
   have q211 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q176 _ q207) (HeckeWeil.Money.payLeft _ _ _ q176 _ q210)
   have q212 := HeckeWeil.Money.payRight _ _ _ q204 _ (HeckeWeil.Money.payLeaf 18432000 2048000 q61)
   let q213 := q204 + q72
   have q214 := HeckeWeil.Money.payLeft 2048000 q205 q213 q203 q61 q212
   have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ q214
   have q220 := fun (q216 : 0 < q46) => have q219 := (fun (q217 : q8 ≤ 0) => have q218 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q8) q217 :); (HeckeWeil.Money.absurdLe _ _ q218 q216 :) :);
     (HeckeWeil.Money.refuteLe _ _ q219 :)
   have q226 := fun (q221 : 0 < q47) (q222 : 0 ≤ q26) => have q225 := (fun (q223 : q46 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q223 q222) q221 :); (HeckeWeil.Money.refuteLe _ _ q225 :)
   have q230 := HeckeWeil.Money.payRight _ _ _ q177 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q63)
   have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q230
   have q232 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q213 _ q231)
   have q233 := HeckeWeil.Money.payLeft _ _ _ (q79 + q169 + q163) _ q232
   have q234 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q233 (@HeckeWeil.Money.payRight 20480000 _ q176 _ q75 (HeckeWeil.Money.payLeft _ _ _ q163 _ q170))
   have q235 := HeckeWeil.Money.payLeft _ _ _ q163 _ (@HeckeWeil.Money.payLeft 20480000 q79 _ q169 q77 (@HeckeWeil.Money.payRight 20480000 q78 _ q76 q77 (@HeckeWeil.Money.payLeaf 20480000 20480000 q77)))
   let q236 := HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q177 + q67)
   let q237 := q213 + q236
   let q238 := HeckeWeil.Money.scale 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q237
   have q243 := HeckeWeil.Money.payLeaf 0 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q244 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q243)
   let q245 := q76 + HeckeWeil.Money.scale 40960000 q77
   let q246 := HeckeWeil.Money.scale 0 q49
   have q247 := HeckeWeil.Money.payLeft _ _ _ (q85 + q246 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q245 _ q244)
   have q248 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payLeaf 0 2048000 q49)
   have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q248
   have q250 := HeckeWeil.Money.payRight _ _ _ (q245 + q169) _ q249
   have q251 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q238 _ q247) (HeckeWeil.Money.payRight _ _ _ q238 _ q250)
   let q252 := HeckeWeil.Money.scale 4096000 q84
   have q253 := HeckeWeil.Money.payLeft 2048000 q85 q252 q246 q84 (HeckeWeil.Money.payLeaf 2048000 2048000 q84)
   have q254 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q253
   let q255 := q80 + (q165 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q256 := q245 + q255
   have q257 := HeckeWeil.Money.payRight _ _ _ q238 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q254)
   have q260 := HeckeWeil.Money.payLeaf 0 141946880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1
   have q261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q260
   have q262 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q261
   let q263 := q252 + q246
   let q264 := q256 + (q263 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q265 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q262)
   let q266 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q237 + q264
   have q267 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006592332 6931 q266 (q238 + q264) 1 q265
   have q268 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q269 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q268
   have q270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q269
   have q271 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q270)
   let q272 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131846640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q237 + q264
   have q273 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006592332 10000 q266 q272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q271
   have q274 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065913810000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q274
   have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q275
   have q277 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q276)
   let q278 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q237 + q264
   have q279 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006591381 10000 q278 q272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q277
   have q280 := HeckeWeil.Money.payLeaf 0 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1
   have q281 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q280
   have q282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q281
   have q283 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q282)
   let q284 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065932830000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q237 + q264
   have q285 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006591381 6932 q278 q284 1 q283
   have q289 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 9510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q290 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ q289
   have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q290
   have q292 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q291)
   let q293 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)) + q237
   let q294 := q293 + q264
   have q295 := HeckeWeil.Money.payScale 1000 9510 q294 q284 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q292
   have q296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q132
   have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q296
   have q298 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payRight _ _ _ q263 _ q297)
   have q299 := HeckeWeil.Money.payScale 1000 4096 q294 (q293 + (q256 + (q263 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q293 _ q298)
   have q300 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payLeaf 0 2048000 q49)
   have q301 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q300
   have q302 := HeckeWeil.Money.payRight _ _ _ q293 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q301)
   have q305 := HeckeWeil.Money.payLeft _ _ _ q255 _ (@HeckeWeil.Money.payRight 20480000 q78 _ q76 q77 (@HeckeWeil.Money.payLeaf 20480000 20480000 q77))
   let q306 := q252 + q86
   let q307 := q306 + (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q308 := HeckeWeil.Money.payLeft 20480000 (q79 + q255) q256 q307 q77 q305
   have q309 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 20480000 q81)
   have q310 := HeckeWeil.Money.payRight _ _ _ q79 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q309)
   have q311 := HeckeWeil.Money.payRight _ _ _ q293 _ (HeckeWeil.Money.payLeft _ _ _ q307 _ q310)
   have q314 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payLeaf 2048000 2048000 q84)
   have q315 := HeckeWeil.Money.payLeft 2048000 q87 q306 (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) q84 q314
   let q316 := q79 + (q80 + (q82 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q317 := HeckeWeil.Money.payRight _ _ _ q293 _ (HeckeWeil.Money.payRight _ _ _ q316 _ q315)
   have q318 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeaf 0 2048000 q70)
   have q319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q318)
   let q320 := q316 + q88
   have q322 := HeckeWeil.Money.payLeaf 4096000 2048000 (Real.log 1)
   have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q322
   have q324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q323
   let q325 := q73 + q236
   have q326 := HeckeWeil.Money.payLeft _ _ _ q320 _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q324)
   have q327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log 1)) _ q146
   have q328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q327
   have q329 := HeckeWeil.Money.payLeft _ _ _ q320 _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q328)
   let q330 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065927416000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q325
   have q331 := HeckeWeil.Money.payScale 2048000 2 (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045691453092 1 + HeckeWeil.Money.scale 2048000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065923320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) + q325 + q320) (q330 + q320) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q329
   have q332 := HeckeWeil.Money.payLeft _ _ _ q88 _ (@HeckeWeil.Money.payRight 2048000 _ _ q79 _ (@HeckeWeil.Money.payRight 2048000 _ q83 q80 _ (@HeckeWeil.Money.payRight 2048000 _ _ q82 _ q243)))
   have q333 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q331 (HeckeWeil.Money.payRight _ _ _ q330 _ q332)
   have q338 := fun (q33 : q34 = q35 → q37 = q38 → 0 < q8 → q7 ≤ q37 → 0 < q38) (q39 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q40 : q38 ≤ q7) (q41 : 0 < q26) (q42 : 0 ≤ q26) (q43 : q7 ≤ q37) (q44 : q37 = q38) (q45 : q27 ≤ q47) (q48 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q49) (q50 : HeckeWeil.Money.scale 9510 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q51 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q52 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q53 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q54 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q55 : Real.log 1 = 0) (q56 : q27 < q47) (q57 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q58 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q59 : q60 = -q61) (q62 : q63 = -q64) (q65 : q34 = q35) => have q95 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q90 (HeckeWeil.Money.payLeft _ _ _ q89 _ q94) (@HeckeWeil.Money.flipEq q63 _ q62) :);
     have q106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q105 (@HeckeWeil.Money.weakenEq q60 _ q59) :); have q121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q120 (@HeckeWeil.Money.flipEq _ _ q58) :);
     have q125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q119 (HeckeWeil.Money.payRight _ _ _ q113 _ q124) (@HeckeWeil.Money.flipEq _ _ q57) :); have q126 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q95 q106)
     (HeckeWeil.Money.stepLL _ _ _ q121 q125) :); have q131 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4096000 _) q130 (HeckeWeil.Money.flipEq _ _ q55) :); have q145 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q143
     (HeckeWeil.Money.payLeft _ _ _ q137 _ q144) (@HeckeWeil.Money.flipEq _ _ q52) :); have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q152 q156) (HeckeWeil.Money.payRight _ _ _ q151 _ q159)
     (@HeckeWeil.Money.flipEq _ _ q51) :); have q286 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q267 q273 q54) (HeckeWeil.Money.payLt _ _ _ _ _ _ q279 q285 q53) :); have q303 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 2048000 _ _ q293 _ (@HeckeWeil.Money.payRight 2048000 _ _ q256 _ (@HeckeWeil.Money.payRight 2048000 _ _ q263 _ q123))) q302 q48 :); have q304 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q295 q299 q50) q303 :); have q337 := (fun (q66 : 0 ≤ q27) => have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q164 q172 (@HeckeWeil.Money.weakenEq q81 _ (@HeckeWeil.Money.DB.mulLogP q46 q26
     (@HeckeWeil.Money.stepLT _ q27 q47 q66 q56))) :); have q197 := (HeckeWeil.Money.protectCut _ q196 (HeckeWeil.Money.stepLL _ _ _ q66 q45) q41 :); have q198 := (HeckeWeil.Money.DB.rpQ _ 8 9 (HeckeWeil.Money.protectCut _ q190 q197) :);
     have q199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q181 q185 (HeckeWeil.Money.weakenEq _ _ q198) :); have q200 := (HeckeWeil.Money.stepLL _ _ _ q160 (HeckeWeil.Money.stepLL _ _ _ q173 q199) :); have q201 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q131 q145) q200 :); have q227 := (HeckeWeil.Money.protectCut _ q226 (HeckeWeil.Money.stepLT _ _ _ q66 q56) q42 :); have q228 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q220 q227) :);
     have q229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q211 (HeckeWeil.Money.payLeft _ _ _ q176 _ q215) (HeckeWeil.Money.flipEq _ _ q228) :); have q239 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9)
     (HeckeWeil.Money.protectCut _ q220 q227) :); have q240 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q14) q239 :); have q241 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q240 q41) :);
     have q242 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234 (HeckeWeil.Money.payRight _ _ _ q238 _ q235) (HeckeWeil.Money.flipEq _ _ q241) :); have q258 := (q33 q65 q44 (HeckeWeil.Money.protectCut _ q220 q227) q43 :);
     have q259 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q258) :); have q287 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q251 q257 q259) q286 :); have q288 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q229 q242) q287 :); have q312 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q240 q41) q56 :); have q313 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q293 _ q308) q311 q312 :); have q321 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q317 (HeckeWeil.Money.payLeft _ _ _ q320 _ q319) (@HeckeWeil.Money.Bridge.cmpLe _ q38 q84
     (@HeckeWeil.Money.Bridge.right q38) _ q7 q70 (@HeckeWeil.Money.Bridge.right q7) q258 q40) :); have q334 := (HeckeWeil.Money.stepLL _ _ _ q321 (HeckeWeil.Money.payLe _ _ _ _ _ _ q326 q333 q39) :);
     have q335 := (HeckeWeil.Money.stepLT _ _ _ q304 (HeckeWeil.Money.stepTL _ _ _ q313 q334) :); have q336 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q126 q201) (HeckeWeil.Money.stepTT _ _ _ q288 q335) :);
     (HeckeWeil.Money.crash _ q336 :) :); (HeckeWeil.Money.refuteLe _ _ q337 :)
   let q344 := HeckeWeil.Money.scale 0 q8
   let q345 := HeckeWeil.Money.scale 100 q38
   let q346 := q345 + HeckeWeil.Money.scale 100 q37
   let q347 := q35 + q344 + q346
   have q348 := HeckeWeil.Money.payScale 1 1 q347 (q35 + q34 + q346) q8 (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (@HeckeWeil.Money.payRight 1 _ q34 q35 q8 (@HeckeWeil.Money.payLeaf 0 1 q8)))
   let q349 := HeckeWeil.Money.scale 200 q7 + q344
   have q350 := HeckeWeil.Money.payScale 1 100 q347 (q349 + q346) q7 (@HeckeWeil.Money.payLeft 100 _ _ q346 q7 (@HeckeWeil.Money.payLeft 100 q35 _ q344 q7 (@HeckeWeil.Money.payLeaf 100 100 q7)))
   have q352 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payLeaf 0 100 q37)
   let q353 := HeckeWeil.Money.scale 0 q37
   have q354 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payLeaf 100 100 q38)
   let q356 := HeckeWeil.Money.scale 200 q38 + q353
   have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q7) _ (HeckeWeil.Money.payLeaf 0 1 q8)
   have q363 := fun (q339 : q34 = q35) (q340 : q37 = q38) (q341 : 0 < q8) (q342 : q7 ≤ q37) => have q351 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q348 q350 (HeckeWeil.Money.weakenEq _ _ q339) :); have q355 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q349 _ q352) (HeckeWeil.Money.payRight _ _ _ q349 _ q354) (HeckeWeil.Money.weakenEq _ _ q340) :); have q358 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q349 + q356))
     (HeckeWeil.Money.payLeft _ _ _ q356 _ q357) q341 :); have q359 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q7 (@HeckeWeil.Money.payLeft 100 q35 _ q34 q7 (@HeckeWeil.Money.payLeaf 100 100 q7)))
     (@HeckeWeil.Money.payRight 100 _ q346 _ q37 q352) q342 :); have q362 := (fun (q343 : q38 ≤ 0) => have q360 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q38 _ (@HeckeWeil.Money.payRight 100 _ q356 _ q38 q354)
     (@HeckeWeil.Money.payZero 100 _) q343) q359 :); have q361 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q351 q355) (HeckeWeil.Money.stepTL _ _ _ q358 q360) :); (HeckeWeil.Money.crash _ q361 :) :);
     (HeckeWeil.Money.refuteLe _ _ q362 :)
   have q364 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q370 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q374 := fun (q365 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q366 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q368 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q365 :); have q369 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q366 :); have q373 := (fun (q367 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q371 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q370 q367 :); have q372 := (HeckeWeil.Money.stepTT _ _ _ q368 (HeckeWeil.Money.stepTT _ _ _ q369 q371) :);
     (HeckeWeil.Money.crash _ q372 :) :); (HeckeWeil.Money.refuteLt _ _ q373 :)
   have q375 := HeckeWeil.Money.protectCut _ q374 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q376 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q364 2) HeckeWeil.Money.DB.onePos q375
   have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q37) _ (HeckeWeil.Money.payLeaf 0 1 q38)
   have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q380
   have q382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q38) _ (HeckeWeil.Money.payLeaf 1 1 q37)
   have q383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q382
   have q388 := fun (q377 : q37 = q38) (q378 : q37 ≤ q7) => have q384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q383 (HeckeWeil.Money.flipEq _ _ q377) :); have q387 := (fun (q379 : q7 < q38) => have q385 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q37 q7 q383 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q378) (@HeckeWeil.Money.payLt 0 _ _ _ q7 q38 (@HeckeWeil.Money.payLeft 1 _ _ _ q7
     (@HeckeWeil.Money.payLeaf 1 1 q7)) q381 q379) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q384 q385) :) :); (HeckeWeil.Money.refuteLt _ _ q387 :)
   have q389 := HeckeWeil.Money.NormLemma.ticomm q36 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q390 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q391 := HeckeWeil.Money.DB.rpPos _ q36 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q392 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q36)
   have q393 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q392
   have q394 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q393
   have q395 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q394
   have q396 := HeckeWeil.Money.Translate.yes _ _ q395 (Param.r_eq u)
   have q397 := HeckeWeil.Money.DB.logPosLe _ _ q391 (HeckeWeil.Money.flipEq _ _ q396)
   have q398 := HeckeWeil.Money.protectCut _ q388 (HeckeWeil.Money.DB.rpLog _ _ _ q389 q390) q397
   have q399 := HeckeWeil.Money.stepTL _ _ _ q391 (HeckeWeil.Money.flipEq _ _ q396)
   have q400 := HeckeWeil.Money.DB.mulPP _ _ (scale_pos c.q) (HeckeWeil.Money.DB.evenPos _ 100 q399)
   have q401 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos c.q)) (HeckeWeil.Money.DB.evenNN q6 50)
   have q402 := HeckeWeil.Money.DB.logPosLe _ _ q399 (HeckeWeil.Money.weakenEq _ _ q396)
   have q403 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q404 := HeckeWeil.Money.NormLemma.tr _ _ _ q403 (HeckeWeil.Money.NormLemma.rpnat q6 99)
   have q405 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q404
   have q406 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
   have q407 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q408 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q409 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q410 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q408 q409
   have q411 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q407 q410)
   have q412 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q411) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q413 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q412
   have q414 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q415 := HeckeWeil.Money.NormLemma.tr _ _ _ q406 (HeckeWeil.Money.NormLemma.tr _ _ _ q413 q414)
   have q416 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q415
   have q417 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q416
   have q418 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
   have q419 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q420 := HeckeWeil.Money.NormLemma.ticomm q7 (HeckeWeil.Money.NormLemma.qp 99 0)
   have q421 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q419 q420)
   have q422 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q421
   have q423 := HeckeWeil.Money.NormLemma.tr _ (10 * (q7 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 10 (Param.L u)) q422
   have q424 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q417 q418) q423
   let q425 := q46 * q2
   have q426 := HeckeWeil.Money.NormLemma.tiass' (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.NormLemma.qp 9 0) q425
   have q427 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul (HeckeWeil.Money.NormLemma.qp 0 9 * HeckeWeil.Money.NormLemma.qp 9 0) 1 q425 q425 (HeckeWeil.Money.NormLemma.qp_mul 0 9 9 0 0 0 rfl) (HeckeWeil.Money.NormLemma.rr q425)
   have q428 := HeckeWeil.Money.NormLemma.tr (HeckeWeil.Money.NormLemma.qp 0 9 * HeckeWeil.Money.NormLemma.qp 9 0 * q425) (1 * q425) q425 q427 (HeckeWeil.Money.NormLemma.ti1' q425)
   have q429 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q2 _)
     (@HeckeWeil.Money.NormLemma.tiass _ q46 q2))) (HeckeWeil.Money.NormLemma.tr _ _ _ q426 q428)
   have q430 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q2 _) q429
   have q431 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q405 (HeckeWeil.Money.NormLemma.tr _ _ _ q424 q430)
   have q432 := HeckeWeil.Money.NormLemma.tr _ _ _ q431 (@HeckeWeil.Money.NormLemma.tr _ _ q47 (@HeckeWeil.Money.NormLemma.ticomm _ q425) (@HeckeWeil.Money.NormLemma.tiass q46 q2 _))
   have q433 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q405
   have q434 := HeckeWeil.Money.Translate.rdiv (Nat.cast 9) (10 ^ 1)
   have q435 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q412
   have q436 := HeckeWeil.Money.NormLemma.tr _ _ _ q435 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
   have q437 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q434 q436)
   have q438 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q419 q420) q437
   have q439 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q433 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q438)
   have q440 := HeckeWeil.Money.NormLemma.tr _ _ _ q439 (HeckeWeil.Money.NormLemma.ticomm q26 q20)
   have q441 := HeckeWeil.Money.Translate.rdiv (q2 * Param.P u) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) (OfScientific.ofScientific 9 true 1))
   have q442 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ (q2 * Param.X u ^ 100) (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q7 * 100) (OfScientific.ofScientific 9 true 1)))) _ q441 q440
   have q443 := HeckeWeil.Money.Translate.r_le q4 _ _ _ q432 q442
   have q445 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q446 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q445
   have q447 := HeckeWeil.Money.NormLemma.tr _ _ _ q446 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q448 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q447
   have q449 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q448) (HeckeWeil.Money.NormLemma.rr q36)
   have q450 := HeckeWeil.Money.Translate.yes _ _ q449 (Param.t_big u)
   have q451 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q450
   have q452 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q453 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q457 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q364 2) HeckeWeil.Money.DB.onePos q375) (@HeckeWeil.Money.stepTL _ _ q36
     (@Real.exp_pos _) q450)
   have q458 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q38) _ _ _ (HeckeWeil.Money.Bridge.right q7) q457 q398
   have q460 := fun (q1 : @Not (@LE.le ℝ _ q4 (@HDiv.hDiv ℝ ℝ ℝ _ (q2 * Param.P u) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) (OfScientific.ofScientific 9 true 1))))) => have q444 := (HeckeWeil.Money.refuteLe _ _
     (HeckeWeil.Money.Translate.no _ _ q443 q1) :); have q454 := (HeckeWeil.Money.protectCut _ q338 (HeckeWeil.Money.protectCut _ q363) q376 q398 q400 q401 q402 (HeckeWeil.Money.DB.rpLog _ _ _ q389 q390)
     (HeckeWeil.Money.relax _ _ q444) q451 q452 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q444
     (@Real.log_exp _) q453 (Real.log_inv q8) (Real.log_inv q14) (HeckeWeil.Money.DB.mulScale 99 0 q7) :); have q455 := (HeckeWeil.Money.protectCut _ q24 (HeckeWeil.Money.protectCut _ q32 q454 q401) :);
     have q456 := (HeckeWeil.Money.protectCut _ q12 (HeckeWeil.Money.protectCut _ q18 q455) :); (HeckeWeil.Money.badPair _ _ q456 (HeckeWeil.Money.relax _ _ q458) :)
   exact Classical.byContradiction q460)

lemma leakage (a) :
    Leakage u (scale c.q * u.P) ((c.day w).iris (m.fst w)) ((c.day w).iris (m.snd w))
      (c.wind w a) (m.col c.dive_nn w) where
  nonneg := by (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := scale c.q
                let q4 : ℝ := Nat.cast (Param.r u)
                have q9 := fun (q3 : q4 ^ 100 * q2 < 0) (q5 : 0 ≤ q4 ^ 100) => have q8 := (fun (q6 : 0 ≤ q2) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q5 q6) q3 :); (HeckeWeil.Money.refuteLe _ _ q8 :)
                have q10 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ q10 (HeckeWeil.Money.NormLemma.rpnat q4 99)
                have q12 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q11
                have q13 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q12
                have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ q13 (HeckeWeil.Money.NormLemma.ticomm q2 (q4 ^ 100))
                have q15 := HeckeWeil.Money.Translate.r_le _ (q2 * Param.P u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q14
                have q19 := fun (q1 : ¬0 ≤ q2 * Param.P u) => have q16 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q15 q1) :); have q17 := (HeckeWeil.Money.protectCut _ q9 q16 (HeckeWeil.Money.DB.evenNN q4 50) :);
                  (HeckeWeil.Money.badPair _ _ q17 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :)
                exact Classical.byContradiction q19)
  auto := (c.wind w a).embed
  tail_f := ((m.destination w).forward.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := Real.log (Nat.cast (Param.r u))
                                                       let q3 := HeckeWeil.Money.scale 0 q2
                                                       let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                                       let q5 := HeckeWeil.Money.scale 1 q4
                                                       let q6 := q3 + q5
                                                       let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t
                                                       let q8 := Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))
                                                       let q9 := HeckeWeil.Money.scale (nat_lit 100) q8
                                                       let q10 := HeckeWeil.Money.scale (nat_lit 100) q7 + q9
                                                       let q11 := q6 + q10
                                                       let q12 := HeckeWeil.Money.scale 100 q2 + q5
                                                       have q13 := HeckeWeil.Money.payScale 1 100 q11 (q12 + q10) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                       let q14 := q3 + HeckeWeil.Money.scale 2 q4
                                                       have q15 := HeckeWeil.Money.payScale 1 1 q11 (q14 + q10) q4 (@HeckeWeil.Money.payLeft 1 q6 _ q10 q4 (@HeckeWeil.Money.payRight 1 q5 _ q3 q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                                       have q16 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                                                       have q17 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q18 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q19 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q17 q18)
                                                       have q20 := HeckeWeil.Money.payLeft _ _ _ q9 _ (HeckeWeil.Money.payLeaf 0 100 q7)
                                                       let q21 := HeckeWeil.Money.scale 0 q7
                                                       have q22 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payLeaf 100 100 q8)
                                                       have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q14 _ q20) (HeckeWeil.Money.payRight _ _ _ q14 _ q22) q19
                                                       have q24 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q13 q15 q16) q23
                                                       have q29 := fun (q25 : q4 ^ HeckeWeil.Money.NormLemma.qp 0 1 < 0) => have q28 := (fun (q26 : 0 ≤ q4) => have q27 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 1) q26 :);
                                                         (HeckeWeil.Money.absurdLe _ _ q27 q25 :) :); (HeckeWeil.Money.refuteLe _ _ q28 :)
                                                       have q30 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                       have q31 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                       have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have q33 := HeckeWeil.Money.Translate.rdiv (Nat.cast 5) (10 ^ 1)
                                                       have q34 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                       have q35 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                       have q36 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                       have q37 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q35 q36
                                                       have q38 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q34 q37)
                                                       have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q38) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                       have q40 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) q39
                                                       have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ q40 (HeckeWeil.Money.NormLemma.qp_mul 4 0 0 9 0 1 rfl)
                                                       have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 5 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q33 q41)
                                                       have q43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31) q42
                                                       have q44 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) (OfScientific.ofScientific 5 true 1)) _ _ (HeckeWeil.Money.NormLemma.rr 0) q43
                                                       have q46 := HeckeWeil.Money.payRight _ _ _ q3 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                       let q47 := q21 + HeckeWeil.Money.scale (nat_lit 200) q8
                                                       have q49 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q50 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                                       have q51 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                       have q52 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q51
                                                       have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q52
                                                       have q54 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q50 q53) (Param.r_eq u)
                                                       have q55 := HeckeWeil.Money.DB.logPosLe _ _ q49 (HeckeWeil.Money.flipEq _ _ q54)
                                                       have q56 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ q47 q6 q8 q22) (@HeckeWeil.Money.payLeft 100 q6 q12 _ q2 (@HeckeWeil.Money.payLeft 100 q3 _ q5 q2
                                                         (@HeckeWeil.Money.payLeaf 0 100 q2))) q55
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
                                                         (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have q68 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q67
                                                       have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q68 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q69
                                                       have q71 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q70) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                       have q72 := HeckeWeil.Money.Translate.yes _ _ q71 (Param.t_big u)
                                                       have q73 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q72
                                                       have q74 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 (q12 + (q21 + q9))) (HeckeWeil.Money.payRight _ _ _ q12 _ q20) (HeckeWeil.Money.DB.mulPP _ _ q66 q73)
                                                       have q77 := fun (q1 : @Not (@LE.le ℝ _ 0 (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) (OfScientific.ofScientific 5 true 1)))) => have q45 := (HeckeWeil.Money.refuteLe _ _
                                                         (HeckeWeil.Money.Translate.no _ _ q44 q1) :); have q48 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q46) (HeckeWeil.Money.payZero 1 (q6 + q47))
                                                         (HeckeWeil.Money.protectCut _ q29 q45) :); have q75 := (HeckeWeil.Money.stepTT _ _ _ q48 (HeckeWeil.Money.stepLT _ _ _ q56 q74) :);
                                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q24 q75) :)
                                                       exact Classical.byContradiction q77)))
  tail_n := ((m.destination w).back.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := Real.log (Nat.cast (Param.r u))
                                                       let q3 := HeckeWeil.Money.scale 0 q2
                                                       let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                                       let q5 := HeckeWeil.Money.scale 1 q4
                                                       let q6 := q3 + q5
                                                       let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t
                                                       let q8 := Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))
                                                       let q9 := HeckeWeil.Money.scale (nat_lit 100) q8
                                                       let q10 := HeckeWeil.Money.scale (nat_lit 100) q7 + q9
                                                       let q11 := q6 + q10
                                                       let q12 := HeckeWeil.Money.scale 100 q2 + q5
                                                       have q13 := HeckeWeil.Money.payScale 1 100 q11 (q12 + q10) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                       let q14 := q3 + HeckeWeil.Money.scale 2 q4
                                                       have q15 := HeckeWeil.Money.payScale 1 1 q11 (q14 + q10) q4 (@HeckeWeil.Money.payLeft 1 q6 _ q10 q4 (@HeckeWeil.Money.payRight 1 q5 _ q3 q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                                       have q16 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                                                       have q17 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q18 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q19 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q17 q18)
                                                       have q20 := HeckeWeil.Money.payLeft _ _ _ q9 _ (HeckeWeil.Money.payLeaf 0 100 q7)
                                                       let q21 := HeckeWeil.Money.scale 0 q7
                                                       have q22 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payLeaf 100 100 q8)
                                                       have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q14 _ q20) (HeckeWeil.Money.payRight _ _ _ q14 _ q22) q19
                                                       have q24 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q13 q15 q16) q23
                                                       have q29 := fun (q25 : q4 ^ HeckeWeil.Money.NormLemma.qp 0 1 < 0) => have q28 := (fun (q26 : 0 ≤ q4) => have q27 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 1) q26 :);
                                                         (HeckeWeil.Money.absurdLe _ _ q27 q25 :) :); (HeckeWeil.Money.refuteLe _ _ q28 :)
                                                       have q30 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                       have q31 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                       have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have q33 := HeckeWeil.Money.Translate.rdiv (Nat.cast 5) (10 ^ 1)
                                                       have q34 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                       have q35 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                       have q36 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                       have q37 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q35 q36
                                                       have q38 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q34 q37)
                                                       have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q38) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                       have q40 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) q39
                                                       have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ q40 (HeckeWeil.Money.NormLemma.qp_mul 4 0 0 9 0 1 rfl)
                                                       have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 5 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q33 q41)
                                                       have q43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q30 q31) q42
                                                       have q44 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) (OfScientific.ofScientific 5 true 1)) _ _ (HeckeWeil.Money.NormLemma.rr 0) q43
                                                       have q46 := HeckeWeil.Money.payRight _ _ _ q3 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                       let q47 := q21 + HeckeWeil.Money.scale (nat_lit 200) q8
                                                       have q49 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have q50 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                                       have q51 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                       have q52 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q51
                                                       have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q52
                                                       have q54 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q50 q53) (Param.r_eq u)
                                                       have q55 := HeckeWeil.Money.DB.logPosLe _ _ q49 (HeckeWeil.Money.flipEq _ _ q54)
                                                       have q56 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ q47 q6 q8 q22) (@HeckeWeil.Money.payLeft 100 q6 q12 _ q2 (@HeckeWeil.Money.payLeft 100 q3 _ q5 q2
                                                         (@HeckeWeil.Money.payLeaf 0 100 q2))) q55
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
                                                         (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have q68 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q67
                                                       have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q68 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q69
                                                       have q71 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q70) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                       have q72 := HeckeWeil.Money.Translate.yes _ _ q71 (Param.t_big u)
                                                       have q73 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q72
                                                       have q74 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 (q12 + (q21 + q9))) (HeckeWeil.Money.payRight _ _ _ q12 _ q20) (HeckeWeil.Money.DB.mulPP _ _ q66 q73)
                                                       have q77 := fun (q1 : @Not (@LE.le ℝ _ 0 (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) (OfScientific.ofScientific 5 true 1)))) => have q45 := (HeckeWeil.Money.refuteLe _ _
                                                         (HeckeWeil.Money.Translate.no _ _ q44 q1) :); have q48 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q46) (HeckeWeil.Money.payZero 1 (q6 + q47))
                                                         (HeckeWeil.Money.protectCut _ q29 q45) :); have q75 := (HeckeWeil.Money.stepTT _ _ _ q48 (HeckeWeil.Money.stepLT _ _ _ q56 q74) :);
                                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q24 q75) :)
                                                       exact Classical.byContradiction q77)))
  center := (m.destination w).center (c.day w).grade
  integrable := m.col_int ..
  shield t ht := by
    rw [(c.day w).cut_iris, (c.day w).cut_iris]
    obtain ⟨x,k⟩ := m.shield w t ht
    exact ⟨Chi.len_sum_through (Y := F (c.day w).bar.Cut) (c.day w).grade
      ((m.destination w).compl t), _, c.cover_fixed w a x, k⟩

end Duo
end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
