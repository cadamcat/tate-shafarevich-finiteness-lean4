-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Log

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

/-- End penalties. -/
def high (charge : V.Sector → G.R) (a) := charge a + (1 - v.mass a)
def low (charge : V.Sector → G.R) (a) := charge a + v.mass a

def tariff (x : G.R) := fineRate G * (5*x - x^2)
theorem legal_tariff : Legal (@tariff G) := by unfold tariff; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (fineRate G) J)) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app
  (Scale.legal_mul J) (legal_auto 5 J)) ‹Plot x›)) (Plot.app (Scale.legal_pow 2 J) ‹Plot x›))

def cost (c) (h l) := load (v.flow h l) + tariff (v.high c h) + tariff (v.low c l)

def rent (G : Scale) := fineRate G / G.res iterCap

/-- Local minimum criterion. Base pair (h,l), not assumed ordered.
Nearby endpoints stay in a good zone; the pair's cost has almost
bottomed out against independent shallow moves. Depth 5
is tailored for the three-cell test. -/
structure Plateau (tokens : V.Sector → Prop) where
  live : ¬ ledgerD.Tiny O.dim.val
  h : V.Sector
  l : V.Sector
  charge : V.Sector → G.R
  zone : V.Sector → Prop
  moveH {a} : Move tokens h 5 a → zone a
  moveL {a} : Move tokens l 5 a → zone a
  tight {a} : zone a → v.Tight a
  nn {a} : zone a → 0 ≤ charge a
  cheapH : v.high charge h ≤ 1/1000
  cheapL : v.low charge l ≤ 1/1000
  free {a} : tokens a → charge a = 0
  submod {a b} : zone a → zone b → zone (a ⊓ b) → zone (a ⊔ b) →
    charge (a ⊓ b) + charge (a ⊔ b) ≤ charge a + charge b
  stable {a b} : Move tokens h 5 a → Move tokens l 5 b →
    v.cost charge h l ≤ v.cost charge a b + 2 * rent G

theorem tariff_floor (coarse : ledgerD ≤ G) {x : G.R} (p : 0 ≤ x) (b : x ≤ 2) :
    fineRate G * x ≤ tariff x := by
  unfold tariff
  exact mul_le_mul_of_nonneg_left (by nlinarith) (zero_le_one.trans (costly coarse))

theorem iter_props (coarse : ledgerD ≤ G) :
    G.Mod iterCap ∧ 0 < G.res iterCap := by
  unfold iterCap; unfold ledgerD at coarse; (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : (Hy ℝ) := hnatCast (SlackN 680000000)
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Tropic.Step.one q5
                                             have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                             let q8 := Q 509999999
                                             let q9 := Q 510000000
                                             have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q8 q9 q6) (@Iff.refl _) (Q_gap q7)
                                             let q11 := Scale.v (QS 510000000)
                                             have q12 := Tropic.Step.cmp_link q5 q11 q9 q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                             let q13 := Slack 680000000
                                             let q14 := Scale.R.val (Scale.res G q2)
                                             let q15 := q2 - q14
                                             let q16 := Tropic.Step.cost q5 q11
                                             let q17 := Slack 0
                                             have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q19 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q13)) (Tropic.fork q5 4
                                                                                (Tropic.fork q5 3 (fun h => q16) fun h => q11) (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Step.cost q5 q13))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
                                               q17) (Tropic.fork q5 8 (fun h => q9) fun h => 2)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 2 q11) fun h => Tropic.Op.sub q5 q17 q9) (Tropic.fork q5 12 (fun h =>
                                               Tropic.Op.sub q5 q2 q13) fun h => q14))) }
                                             have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl)
                                             have q21 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q13) _ q20
                                             have q22 := Tropic.spot_intro q5 q19 6 (Tropic.Step.cost q5 q13) 11 rfl rfl
                                             have q23 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q13)
                                             have q24 := Tropic.Mag.marked _ _ _ _ _ q22 (Tropic.Mag.rightMark _ _ _ _ q23)
                                             have q27 := fun (q25 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q13) (@And.left _ _ (@Slack_growth _))
                                               (Tropic.Step.of_zero q5 q13 true q25)
                                             let q28 := Tropic.Step.two q5
                                             have q29 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q13)
                                             have q30 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) _ _ q22 (Tropic.Step.cost_lb q5 q13) q27 q29
                                             have q33 := Tropic.spot_intro q5 q19 12 (Tropic.Op.sub q5 q2 q13) 11 rfl rfl
                                             have q34 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q13) (@SlackN_cast _))
                                             have q39 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q33 q13 _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q2 _
                                               (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q13)))
                                             have q41 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q13) (@SlackN_cast _))
                                             have q44 := fun (q38 : ¬Tropic.Cmp q5 q28 q13 q2) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl) q38 :); have q42 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q40 (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q33 q41) :);
                                               (Tropic.Lin.finish q5 q19 true q13 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 12)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5
                                               (Tropic.Step.zero q5) q13) (@And.left _ _ (@Slack_growth _))) :)
                                             have q47 := fun (q37 : Tropic.Good q5 true true q2) => have q45 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (SlackN 680000000)) q37 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q27 q45 :)
                                             have q49 := fun (q31 : ¬Tropic.Cmp q5 q28 q2 q13) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q33 q34) :);
                                               have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q2 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 12 _ 11 rfl rfl) q13 _
                                               (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q13))) _ q35 :);
                                               (Tropic.Lin.finish q5 q19 true q2 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) q36 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) q47 :)
                                             have q50 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q27
                                             have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) (Classical.byContradiction q49) q50 q29
                                             have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q24) _ (Tropic.Mag.plus _ _ _ _ q30 _ q51)
                                             have q55 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.rscale q5 q19 _ _ (@Tropic.spot_intro q5 q19 9 _ 11 rfl rfl) q6 _
                                               (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 10 _ 11 rfl rfl) q11 _
                                               (Tropic.spot_intro q5 q19 4 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q11)))
                                             have q57 := Tropic.spot_intro q5 q19 10 (Tropic.Op.sub q5 2 q11) 11 rfl rfl
                                             have q58 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q11)) (Tropic.Op.leSub q5 2 q11) (Scale.two_le (QS 510000000))
                                             have q61 := fun (q54 : ¬Tropic.Promo q5 true q6 q11) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 4 q11 11 rfl rfl) q54 :); have q59 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q57 q58) :);
                                               (Tropic.Lin.finish q5 q19 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.spot (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10))
                                                  (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q59) 1 (@Tropic.checked q5 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                             have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
                                             have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) coarse (Tropic.Step.cmp_link _ q28 _ _ q62 q12)
                                               (@Tropic.Mag.leftMark q5 _ _ q13 q23)
                                             have q65 := @Iff.mp _ (¬Tropic.Cmp q5 q8 q13 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                             have q66 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q20)
                                             have q69 := fun (q67 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q67)
                                             have q74 := Tropic.Mag.marked _ _ _ _ _ q22 (Tropic.Mag.rootMark q5 q13)
                                             have q75 := Tropic.Mag.ofUnit _ _ q13 _ q20
                                             have q78 := And.right (And.right (And.right (Slack_growth 0)))
                                             have q79 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q17 q9)) (Tropic.Op.eqSub q5 q17 q9) q78
                                             have q80 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q5 q19 11 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ true q79)
                                             have q84 := fun (q76 : ¬Tropic.Cmp q5 q28 q17 q9) => have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl) q76 :); have q81 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q17 _
                                               (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 11 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl) q17 _ (Tropic.spot_intro q5 q19 7 q17 11 rfl rfl)
                                               (@Tropic.Op.subRow q5 q17 q9))) _ q81 :); (Tropic.Lin.finish q5 q19 true q17 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q19 7 q17 11 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 11))))) q82 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q17) (@And.left _ _ (Slack_growth 0))) :)
                                             have q85 := @Nat.le_of_ble_eq_true (Nat.succ 0) 680000000 rfl
                                             have q86 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q17 q6) (@Iff.refl _) (Slack_gap q85)
                                             have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 7 q17 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl) (Classical.byContradiction q84) (Tropic.Step.cmp_z _ _ _ _ q86)
                                               (Tropic.Mag.twoMark q5 q13)
                                             have q91 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))))) 11 rfl rfl
                                             have q93 := fun (q73 : Tropic.Cmp q5 q28 q9 q13) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q73
                                               (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q5 q13) :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q19 q13 q28 q13 _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) _ _ q22
                                               (Tropic.Step.cost_lb q5 q13) q27 (@Tropic.Mag.twoMark q5 q13)) _ (Tropic.Mag.plus _ _ _ _ q87 _ q88) :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q74) _ q89 :);
                                               have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 7 q17 11 rfl rfl) q86 q12 _ q90 q91 :); (Tropic.Mag.finish _ _ q92 :)
                                             have q94 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl) q93 q27
                                             have q96 := fun (q64 : Tropic.Cmp q5 q28 q16 q6) => have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q64 q69
                                               (Tropic.Mag.twoMark q5 q8) :); have q71 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q66 _ q70)
                                               (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.right _ _
                                               (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q71 :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q65 q12 _ (Tropic.Mag.plus _ _ _ _ q72 _ q94) (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :)
                                             have q97 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q19 3 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 4 q11 11 rfl rfl) (Tropic.Step.cost_ub _ _ q96) q69 q29
                                             have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.negUnit q5 q19 _ q20)) _ (Tropic.Mag.plus _ _ _ _ q63 _ q97)
                                             have q99 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q16 11 rfl rfl) _ q98 (@Tropic.checked q5 q19 _ 11 rfl rfl)
                                             have q100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q99
                                             have q101 := Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.weak q5 q19 _ q28 q17 _ (Tropic.spot_intro q5 q19 7 q17 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q19 8 q9 11 rfl rfl)
                                               (Classical.byContradiction q84) (Tropic.Step.cmp_z _ _ _ _ q86) q29)
                                             have q102 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 7)))))) 11 rfl rfl
                                             have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 7 q17 11 rfl rfl) q86 q12 _ q101 q102
                                             have q105 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 _ 5 q2 11 rfl rfl) q3 q12 _ q52 (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q103) :)
                                             have q106 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q105)
                                             have q107 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q15) (@Iff.refl _) q106
                                             have q109 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 0 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 13 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl)
                                               (Tropic.Op.subRow q5 q2 q14)
                                             have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q33 q13 _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl)
                                               (@Tropic.Op.subRow q5 q2 q13))) _ q109
                                             have q128 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q65 q12
                                             have q130 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 2)))))) 11 rfl rfl
                                             have q132 := fun (q1 : ¬(Scale.Mod G q2 ∧ 0 < Scale.res G q2)) => have q120 := (fun (q111 : Tropic.Promo q5 true q13 q14) => have q113 := (@Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _
                                               (@Scale.R.val G 0) q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (Tropic.Step.promo_sign _ _ _ _ q111) :); have q115 := (fun (q112 : Tropic.Cmp q5
                                               (Scale.v G) q2 q6) => have q114 := (@And.intro (Scale.Mod G q2) _ q112 (Iff.mpr (@RTrop.lt G 0 (Scale.res G q2)) q113) :); (q1 q114 :) :); have q116 := (Tropic.Step.cmp_link _ q28 _ _
                                               (Tropic.Step.promo_cmp _ _ _ _ q111) q27 :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 13 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl)
                                               (@Scale.R.mod G _) q116 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q28 q13 _
                                               (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) q14 _ (Tropic.spot_intro q5 q19 13 q14 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) q27 (@Tropic.Mag.twoMark q5 _)) _
                                               (@Tropic.Mag.weak q5 q19 _ q28 q2 _ (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) (Classical.byContradiction q49) q50
                                               (@Tropic.Mag.twoMark q5 _))) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 5 q2 11 rfl rfl) q115 q12 _ q118
                                               (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 13 q14 11 rfl rfl) q120 :);
                                               have q122 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q110) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) q121 :); have q126 := (fun
                                               (q108 : ¬Tropic.Promo q5 true q13 q15) => have q123 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q15 11 rfl rfl) q108 :); have q124 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q33 q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q123 :); (Tropic.Lin.finish q5 q19 true q13 true
                                               (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q124) 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) (@Iff.mp _ _
                                               (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q13) (@And.left _ _ (@Slack_growth _))) :) :); have q127 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q126) :);
                                               have q129 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q19 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q15 11 rfl rfl) q127 q27 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                               have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q107 (Tropic.Step.cmp_link _ q28 _ _ q127 q27) _
                                               (Tropic.Mag.plus _ _ _ _ q128 _ q129) q130 :); (Tropic.Mag.finish _ _ q131 :)
                                             exact Classical.byContradiction q132)

theorem rent_nn (coarse : ledgerD ≤ G) : 0 ≤ rent G :=
  div_nonneg (zero_le_one.trans (costly coarse)) (iter_props coarse).2.le

set_option maxHeartbeats 4000000 in
theorem rent_dust (coarse : ledgerD ≤ G) :
    (QS 509999900).Tiny (rent G).val := by
  unfold rent fineRate iterCap; unfold ledgerD at coarse; (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := Q 0
                                                           let q3 := Scale.res G q2
                                                           let q4 : (Hy ℝ) := hnatCast (SlackN 680000000)
                                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                           let q8 := Tropic.Step.one q7
                                                           have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                           let q10 := Q 509999999
                                                           let q11 := Q 510000000
                                                           have q12 := @Iff.mp _ (¬Tropic.Cmp q7 q10 q11 q8) (@Iff.refl _) (Q_gap q9)
                                                           let q13 := Scale.v (QS 510000000)
                                                           have q14 := Tropic.Step.cmp_link q7 q13 q11 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                           let q15 := Scale.R.val (Scale.res G q4)
                                                           let q16 := q4 - q15
                                                           let q17 := Slack 680000000
                                                           let q18 := Tropic.Step.cost q7 q13
                                                           let q19 := Tropic.Op.inv q7 100
                                                           have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q21 := Slack 0
                                                           let q22 := Tropic.Op.sub q7 q21 q11
                                                           let q23 := Scale.v (QS 509999900)
                                                           let q24 := Tropic.Step.cost q7 q23
                                                           let q25 := Scale.R.val q3
                                                           let q26 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q25 (@Scale.R.val G 100)
                                                           let q27 := Scale.R.val (q3 / 100) / q15
                                                           let q28 := Q 509999900
                                                           let q29 := q2 - q25
                                                           let q30 : (Tropic.Basis q7) := { base := 411, env := Tropic.fork q7 13 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q16) (Tropic.fork q7 1 (fun h => q8) fun h =>
                                                                                              q17)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Tropic.Op.sub q7 q4 q17) fun h => q4) (Tropic.fork q7 5 (fun h => q18) fun h => q13)))
                                                                                              (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => q11) (Tropic.fork q7 8 (fun h => q19) fun h => 2)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                                                                                              Tropic.Op.sub q7 2 q13) fun h => q21) (Tropic.fork q7 12 (fun h => q22) fun h => Tropic.Step.cost q7 q17)))) (Tropic.fork q7 20 (Tropic.fork q7 16
                                                             (Tropic.fork q7 14 (fun h => q15) (Tropic.fork q7 15 (fun h => q24) fun h => q23)) (Tropic.fork q7 18 (Tropic.fork q7 17 (fun h => Tropic.Op.inv q7 q15) fun h => q26)
                                                             (Tropic.fork q7 19 (fun h => q27) fun h => Tropic.Step.cost q7 q2))) (Tropic.fork q7 24 (Tropic.fork q7 22 (Tropic.fork q7 21 (fun h => q2) fun h => q10) (Tropic.fork q7 23
                                                             (fun h => Tropic.Step.cost q7 q10) fun h => q28)) (Tropic.fork q7 26 (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q28) fun h => Tropic.Op.sub q7 2 q23) (Tropic.fork q7 27
                                                             (fun h => q25) fun h => q29)))) }
                                                           have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl)
                                                           have q32 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q31)
                                                           have q34 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 100)
                                                           have q35 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q30 8 q19 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ q34
                                                           have q36 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) 2
                                                           have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 9 _ 411 rfl rfl) q8 _
                                                             (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q30 _ _ (@Tropic.spot_intro q7 q30 10 _ 411 rfl rfl) q13 _
                                                             (Tropic.spot_intro q7 q30 6 q13 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 9 _ 411 rfl rfl) (@Tropic.Op.subRow q7 _ q13)))
                                                           have q39 := Tropic.spot_intro q7 q30 10 (Tropic.Op.sub q7 2 q13) 411 rfl rfl
                                                           have q40 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q13)) (Tropic.Op.leSub q7 2 q13) (Scale.two_le (QS 510000000))
                                                           have q44 := fun (q33 : ¬Tropic.Promo q7 true q19 q13) => have q38 : (Tropic.Lin.NN q7 q30 true q19 (bif true then Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                      (Nat.pow 411 6)) else Tropic.Pack.spot (Nat.pow 411 6))) := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q30 6 q13 411 rfl rfl) q33 :); have q41 : (Tropic.Lin.NN q7 q30 true q19 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 10))))) := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 6))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 10))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q39 q40) :);
                                                             have q42 : (Tropic.Lin.NN q7 q30 true q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 411 8)) (99 + 1)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) (0 + 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 411 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 411 10)) (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 10)))))) := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q37) _ q41 :);
                                                             have q43 : False := (Tropic.Lin.finish q7 q30 true q19 true (Tropic.Pack.spot (Nat.pow 411 8)) (Tropic.spot_intro q7 q30 8 q19 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 411 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 411 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 10)) (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 10))))) q42 199
                                                             (@Tropic.checked q7 q30 _ 411 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q34) :); (q43 :)
                                                           have q45 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44)
                                                           have q48 := fun (q46 : Tropic.Good q7 false false q19) => have q47 : False := (Tropic.Op.scalePos _ _ _ _ q34 (Tropic.Step.of_zero _ _ true q46) :); (q47 :)
                                                           let q49 := Tropic.Step.two q7
                                                           have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 6 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) coarse (Tropic.Step.cmp_link _ q49 _ _ q45 q48)
                                                             (Tropic.Mag.rootMark q7 (Scale.v G))
                                                           have q52 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q31)
                                                           have q55 := fun (q53 : Tropic.Good q7 false false q18) => have q54 : False := (Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53) :); (q54 :)
                                                           have q61 := And.right (And.right (And.right (Slack_growth 0)))
                                                           have q62 := @Iff.mp _ (Tropic.Good q7 false false q22) (Tropic.Op.eqSub q7 q21 q11) q61
                                                           have q63 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q30 12 q22 411 rfl rfl) (Tropic.Step.of_zero _ _ true q62)
                                                           have q67 := fun (q59 : ¬Tropic.Cmp q7 q49 q21 q11) => have q60 : (Tropic.Lin.NN q7 q30 true q21 (bif true then Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 411 7)) else Tropic.Pack.spot (Nat.pow 411 7))) := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                             (Tropic.spot_intro q7 q30 7 q11 411 rfl rfl) q59 :); have q64 : (Tropic.Lin.NN q7 q30 true q21 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 12))))) := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 7))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 12))) q63 :);
                                                             have q65 : (Tropic.Lin.NN q7 q30 true q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 12)) (Tropic.Pack.spot (Nat.pow 411 7)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 12)))))) := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ q21 _ (@Tropic.Lin.radd q7 q30 q22 _ (@Tropic.spot_intro q7 q30 12 q22 411 rfl rfl) q11 _
                                                             (Tropic.spot_intro q7 q30 7 q11 411 rfl rfl) q21 _ (Tropic.spot_intro q7 q30 11 q21 411 rfl rfl) (@Tropic.Op.subRow q7 q21 q11))) _ q64 :);
                                                             have q66 : False := (Tropic.Lin.finish q7 q30 true q21 true (Tropic.Pack.spot (Nat.pow 411 11)) (Tropic.spot_intro q7 q30 11 q21 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 12)) (Tropic.Pack.spot (Nat.pow 411 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 11)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 12))))) q65 0 (@Tropic.checked q7 q30 _ 411 rfl rfl) (@Iff.mp _ _
                                                             (@Tropic.Op.ltNot q7 _ q21) (@And.left _ _ (Slack_growth 0))) :); (q66 :)
                                                           have q68 := @Nat.le_of_ble_eq_true (Nat.succ 0) 680000000 rfl
                                                           have q69 := @Iff.mp _ (¬Tropic.Cmp q7 q17 q21 q8) (@Iff.refl _) (Slack_gap q68)
                                                           have q70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 11 q21 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 7 q11 411 rfl rfl) (Classical.byContradiction q67)
                                                             (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q7 q17)
                                                           have q71 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 7)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 411 11)))))) 411 rfl rfl
                                                           have q73 := fun (q51 : Tropic.Cmp q7 q49 q18 q8) => have q56 : (Tropic.Mag.LB q7 q30 q17 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 411 5))))) := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 5 q18 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) q51 q55 (Tropic.Mag.twoMark q7 q17) :); have q57 : (Tropic.Mag.Mark q7 q17 q13) := (Tropic.Mag.forceMark _ _ _ _ _
                                                             (Tropic.spot_intro q7 q30 5 q18 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q7 q30 _ 411 rfl rfl) :);
                                                             have q58 : (Tropic.Mag.LB q7 q30 q17 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 7))))) := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q30 7 q11 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q57 :);
                                                             have q72 : (Tropic.Mag.Out q7 q17 q17) := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 11 q21 411 rfl rfl) q69 q14 _
                                                             (Tropic.Mag.plus _ _ _ _ q58 _ q70) q71 :); (Tropic.Mag.finish _ _ q72 :)
                                                           have q74 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q30 5 q18 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 6 q13 411 rfl rfl) (Tropic.Step.cost_ub _ _ q73) q55
                                                             (Tropic.Mag.twoMark q7 (Scale.v G))
                                                           have q75 := Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q50 _ q74)
                                                           have q76 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 411 rfl rfl) _ q75 (@Tropic.checked q7 q30 _ 411 rfl rfl)
                                                           have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 7 q11 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) (And.right (QS_cmp 510000000))
                                                             (Tropic.Step.cmp_z _ _ _ _ q12) q76
                                                           have q79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 13 _ 411 rfl rfl) (Tropic.Mag.rootMark q7 q17)
                                                           have q80 := Tropic.Mag.ofUnit _ _ q17 _ q31
                                                           let q82 := Tropic.Step.zero q7
                                                           have q84 := fun (q81 : Tropic.Good q7 false false q17) => have q83 : False := (@Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 q82 q17) (@And.left _ _
                                                             (@Slack_growth _)) (Tropic.Step.of_zero q7 q17 true q81) :); (q83 :)
                                                           have q85 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 13 _ 411 rfl rfl) (Tropic.Step.cost_lb q7 q17) q84
                                                             (Tropic.Mag.twoMark q7 q17)
                                                           have q89 := fun (q78 : Tropic.Cmp q7 q49 q11 q17) => have q86 : (Tropic.Mag.LB q7 q30 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 13)) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 411 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 7)) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 411 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 411 7))))))) := (Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q7 q30 q17 _ q70 _
                                                             (@Tropic.Mag.weak q7 q30 q17 q49 q11 _ (Tropic.spot_intro q7 q30 7 q11 411 rfl rfl) q17 _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q78 (Tropic.Step.cmp_z _ _ _ _ q12)
                                                             (Tropic.Mag.twoMark q7 q17))) :); have q87 : (Tropic.Mag.LB q7 q30 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 411 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 411 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 411 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 411 7)))))))) := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q79) _ q86 :);
                                                             have q88 : (Tropic.Mag.Out q7 q17 q17) := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 11 q21 411 rfl rfl) q69 q14 _ q87 (@Tropic.checked q7 q30 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
                                                           have q90 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 7 q11 411 rfl rfl) q89 q84
                                                           have q93 := Tropic.spot_intro q7 q30 3 (Tropic.Op.sub q7 q4 q17) 411 rfl rfl
                                                           have q94 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q17) (@SlackN_cast _))
                                                           have q99 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 _ _ q93 q17 _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q4 _
                                                             (Tropic.spot_intro q7 q30 4 q4 411 rfl rfl) (@Tropic.Op.subRow q7 q4 q17)))
                                                           have q101 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q17) (@SlackN_cast _))
                                                           have q104 := fun (q98 : ¬Tropic.Cmp q7 q49 q17 q4) => have q100 : (Tropic.Lin.NN q7 q30 true q17 (bif true then Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 411 4)) else Tropic.Pack.spot (Nat.pow 411 4))) := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                             (Tropic.spot_intro q7 q30 4 q4 411 rfl rfl) q98 :); have q102 : (Tropic.Lin.NN q7 q30 true q17 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4)))
                                                                                                                   (Tropic.Pack.spot (Nat.pow 411 3)))) := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))) q100
                                                             (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q93 q101) :); have q103 : False := (Tropic.Lin.finish q7 q30 true q17 true (Tropic.Pack.spot (Nat.pow 411 2))
                                                             (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Pack.spot
                                                             (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))) (Tropic.Pack.spot
                                                             (Nat.pow 411 3)))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q102) 0 (@Tropic.checked q7 q30 _ 411 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q82 q17) (@And.left _ _ (@Slack_growth _))) :);
                                                             (q103 :)
                                                           have q107 := fun (q97 : Tropic.Good q7 true true q4) => have q105 : (q4 = 0) := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (SlackN 680000000)) q97 :);
                                                             have q106 : False := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q84 q105 :); (q106 :)
                                                           have q109 := fun (q91 : ¬Tropic.Cmp q7 q49 q4 q17) => have q92 : (Tropic.Lin.NN q7 q30 true q4 (bif true then Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 411 2)) else Tropic.Pack.spot (Nat.pow 411 2))) := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                             (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q91 :); have q95 : (Tropic.Lin.NN q7 q30 true q4 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 3))))) := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 2))) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q93 q94) :);
                                                             have q96 : (Tropic.Lin.NN q7 q30 true q4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Pack.spot (Nat.pow 411 2)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 3)))))) := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ q4 _ (@Tropic.Lin.radd q7 q30 _ _ (@Tropic.spot_intro q7 q30 3 _ 411 rfl rfl) q17 _
                                                             (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q4 _ (Tropic.spot_intro q7 q30 4 q4 411 rfl rfl) (@Tropic.Op.subRow q7 q4 q17))) _ q95 :);
                                                             have q108 : False := (Tropic.Lin.finish q7 q30 true q4 true (Tropic.Pack.spot (Nat.pow 411 4)) (Tropic.spot_intro q7 q30 4 q4 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 3))))) q96 0 (@Tropic.checked q7 q30 _ 411 rfl rfl) q107 :); (q108 :)
                                                           have q110 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q84
                                                           have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 4 q4 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) (Classical.byContradiction q109) q110
                                                             (Tropic.Mag.twoMark q7 (Scale.v G))
                                                           have q112 := Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.plus _ _ _ _ q90 _ q111)
                                                           have q114 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q113 : (Tropic.Mag.Out q7 (Scale.v G) (Scale.v G)) := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (@Tropic.spot_intro q7 _ 1 q8 411 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 q4 411 rfl rfl) q5 q14 _ q112 (@Tropic.checked q7 q30 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :)
                                                           have q115 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q114)
                                                           have q116 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q115
                                                           have q118 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 14 q15 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 4 q4 411 rfl rfl)
                                                             (Tropic.Op.subRow q7 q4 q15)
                                                           have q119 := Tropic.Lin.rzPlus _ _ _ q118 _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 _ _ q93 q17 _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q4 _
                                                             (Tropic.spot_intro q7 q30 4 q4 411 rfl rfl) (@Tropic.Op.subRow q7 q4 q17)))
                                                           have q121 := @Iff.mp _ (¬Tropic.Cmp q7 q10 q17 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                           let q130 := Tropic.Mag.join q7 q10 q28
                                                           have q134 := Tropic.Mag.ofUnit _ _ q130 _ (Tropic.Mag.negUnit _ _ _ q31)
                                                           have q136 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999900 rfl
                                                           have q137 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q28 q8) (@Iff.refl _) (Q_gap q136)
                                                           have q138 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q31)
                                                           have q141 := fun (q139 : Tropic.Good q7 false false q24) => have q140 : False := (Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q139) :); (q140 :)
                                                           have q145 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 24))))) 411 rfl rfl
                                                           have q147 := fun (q135 : Tropic.Cmp q7 q49 q24 q8) => have q142 : (Tropic.Mag.LB q7 q30 q2 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 411 15))))) := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) q135 q141 (Tropic.Mag.twoMark q7 q2) :); have q143 : (Tropic.Mag.Mark q7 q2 q23) := (Tropic.Mag.forceMark _ _ _ _ _
                                                             (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q138 _ q142) (@Tropic.checked q7 q30 _ 411 rfl rfl) :);
                                                             have q144 : (Tropic.Mag.LB q7 q30 q2 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 24))))) := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q30 24 q28 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q137) q143 :);
                                                             have q146 : (Tropic.Mag.Out q7 q2 q2) := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 24 q28 411 rfl rfl) q137 q14 _ q144 q145 :); (Tropic.Mag.finish _ _ q146 :)
                                                           have q148 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl) (Tropic.Step.cost_ub _ _ q147) q141
                                                             (Tropic.Mag.twoMark q7 q130)
                                                           have q150 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 9 _ 411 rfl rfl) q8 _
                                                             (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q30 _ _ (@Tropic.spot_intro q7 q30 26 _ 411 rfl rfl) q23 _
                                                             (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 9 _ 411 rfl rfl) (@Tropic.Op.subRow q7 _ q23)))
                                                           have q152 := Tropic.spot_intro q7 q30 26 (Tropic.Op.sub q7 2 q23) 411 rfl rfl
                                                           have q153 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q23)) (Tropic.Op.leSub q7 2 q23) (Scale.two_le (QS 509999900))
                                                           have q157 := fun (q149 : ¬Tropic.Promo q7 true q19 q23) => have q151 : (Tropic.Lin.NN q7 q30 true q19 (bif true then Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 411 16)) else Tropic.Pack.spot (Nat.pow 411 16))) := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl) q149 :); have q154 : (Tropic.Lin.NN q7 q30 true q19 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 16)))
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 26))))) := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 16))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 26))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q152 q153) :);
                                                             have q155 : (Tropic.Lin.NN q7 q30 true q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 411 8)) (99 + 1)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) (0 + 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 411 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 411 26)) (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 26)))))) := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q150) _ q154 :);
                                                             have q156 : False := (Tropic.Lin.finish q7 q30 true q19 true (Tropic.Pack.spot (Nat.pow 411 8)) (Tropic.spot_intro q7 q30 8 q19 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 411 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 411 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 26)) (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 26))))) q155 199
                                                             (@Tropic.checked q7 q30 _ 411 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q34) :); (q156 :)
                                                           have q158 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q157)
                                                           have q159 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q130)
                                                           have q160 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                             (Tropic.Step.cmp_link _ q49 _ _ q158 q48) q159
                                                           have q161 := Tropic.Mag.plus _ _ _ _ q134 _ (Tropic.Mag.plus _ _ _ _ q148 _ q160)
                                                           have q162 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) _ q161 (@Tropic.checked q7 q30 _ 411 rfl rfl)
                                                           have q165 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                           have q166 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q165)
                                                           have q167 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 23 _ 411 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q166)
                                                           have q168 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999999 rfl
                                                           have q169 := @Iff.mp _ (¬Tropic.Cmp q7 q28 q10 q8) (@Iff.refl _) (Q_gap q168)
                                                           have q170 := Tropic.spot_intro q7 q30 23 (Tropic.Step.cost q7 q10) 411 rfl rfl
                                                           have q171 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                           have q172 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q30 22 q10 411 rfl rfl) _ _ q170 (Tropic.Step.cost_lb q7 q10) (Tropic.Step.cmp_z _ _ _ _ q169) q171
                                                           have q173 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ q31) _ (Tropic.Mag.plus _ _ _ _ q167 _ q172)
                                                           have q174 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 23)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 411 22))))))) 411 rfl rfl
                                                           have q175 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 22 q10 411 rfl rfl) q169 q14 _ q173 q174
                                                           have q179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q30 _ q49 q24 _ (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) q23 _ (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl)
                                                             (Tropic.Step.cost_ub _ _ q147) q141 q171) _ (@Tropic.Mag.weak q7 q30 _ q28 q23 _ (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl) q8 _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl)
                                                             (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q49 _ _ q158 q48) (@Tropic.Mag.leftMark q7 _ q28 q10 q166))
                                                           have q180 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (Tropic.Mag.negUnit _ _ _ q31)) _ q179
                                                           have q181 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) _ q180 (@Tropic.checked q7 q30 _ 411 rfl rfl)
                                                           have q186 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q165)
                                                           have q191 := Tropic.spot_intro q7 q30 20 (Tropic.Step.cost q7 q2) 411 rfl rfl
                                                           have q194 := fun (q192 : Tropic.Good q7 false false q2) => have q193 : False := (@Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q82 q2) (@And.left _ _
                                                             (@Q_large _)) (Tropic.Step.of_zero q7 q2 true q192) :); (q193 :)
                                                           have q195 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q30 21 q2 411 rfl rfl) _ _ q191 (Tropic.Step.cost_lb q7 q2) q194 q171
                                                           have q196 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q30 _ q2 _ (@Tropic.spot_intro q7 q30 20 _ 411 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q2 q165)) _ q195
                                                           have q197 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ q31) _ q196
                                                           have q200 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ q31) _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.marked q7 q30 _ q28 _
                                                             (@Tropic.spot_intro q7 q30 25 _ 411 rfl rfl) (@Tropic.Mag.leftMark q7 _ q28 q10 q166)) _ (@Tropic.Mag.weak q7 q30 _ q49 q28 _ (Tropic.spot_intro q7 q30 24 q28 411 rfl rfl) _ _
                                                             (@Tropic.spot_intro q7 q30 25 _ 411 rfl rfl) (@Tropic.Step.cost_lb q7 q28) (Tropic.Step.cmp_z _ _ _ _ q137) q171))
                                                           have q201 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 24 q28 411 rfl rfl) q137 q14 _ q200
                                                             (@Tropic.checked q7 q30 _ 411 rfl rfl)
                                                           have q207 := Tropic.Op.flipMul q7 q25 q19 q26 (Tropic.Op.divRow q7 q25 100)
                                                           have q208 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 27 q25 411 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q207 q34)
                                                           have q209 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q208) _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q29 _ (Tropic.spot_intro q7 q30 28 q29 411 rfl rfl) q25 _
                                                             (Tropic.spot_intro q7 q30 27 q25 411 rfl rfl) q2 _ (Tropic.spot_intro q7 q30 21 q2 411 rfl rfl) (@Tropic.Op.subRow q7 q2 q25)))
                                                           have q211 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                             (Tropic.Step.cmp_link _ q49 _ _ q158 q48) (@Tropic.Mag.rightMark q7 _ q10 q28 (@Tropic.Mag.leftMark q7 _ q130 q2 (@Tropic.Mag.rootMark q7 _)))
                                                           have q212 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q30 _ q49 q24 _ (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) q23 _ (Tropic.spot_intro q7 q30 16 q23 411 rfl rfl)
                                                             (Tropic.Step.cost_ub _ _ q147) q141 (@Tropic.Mag.twoMark q7 _)) _ q211
                                                           have q213 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (Tropic.Mag.negUnit _ _ _ q31)) _ q212
                                                           have q214 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 15 q24 411 rfl rfl) _ q213 (@Tropic.checked q7 q30 _ 411 rfl rfl)
                                                           have q218 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q30 _ q2 _ q191 (@Tropic.Mag.rightMark q7 _ q130 q2 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q30 _ q49 q2 _
                                                             (Tropic.spot_intro q7 q30 21 q2 411 rfl rfl) _ _ q191 (Tropic.Step.cost_lb q7 q2) q194 (@Tropic.Mag.twoMark q7 _))
                                                           have q221 := Tropic.Mag.marked _ _ _ _ _ q170 (@Tropic.Mag.leftMark q7 _ q10 q28 (@Tropic.Mag.leftMark q7 _ q130 q2 (@Tropic.Mag.rootMark q7 _)))
                                                           have q222 := Tropic.Mag.plus _ _ _ _ q221 _ (@Tropic.Mag.weak q7 q30 _ q49 q10 _ (Tropic.spot_intro q7 q30 22 q10 411 rfl rfl) _ _ q170 (Tropic.Step.cost_lb q7 q10)
                                                             (Tropic.Step.cmp_z _ _ _ _ q169) (@Tropic.Mag.twoMark q7 _))
                                                           have q223 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ q31) _ q222
                                                           have q224 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 22 q10 411 rfl rfl) q169 q14 _ q223 q174
                                                           have q225 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 25 _ 411 rfl rfl) (@Tropic.Mag.rightMark q7 _ q10 q28 (@Tropic.Mag.leftMark q7 _ q130 q2
                                                             (@Tropic.Mag.rootMark q7 _)))
                                                           have q226 := Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.weak q7 q30 _ q49 q28 _ (Tropic.spot_intro q7 q30 24 q28 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 25 _ 411 rfl rfl)
                                                             (@Tropic.Step.cost_lb q7 q28) (Tropic.Step.cmp_z _ _ _ _ q137) (@Tropic.Mag.twoMark q7 _))
                                                           have q227 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ q31) _ q226
                                                           have q228 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 24 q28 411 rfl rfl) q137 q14 _ q227
                                                             (@Tropic.checked q7 q30 _ 411 rfl rfl)
                                                           have q241 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q130 _ q31) _ (@Tropic.Mag.plus q7 q30 q130 _ (@Tropic.Mag.marked q7 q30 q130 q10 _ q170
                                                             (@Tropic.Mag.leftMark q7 q130 q10 q28 (Tropic.Mag.rootMark q7 q130))) _ (@Tropic.Mag.weak q7 q30 q130 q49 q10 _ (Tropic.spot_intro q7 q30 22 q10 411 rfl rfl) _ _ q170
                                                             (Tropic.Step.cost_lb q7 q10) (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.twoMark q7 q130)))
                                                           have q242 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 22 q10 411 rfl rfl) q169 q14 _ q241 q174
                                                           have q252 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q121 q14
                                                           have q254 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 0)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 411 2)))))) 411 rfl rfl
                                                           have q256 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                           have q257 := fun (q1 : ¬Scale.Tiny (QS 509999900) (Scale.R.val (q3 / 100 / Scale.res G q4))) => have q124 : (¬Tropic.Cmp q7 q23 q8 q27 → False) := (fun
                                                             (q123 : ¬Tropic.Cmp q7 q23 q8 q27) => q1 (by unfold Scale.Tiny; intro h; rw [Scale.R.val_div] at h; exact q123 h) :); have q128 : (Tropic.Good q7 false false q15 → False) := (fun
                                                             (q122 : Tropic.Good q7 false false q15) => have q125 : (Tropic.Good q7 false false q15⁻¹) := (Iff.mpr (@Tropic.Step.inv_good q7 q15 _ rfl _ _) q122 :);
                                                             have q126 : (q27 = 0) := (Tropic.Step.prod_right _ q26 _ q27 (Tropic.Op.divRow q7 q26 q15) q125 :); have q127 : False := (Tropic.Step.cmp_link _ _ _ _
                                                             (Classical.byContradiction q124) q14 q126 :); (q127 :) :); have q129 : (Tropic.Mag.UnitEq q7 q30 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.spot
                                                                                                                          (Nat.pow 411 17)))) := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q30 14 q15 411 rfl rfl) _ _
                                                             (@Tropic.spot_intro q7 q30 17 _ 411 rfl rfl) rfl q128 :); have q131 : (Tropic.Mag.LB q7 q30 q130 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14))
                                                                                                                         (Tropic.Pack.spot (Nat.pow 411 17))))) := (Tropic.Mag.ofUnit _ _ q130 _ (Tropic.Mag.negUnit _ _ _ q129) :);
                                                             have q132 : (Tropic.Mag.LB q7 q30 q130 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.spot (Nat.pow 411 17))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 18)) (Tropic.Pack.spot (Nat.pow 411 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 19)))))) := (Tropic.Mag.plus _ _ _ _ q131 _ (@Tropic.Mag.ofUnit q7 q30 q130 _ (@Tropic.Mag.ofMul q7 q30 q26 _ (@Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) _ _
                                                             (@Tropic.spot_intro q7 q30 17 _ 411 rfl rfl) q27 _ (@Tropic.spot_intro q7 q30 19 q27 411 rfl rfl) (Tropic.Op.divRow q7 q26 q15) (@Tropic.Step.cmp_link q7 q23 q8 q27
                                                             (Classical.byContradiction q124) q14))) :); have q133 : (Tropic.Mag.LB q7 q30 q130 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.spot (Nat.pow 411 17)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 411 18)) (Tropic.Pack.spot (Nat.pow 411 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 411 19))))))) := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ q31) _ q132 :);
                                                             have q163 : (Tropic.Mag.LB q7 q30 q130 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 1))))) := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 19 q27 411 rfl rfl)
                                                             (Classical.byContradiction q124) q14 q162 :); have q176 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 411 17))))) := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10)
                                                             (Scale.v G)) q2) _ (Tropic.Mag.negUnit _ _ _ q129) :); have q177 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 18)) (Tropic.Pack.spot (Nat.pow 411 17)))
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19))))) := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7
                                                             (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2) _ (@Tropic.Mag.ofMul q7 q30 q26 _ (@Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) _ _
                                                             (@Tropic.spot_intro q7 q30 17 _ 411 rfl rfl) q27 _ (Tropic.spot_intro q7 q30 19 q27 411 rfl rfl) (Tropic.Op.divRow q7 q26 q15) (@Tropic.Step.cmp_link q7 q23 q8 q27
                                                             (Classical.byContradiction q124) q14)) :); have q178 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                          (Nat.pow 411 14)) (Tropic.Pack.spot (Nat.pow 411 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 18))
                                                                                                          (Tropic.Pack.spot (Nat.pow 411 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19))))))) := (Tropic.Mag.plus _ _ _ _
                                                             (@Tropic.Mag.ofUnit q7 q30 _ _ q31) _ (Tropic.Mag.plus _ _ _ _ q176 _ q177) :);
                                                             have q182 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1))))) := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 19 q27 411 rfl rfl) (Classical.byContradiction q124) q14 q181 :); have q185 : (Tropic.Good q7 false false q26 → False) := (fun
                                                             (q183 : Tropic.Good q7 false false q26) => have q184 : False := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q14 (@Tropic.Step.prod_left q7 q26 _ q27
                                                             (Tropic.Op.divRow q7 q26 q15) q183) :); (q184 :) :); have q187 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 411 18))))) := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) (@Scale.R.mod G (q3 / 100)) q185 q186 :);
                                                             have q215 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 q130 q2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 1))))) := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 19 q27 411 rfl rfl)
                                                             (Classical.byContradiction q124) q14 q214 :); have q216 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 q130 q2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.spot (Nat.pow 411 18)) (Tropic.Pack.spot (Nat.pow 411 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19))))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 411 1)))))) := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (@Tropic.Mag.ofMul q7 q30 q26 _
                                                             (Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 17 _ 411 rfl rfl) q27 _ (Tropic.spot_intro q7 q30 19 q27 411 rfl rfl) (Tropic.Op.divRow q7 q26 q15)
                                                             (@Tropic.Step.cmp_link q7 q23 q8 q27 (Classical.byContradiction q124) q14))) _ q215 :);
                                                             have q217 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 q130 q2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 2) (Tropic.Pack.swap
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.spot (Nat.pow 411 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 411 18)) (Tropic.Pack.spot (Nat.pow 411 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1))))))) := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.times q7 q30 _ _
                                                             (@Tropic.Mag.ofUnit q7 q30 _ _ q31) 2) _ (@Tropic.Mag.ofUnit q7 q30 _ _ (Tropic.Mag.negUnit _ _ _ q129))) _ q216 :); have q244 : (Tropic.Promo q7 true q17 q15 → False) := (fun
                                                             (q120 : Tropic.Promo q7 true q17 q15) => have q188 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 18)))) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2)))))) := (Tropic.Mag.plus _ _ _ _ q187 _
                                                             (@Tropic.Mag.weak q7 q30 _ q49 q17 _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 14 q15 411 rfl rfl)
                                                             (@Tropic.Step.promo_cmp q7 q17 q15 _ q120) q84 q171) :); have q189 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.spot (Nat.pow 411 17)))) (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 18)) (Tropic.Pack.spot (Nat.pow 411 17))) (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 411 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                        (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 18)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                        (Nat.pow 411 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2)))))))) := (Tropic.Mag.plus _ _ _ _ q178 _
                                                             (Tropic.Mag.plus _ _ _ _ q182 _ q188) :); have q190 : (Tropic.Mag.Out q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10)
                                                                                                         (Scale.v G)) q2) q10) := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q121 q14 _ q189 (@Tropic.checked q7 q30 _ 411 rfl rfl) :); have q203 : (¬Tropic.Cmp q7 (Scale.v G) q2 q8 → False) := (fun
                                                             (q164 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q198 : (Tropic.Mag.Out q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2)
                                                                                                            (Scale.v G)) := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 21 q2 411 rfl rfl) q164 q14 _ q197 (@Tropic.checked q7 q30 _ 411 rfl rfl) :);
                                                             have q199 : (Tropic.Mag.Out q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10) (Scale.v G)) q2) (Tropic.Mag.join q7 (Tropic.Mag.join q7 q28 q10)
                                                               (Scale.v G))) := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q175 q190) q198 :); have q202 : False := (Tropic.Mag.finish _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q199 q201) :); (q202 :) :); have q204 : (AlmostEq (Scale.v G) q2 (Scale.R.val (Scale.res G q2))) := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                                             (Classical.byContradiction q203) :); have q205 : (¬Tropic.Cmp q7 (Scale.v G) q8 q29) := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q29) (@Iff.refl _) q204 :);
                                                             have q230 : (Tropic.Cmp q7 q49 q26 q2 → False) := (fun (q210 : Tropic.Cmp q7 q49 q26 q2) =>
                                                             have q219 : (Tropic.Mag.LB q7 q30 (Tropic.Mag.join q7 q130 q2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 20))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 411 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 21)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 18))))))) := (Tropic.Mag.plus _ _ _ _ q218 _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q49 q17 _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q15 _
                                                             (Tropic.spot_intro q7 q30 14 q15 411 rfl rfl) (@Tropic.Step.promo_cmp q7 q17 q15 _ q120) q84 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q30 _ q49 q26 _
                                                             (Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) q2 _ (Tropic.spot_intro q7 q30 21 q2 411 rfl rfl) q210 q185 (@Tropic.Mag.twoMark q7 _))) :);
                                                             have q220 : (Tropic.Mag.Out q7 (Tropic.Mag.join q7 q130 q2) q10) := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q121 q14 _ (Tropic.Mag.plus _ _ _ _ q217 _ q219) (@Tropic.checked q7 q30 _ 411 rfl rfl) :);
                                                             have q229 : (Tropic.Mag.Out q7 (Tropic.Mag.join q7 q130 q2) (Tropic.Mag.join q7 (Tropic.Mag.join q7 q10 q28) q2)) := (Tropic.Mag.joinOut _ _ _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q220 q224) q228 :); (Tropic.Mag.finish _ _ q229 :) :);
                                                             have q231 : (Tropic.Lin.NN q7 q30 false q26 (bif true then Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21)) else Tropic.Pack.spot
                                                               (Nat.pow 411 21))) := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q30 21 q2 411 rfl rfl) q230 :); have q236 : (¬Tropic.Cmp q7 q49 q26 q29 → False) := (fun
                                                             (q206 : ¬Tropic.Cmp q7 q49 q26 q29) => have q232 : (Tropic.Lin.NN q7 q30 false q26 (bif false then Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 28)) else Tropic.Pack.spot
                                                                                                      (Nat.pow 411 28))) := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q30 28 q29 411 rfl rfl) q206 :);
                                                             have q233 : (Tropic.Lin.NN q7 q30 false q26 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21))) (Tropic.Pack.spot
                                                               (Nat.pow 411 28)))) := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21))) q231 (Tropic.Pack.spot (Nat.pow 411 28)) q232 :);
                                                             have q234 : (Tropic.Lin.NN q7 q30 false q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 18))
                                                               (99 + 1)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 27)) (0 + 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 411 28)) (Tropic.Pack.spot (Nat.pow 411 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 21))) (Tropic.Pack.spot (Nat.pow 411 28))))) := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q26 _ q209) _ q233 :);
                                                             have q235 : False := (Tropic.Lin.finish q7 q30 false q26 true (Tropic.Pack.spot (Nat.pow 411 18)) (Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 18)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 27)) 1))))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 28)) (Tropic.Pack.spot (Nat.pow 411 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 21))) (Tropic.Pack.spot (Nat.pow 411 28)))) q234 99
                                                             (@Tropic.checked q7 q30 _ 411 rfl rfl) q185 :); (q235 :) :); have q237 : (¬q29 = 0) := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q236) q185 :);
                                                             have q238 : (Tropic.Mag.LB q7 q30 q130 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 28))))) := (Tropic.Mag.strong _ _ q130 _ _ _ (Tropic.spot_intro q7 q30 28 q29 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) q205 q237 :);
                                                             have q239 : (Tropic.Mag.LB q7 q30 q130 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 28))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 28)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 411 18))))))) := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q163 _ q238) _ (@Tropic.Mag.plus q7 q30 q130 _
                                                             (@Tropic.Mag.weak q7 q30 q130 q49 q17 _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 14 q15 411 rfl rfl)
                                                             (@Tropic.Step.promo_cmp q7 q17 q15 _ q120) q84 (Tropic.Mag.twoMark q7 q130)) _ (@Tropic.Mag.weak q7 q30 q130 q49 q26 _ (Tropic.spot_intro q7 q30 18 q26 411 rfl rfl) q29 _
                                                             (Tropic.spot_intro q7 q30 28 q29 411 rfl rfl) (Classical.byContradiction q236) q185 (Tropic.Mag.twoMark q7 q130))) :);
                                                             have q240 : (Tropic.Mag.Out q7 q130 q10) := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) q121 q14 _ (Tropic.Mag.plus _ _ _ _ q133 _ q239) (@Tropic.checked q7 q30 _ 411 rfl rfl) :);
                                                             have q243 : False := (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q240 q242) :); (q243 :) :);
                                                             have q245 : (Tropic.Lin.NN q7 q30 true q17 (bif true then Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 14)) else Tropic.Pack.spot
                                                               (Nat.pow 411 14))) := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 14 q15 411 rfl rfl) q244 :);
                                                             have q246 : (Tropic.Lin.NN q7 q30 true q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 0)) (Tropic.Pack.spot
                                                               (Nat.pow 411 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3))
                                                               (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 14))))) := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q119) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 14))) q245 :);
                                                             have q250 : (¬Tropic.Promo q7 true q17 q16 → False) := (fun (q117 : ¬Tropic.Promo q7 true q17 q16) =>
                                                             have q247 : (Tropic.Lin.NN q7 q30 true q17 (bif true then Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0)) else Tropic.Pack.spot
                                                               (Nat.pow 411 0))) := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 411 rfl rfl) q117 :);
                                                             have q248 : (Tropic.Lin.NN q7 q30 true q17 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) (Tropic.Pack.spot (Nat.pow 411 3)))) := (Tropic.Lin.plus _ _ _ _
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) q247 (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q93 q101) :);
                                                             have q249 : False := (Tropic.Lin.finish q7 q30 true q17 true (Tropic.Pack.spot (Nat.pow 411 2)) (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 0)) (Tropic.Pack.spot (Nat.pow 411 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 411 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) (Tropic.Pack.spot
                                                             (Nat.pow 411 3)))) (Tropic.Lin.plus _ _ _ _ _ q246 _ q248) 0 (@Tropic.checked q7 q30 _ 411 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q82 q17) (@And.left _ _
                                                             (@Slack_growth _))) :); (q249 :) :); have q251 : (Tropic.Cmp q7 2 q17 q16) := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q250) :);
                                                             have q253 : (Tropic.Mag.LB q7 q30 (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 411 2))))) := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q30 2 q17 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q16 411 rfl rfl) q251 q84
                                                             (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q255 : (Tropic.Mag.Out q7 (Scale.v G) (Scale.v G)) := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q30 0 q16 411 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 411 rfl rfl) q116 (Tropic.Step.cmp_link _ q49 _ _ q251 q84) _
                                                             (Tropic.Mag.plus _ _ _ _ q252 _ q253) q254 :); (Tropic.Mag.finish _ _ q255 :)
                                                           exact Classical.byContradiction q257)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
