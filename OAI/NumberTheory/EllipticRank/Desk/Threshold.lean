-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Desk.Carry
public import OAI.NumberTheory.EllipticRank.Desk.Request

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

lemma dim_enter (Y : z.total.Sub) : Carry Y.dim (z.enter Y).dim := z.line.dim_send Y

lemma leak_enter (Y Y' : z.total.Sub) : Carry (Y.leak Y') ((z.enter Y).leak (z.enter Y')) := by
  rw [Obj.Sub.leak,Obj.Sub.leak]
  simp only [enter,←Relay.send_inf]
  exact (z.dim_enter _).sub (z.dim_enter _)

lemma enter_attuned {Y : z.total.Sub} (h : z.ask.Sync Y) : z.lit.Attuned (z.enter Y) := by
  apply z.play
  · exact Carry.tiny (z.line.ht_send Y) h.1
  · intro i; apply Obj.Sub.leak_eq_zero.mp
    have r := z.runs_guard i
    unfold Relay.Runs at r
    rw [←r,enter,←Relay.send_image]
    exact (z.leak_enter _ _).tiny (h.2 i)

/-- Extension to the cold tape nuts-and-bolts. -/
abbrev extend (Y : z.total.Sub) : z.M.C.Zone z.M.w := (z.lit.spread (z.enter Y)).zone

theorem legal_extend : Legal z.extend := by unfold extend enter; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_zone J) (legal_auto (Marquee.hub (lit z)) J)) (Plot.app (Marquee.legal_spread (lit z) J) (Plot.app
  (Relay.legal_send (line z) J) a))

lemma extend_mono : Monotone z.extend := fun _ _ h =>
  Obj.Sub.zone_le.mpr (z.lit.spread_mono (z.line.send_mono h))

/-- Security gives synchronization of transferred-and-extended cut. -/
lemma extend_radix {Y} (h : z.ask.Sync (Y : z.total.Sub)) :
    RadixSync z.lit.grid z.lit.W (z.extend Y) :=
  (z.enter_attuned h).radix

lemma dim_extend (Y : z.total.Sub) : Carry Y.dim (z.M.mass (z.extend Y)) := by
  rw [extend,z.lit.spread_mass]
  exact z.dim_enter Y

/-- On secure cuts, high toll agrees with middle bill on extension. -/
lemma toll_carry {Y : z.total.Sub} (h : z.ask.Sync Y) (j : z.Tests) :
    Carry (z.toll (z.quote j) (z.order j) Y)
      (z.M.costCart (z.quote j) (z.order j) (z.extend Y)) := by
  have a := z.enter_attuned h
  rw [extend, ← Marquee.probe_eq (z.client j) a.full a.level]
  exact z.toll_corr (z.client j) (z.filled j) Y

set_option maxHeartbeats 4000000 in
lemma target_carry (j : z.Tests) :
    Carry (z.ask.target j) (z.M.G.res (z.M.target (z.quote j))) :=
  Carry.res z.zoom.le (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := (Playhouse.input z.toPlayhouse View.mid).G
                           let q3 := Params.target (M z).toParams (quote z j)
                           have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                           let q7 := Ej 0
                           let q8 := Tropic.Step.one q6
                           have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 17) q8) (@Iff.refl _) q4
                           let q10 := Scale.v (EjS 17)
                           have q11 := Tropic.Step.cmp_link q6 q10 (Ej 17) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                           let q13 := Scale.v q2
                           let q14 := Tropic.Step.cost q6 q10
                           have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q16 := Tropic.Op.sub q6 2 q13
                           let q17 := Slack 580000000
                           let q18 := q17⁻¹
                           let q19 := Tropic.Op.sub q6 q18 q3
                           let q20 := Slack 0
                           let q21 := Tropic.Op.sub q6 q17 q20
                           let q22 := Tropic.Op.sub q6 q3 q17
                           let q23 := Q 510000000
                           let q24 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 2 (fun h => q13)
                                                              (Tropic.fork q6 3 (fun h => q10) fun h => q16))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q8) (Tropic.fork q6 6 (fun h => Ej 17) fun h => q3)) (Tropic.fork q6 8 (fun h =>
                                                              Tropic.Step.cost q6 q7) (Tropic.fork q6 9 (fun h => q7) fun h => q19)))) (Tropic.fork q6 15 (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q21) fun h => q20) (Tropic.fork q6 13
                             (fun h => 2) (Tropic.fork q6 14 (fun h => q18) fun h => q17))) (Tropic.fork q6 18 (Tropic.fork q6 16 (fun h => q22) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 q20 q23) fun h => q23)) (Tropic.fork q6 19
                             (fun h => Tropic.Op.sub q6 q7 q23) (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q17) fun h => Tropic.Op.sub q6 q13 q10)))) }
                           have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q24 13 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                           have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 4 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 13 2 23 rfl rfl) (Tropic.Op.subRow q6 2 q13)
                           have q27 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                           have q29 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 2 q13) (Scale.two_le q2)
                           have q30 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q24 4 q16 23 rfl rfl) q29
                           have q33 := fun (q12 : ¬Tropic.Promo q6 true q8 q13) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 2 q13 23 rfl rfl) q12 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 2))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q30 :);
                             (Tropic.Lin.finish q6 q24 true q8 true (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.spot_intro q6 _ 5 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
                                (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 1 (@Tropic.checked q6 q24 _ 23 rfl rfl) (Tropic.Step.pos_one q6) :)
                           have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                           let q35 := Tropic.Step.two q6
                           have q36 := Tropic.spot_intro q6 q24 1 (Tropic.Step.cost q6 q13) 23 rfl rfl
                           have q37 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q7 q13)
                           have q38 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q6 q24 2 q13 23 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_link _ q35 _ _ q34 q11) q37
                           have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 1 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 _ (@Tropic.Mag.rootMark q6 _))) _ q38
                           have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl)
                           have q42 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q41)
                           have q45 := fun (q43 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q43)
                           have q50 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q18 _
                             (@Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (@Tropic.Op.subRow q6 q18 q3)))
                           have q52 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q41) 2
                           have q57 := fun (q53 : Tropic.Good q6 false false q17) => have q54 := (Iff.mpr (Tropic.Step.inv_good q6 q17 q18 rfl false false) q53 :); have q55 := (Iff.mp (Tropic.Step.inv_good q6 q17 q18 rfl true true)
                             (Tropic.Step.of_zero q6 q18 true q54) :); (@Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q17) (@And.left _ _ (@Slack_growth _)) q55 :)
                           have q58 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) rfl q57
                           have q59 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q58)
                           have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q17 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                           have q61 := Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) q60 q11
                           have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q24 8 _ 23 rfl rfl) (Tropic.Mag.rootMark q6 q7)
                           have q74 := Tropic.Mag.ofUnit _ _ q7 _ q41
                           have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) (Tropic.Op.subRow q6 q17 q20)
                           have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 17 _ 23 rfl rfl) q23 _ (@Tropic.spot_intro q6 q24 18 q23 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl)
                             (@Tropic.Op.subRow q6 q20 q23)) _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 19 _ 23 rfl rfl) q23 _ (@Tropic.spot_intro q6 q24 18 q23 23 rfl rfl) q7 _
                             (Tropic.spot_intro q6 q24 9 q7 23 rfl rfl) (@Tropic.Op.subRow q6 q7 q23)))
                           have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.radd q6 q24 q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q18 _
                             (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (@Tropic.Op.subRow q6 q18 q3)) _ (@Tropic.Lin.radd q6 q24 q22 _ (@Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q17 _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) q3 _
                             (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q17))) _ (Tropic.Lin.rzPlus _ _ _ q76 _ q77)
                           have q81 := fun (q79 : ¬Tropic.Good q6 true false q18) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q17) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                             (Tropic.Step.inv_good q6 q17 q18 rfl true true) (@Tropic.Step.sign_cover q6 q18 q79))
                           have q82 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (Classical.byContradiction q81)
                           have q83 := @Iff.mp _ (Tropic.Good q6 true true q19) (Tropic.Op.leSub q6 q18 q3) (@And.left _ _ (@MeshLaw.target _ (@mesh z) _ (@client z j)))
                           have q84 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q83
                           have q85 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q84
                           have q86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q78) _ q85
                           have q87 := @Iff.mp _ (Tropic.Good q6 true true q22) (Tropic.Op.leSub q6 q3 q17) (@And.right _ _ (@MeshLaw.target _ (@mesh z) _ (@client z j)))
                           have q88 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q87
                           have q89 := And.right (And.right (And.right (Slack_growth 0)))
                           have q90 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q20 q23)) (Tropic.Op.eqSub q6 q20 q23) q89
                           have q91 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q6 q24 17 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ true q90)
                           have q92 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q91
                           have q94 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q7 q23)) (Tropic.Op.eqSub q6 q7 q23) (And.left (And.right (Ej_trigger 0)))
                           have q95 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q6 q24 19 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q94)
                           have q99 := And.left (And.right (And.right (Slack_growth 580000000)))
                           have q100 := @Iff.mp _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 q17 q20) q99
                           have q111 := fun (q72 : Tropic.Cmp q6 q35 (Ej 17) q21) => have q102 := (fun (q98 : Tropic.Good q6 true false q21) => Tropic.Step.cmp_link _ _ _ _ q72 (Tropic.Step.cmp_z _ _ _ _ q9)
                             (Tropic.Step.sign_zero _ _ q98 q100) :); have q104 := (fun (q75 : ¬Tropic.Promo q6 true q21 q7) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 9 q7 23 rfl rfl) q75 :);
                             have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q93 (Tropic.Pack.spot (Nat.pow 23 19)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q86 _
                             (Tropic.Lin.plus _ _ _ _ _ q92 _ q96) :); (Tropic.Lin.finish q6 q24 true q21 false (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 19))))) q97 0 (@Tropic.checked q6 q24 _ 23 rfl rfl) q102 :) :); have q105 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104) :);
                             have q106 := (Tropic.Step.cmp_link _ _ _ _ q72 (Tropic.Step.cmp_z _ _ _ _ q9) :); have q107 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q6 q24 9 q7 23 rfl rfl) _ _
                             (@Tropic.spot_intro q6 q24 8 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_link _ q35 _ _ q105 q106) (Tropic.Mag.twoMark q6 q7) :); have q108 := (Tropic.Mag.plus _ _ _ _ q107 _
                             (@Tropic.Mag.plus q6 q24 q7 _ (@Tropic.Mag.weak q6 q24 q7 q35 _ _ (Tropic.spot_intro q6 q24 6 (Ej 17) 23 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) q72 (Tropic.Step.cmp_z _ _ _ _ q9)
                             (Tropic.Mag.twoMark q6 q7)) _ (@Tropic.Mag.weak q6 q24 q7 q35 q21 _ (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 9 q7 23 rfl rfl) q105 q106 (Tropic.Mag.twoMark q6 q7))) :);
                             have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q73) _ q108 :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 6
                             (Ej 17) 23 rfl rfl) q9 q11 _ q109 (@Tropic.checked q6 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :)
                           have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q22 _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q17 _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) q3 _
                             (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q17))) _ (@Tropic.Lin.rzNeg q6 q24 _ q76)
                           have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q18 _
                             (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (@Tropic.Op.subRow q6 q18 q3))) _ q113
                           have q118 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.radd q6 q24 q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q18 _
                             (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (@Tropic.Op.subRow q6 q18 q3)) _ (@Tropic.Lin.radd q6 q24 q22 _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q17 _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) q3 _
                             (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q17)))
                           have q121 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (Classical.byContradiction q81)
                           have q122 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q87
                           have q123 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q122
                           have q131 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
                           have q132 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q20 q8) (@Iff.refl _) (Slack_gap q131)
                           have q136 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))))) 23 rfl rfl
                           have q142 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q24 20 _ 23 rfl rfl) (Tropic.Mag.rootMark q6 q17)
                           have q143 := Tropic.Mag.ofUnit _ _ q17 _ q41
                           have q150 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.radd q6 q24 q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q18 _
                             (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (@Tropic.Op.subRow q6 q18 q3)) _ (@Tropic.Lin.radd q6 q24 q22 _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q17 _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) q3 _
                             (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q17)))
                           have q153 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) (Classical.byContradiction q81)
                           have q154 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q83
                           have q155 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q154
                           have q167 := fun (q148 : Tropic.Cmp q6 q35 q20 q22) => have q158 := (fun (q156 : Tropic.Good q6 true false q22) => Tropic.Step.cmp_link _ _ _ _ q148 (Tropic.Step.cmp_z _ _ _ _ q132)
                             (Tropic.Step.sign_zero _ _ q156 q87) :); have q160 := (fun (q149 : ¬Tropic.Cmp q6 q35 q22 q17) => have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) q149 :);
                             have q152 := (Tropic.Lin.plus _ _ _ _ _ q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q151 :); (Tropic.Lin.finish q6 q24 true q22 false (Tropic.Pack.spot (Nat.pow 23 16))
                             (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 7)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))
                             (Tropic.Lin.plus _ _ _ _ _ q152 _ q155) 0 (@Tropic.checked q6 q24 _ 23 rfl rfl) q158 :) :); have q161 := (Tropic.Step.cmp_link _ _ _ _ q148 (Tropic.Step.cmp_z _ _ _ _ q132) :);
                             have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) (Classical.byContradiction q160) q161 (Tropic.Mag.twoMark q6 q17) :);
                             have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q148 (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.twoMark q6 q17) :);
                             have q164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q24 q17 q35 q17 _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 20 _ 23 rfl rfl) (@Tropic.Step.cost_lb q6 q17) q57
                             (Tropic.Mag.twoMark q6 q17)) _ (Tropic.Mag.plus _ _ _ _ q162 _ q163) :); have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q143 _ q142) _ q164 :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q132 q11 _ q165 (@Tropic.checked q6 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q166 :)
                           have q168 := Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q24 16 q22 23 rfl rfl) q167
                           have q182 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ q26) _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 21 _ 23 rfl rfl) q10 _
                             (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q24 2 q13 23 rfl rfl) (@Tropic.Op.subRow q6 q13 q10)))
                           have q183 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ q25) _ q182
                           have q185 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q41)
                           have q188 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q6 q24 _ q26 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 21 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) q13 _
                             (Tropic.spot_intro q6 q24 2 q13 23 rfl rfl) (@Tropic.Op.subRow q6 q13 q10)))
                           have q189 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q188) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q30
                           have q191 := Tropic.spot_intro q6 q24 21 (Tropic.Op.sub q6 q13 q10) 23 rfl rfl
                           have q192 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 q10) rfl)
                           have q195 := fun (q187 : ¬Tropic.Promo q6 true q8 q10) => have q190 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) q187 :); have q193 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q191 q192) :);
                             (Tropic.Lin.finish q6 q24 true q8 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                                (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q193) 1 (@Tropic.checked q6 q24 _ 23 rfl rfl) (Tropic.Step.pos_one q6) :)
                           have q196 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q195)
                           have q207 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 q10) rfl)
                           have q209 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q195)
                           have q216 := fun (q214 : ¬Tropic.Good q6 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q214)
                           have q217 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) (Classical.byContradiction q216)
                           have q218 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q217 2
                           have q232 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) 23 rfl rfl
                           have q250 := fun (q1 : ¬Scale.Mod q2 q3) => have q65 := (fun (q51 : Tropic.Cmp q6 q35 q3 q18) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) _ _
                             (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) q51 (Tropic.Step.cmp_z q6 q13 q3 q8 q1) (Tropic.Mag.twoMark q6 q13) :); have q63 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q59) _
                             (Tropic.Mag.plus _ _ _ _ q61 _ q62) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q1 q11 _ q63
                             (@Tropic.checked q6 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) q65 :); have q70 := (fun
                             (q49 : ¬Tropic.Cmp q6 q35 q3 q19) => have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q49 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 14))) q66 (Tropic.Pack.spot (Nat.pow 23 10)) q67 :); (Tropic.Lin.finish q6 q24 false q3 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q68) 0 (@Tropic.checked q6 q24 _ 23 rfl rfl)
                             (Tropic.Step.cmp_z q6 q13 q3 q8 q1) :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) (Classical.byContradiction q70)
                             (Tropic.Step.cmp_z q6 q13 q3 q8 q1) (Tropic.Mag.twoMark q6 q13) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl)
                             (Classical.byContradiction q70) (Tropic.Step.cmp_z q6 q13 q3 q8 q1) (Tropic.Mag.twoMark q6 q17) :); have q126 := (fun (q124 : Tropic.Good q6 true false q19) => Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q70) (Tropic.Step.cmp_z q6 q13 q3 q8 q1) (Tropic.Step.sign_zero _ _ q124 q83) :); have q128 := (fun (q117 : ¬Tropic.Cmp q6 q35 q19 q17) =>
                             have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) q117 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q118 (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 15))) q119 :); (Tropic.Lin.finish q6 q24 true q19 false (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q123) 0 (@Tropic.checked q6 q24 _ 23 rfl rfl) q126 :) :);
                             have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) (Tropic.Step.cmp_z q6 q13 q3 q8 q1) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) _ _
                             (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) (Classical.byContradiction q128) q129 (Tropic.Mag.twoMark q6 q17) :); have q138 := (fun (q115 : Tropic.Cmp q6 q35 q20 q18) =>
                             have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) q115 (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.twoMark q6 q17) :);
                             have q134 := (Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.plus _ _ _ _ q130 _ q133) :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q24 q17 _ (@Tropic.Mag.times q6 q24 q17 _
                             (@Tropic.Mag.ofUnit q6 q24 q17 _ q41) 2) _ (@Tropic.Mag.plus q6 q24 q17 _ (@Tropic.Mag.strong q6 q24 q17 q13 q8 _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) q3 _
                             (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q1 q11) _ (@Tropic.Mag.ofUnit q6 q24 q17 _ (Tropic.Mag.negUnit _ _ _ q58)))) _ q134 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q132 q11 _ q135 q136 :); (Tropic.Mag.finish _ _ q137 :) :); have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                             (Tropic.spot_intro q6 q24 14 q18 23 rfl rfl) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q114) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q139 :);
                             have q146 := (fun (q141 : Tropic.Cmp q6 q35 q20 q19) => have q144 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q143 _ q142) _ (@Tropic.Mag.plus q6 q24 q17 _ (@Tropic.Mag.weak q6 q24 q17 q35 q17 _
                             (Tropic.spot_intro q6 q24 15 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 20 _ 23 rfl rfl) (@Tropic.Step.cost_lb q6 q17) q57 (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.plus q6 q24 q17 _ q130 _
                             (@Tropic.Mag.weak q6 q24 q17 q35 q20 _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q141 (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.twoMark q6 q17)))) :);
                             have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q132 q11 _ q144 (@Tropic.checked q6 q24 _ 23 rfl rfl) :);
                             (Tropic.Mag.finish _ _ q145 :) :); have q147 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q146 :); have q173 := (fun (q112 : ¬Tropic.Cmp q6 q35 q20 q21) =>
                             have q169 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) q112 :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q168 (Tropic.Pack.spot
                             (Nat.pow 23 11)) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q147 _ q170 :); (Tropic.Lin.finish q6 q24 true q20 true (Tropic.Pack.spot (Nat.pow 23 12))
                             (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
                             (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
                             (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Lin.plus _ _ _ _ _ q140 _ q171) 0 (@Tropic.checked q6 q24 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q20) (@And.left _ _
                             (Slack_growth 0))) :) :); have q174 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) (Tropic.Step.cmp_z _ _ _ _ q132) :); have q175 := (Tropic.Mag.strong _ _ q13 _ _ _
                             (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 6 (Ej 17) 23 rfl rfl) q111 q174 :); have q176 := (Tropic.Mag.plus _ _ _ _ q175 _ (@Tropic.Mag.plus q6 q24 q13 _
                             (@Tropic.Mag.strong q6 q24 q13 q35 q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q146 q129) _ (@Tropic.Mag.weak q6 q24 q13 q35 q20 _
                             (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) (Classical.byContradiction q173) (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.twoMark q6 q13))) :);
                             have q179 := (fun (q40 : Tropic.Cmp q6 q35 q14 q8) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) q40 q45
                             (Tropic.Mag.twoMark q6 q13) :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q14 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q42 _ q46) (@Tropic.checked q6 q24 _ 23 rfl rfl) :);
                             have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 6 (Ej 17) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q47 :);
                             have q177 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q71) _ q176 :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _
                             (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q1 q11 _ q177 (@Tropic.checked q6 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :) :); have q180 := (Tropic.Mag.weak _ _ _ q35 _ _
                             (Tropic.spot_intro q6 q24 0 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q179) q45 q37 :); have q186 := (Tropic.Mag.weak _ _ _ q35 _ _
                             (Tropic.spot_intro q6 q24 0 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q179) q45 (Tropic.Mag.twoMark q6 q7) :); have q202 := (fun
                             (q184 : Tropic.Cmp q6 q35 q10 q8) => have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) q184
                             (Tropic.Step.cmp_link _ q35 _ _ q196 q11) (Tropic.Mag.twoMark q6 q7) :); have q198 := (Tropic.Mag.plus _ _ _ _ q185 _ (Tropic.Mag.plus _ _ _ _ q186 _ q197) :); have q199 := (Tropic.Mag.forceMark _ _ _ _ _
                             (Tropic.spot_intro q6 q24 0 q14 23 rfl rfl) _ q198 (@Tropic.checked q6 q24 _ 23 rfl rfl) :); have q200 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 6 (Ej 17) 23 rfl rfl) _ _
                             (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q199 :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _
                             (Tropic.spot_intro q6 q24 6 (Ej 17) 23 rfl rfl) q9 q11 _ q200 (@Tropic.checked q6 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q201 :) :); have q203 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                             (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) q202 :); have q204 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q203 2 :); have q205 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true q10 _ q183) _ q204 :); have q211 := (fun (q181 : ¬Tropic.Cmp q6 q35 q10 q16) => have q206 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                             (Tropic.spot_intro q6 q24 4 q16 23 rfl rfl) q181 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q206 (Tropic.Pack.spot (Nat.pow 23 21))
                             (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q191 q207) :); (Tropic.Lin.finish q6 q24 true q10 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.times (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 21)))) (Tropic.Lin.plus _ _ _ _ _ q205 _ q208) 0
                             (@Tropic.checked q6 q24 _ 23 rfl rfl) q209 :) :); have q212 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 4 q16 23 rfl rfl)
                             (Classical.byContradiction q211) (Tropic.Step.cmp_link _ q35 _ _ q196 q11) q37 :); have q224 := (fun (q222 : Tropic.Good q6 true false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q211)
                             (Tropic.Step.cmp_link _ q35 _ _ q196 q11) (Tropic.Step.sign_zero _ _ q222 q29) :); have q226 := (fun (q213 : ¬Tropic.Cmp q6 q35 q16 q13) => have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                             (Tropic.spot_intro q6 q24 2 q13 23 rfl rfl) q213 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ q218 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q219 :); have q221 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q6 q24 _ q16 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)) _ q220 :); (Tropic.Lin.finish q6 q24 true q16 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q24 4 q16 23 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 23 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) q221 0 (@Tropic.checked q6 q24 _ 23 rfl rfl) q224 :) :); have q227 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q211)
                             (Tropic.Step.cmp_link _ q35 _ _ q196 q11) :); have q228 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 4 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q13 23 rfl rfl)
                             (Classical.byContradiction q226) q227 q37 :); have q229 := (Tropic.Mag.plus _ _ _ _ q180 _ (Tropic.Mag.plus _ _ _ _ q212 _ q228) :); have q230 := (Tropic.Mag.forceMark _ _ _ _ _
                             (@Tropic.spot_intro q6 _ 0 _ 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q229) (@Tropic.checked q6 q24 _ 23 rfl rfl) :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 6
                             (Ej 17) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q9) q230 :); have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q24 6 (Ej 17) 23 rfl rfl) q9 q11 _ q231 q232 :); have q240 := (fun (q238 : Tropic.Good q6 true false q21) => Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q173) (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Step.sign_zero _ _ q238 q100) :); have q242 := (fun (q234 : ¬Tropic.Promo q6 true q21 q7) =>
                             have q235 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 9 q7 23 rfl rfl) q234 :); have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q235
                             (Tropic.Pack.spot (Nat.pow 23 19)) q95 :); have q237 := (Tropic.Lin.plus _ _ _ _ _ q86 _ (Tropic.Lin.plus _ _ _ _ _ q92 _ q236) :); (Tropic.Lin.finish q6 q24 true q21 false (Tropic.Pack.spot (Nat.pow 23 11))
                             (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
                             (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 19))))) q237 0 (@Tropic.checked q6 q24 _ 23 rfl rfl) q240 :) :);
                             have q243 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q242) :); have q244 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q6 q24 9 q7 23 rfl rfl) _ _
                             (@Tropic.spot_intro q6 q24 8 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_link _ q35 _ _ q243 q174) q37 :); have q245 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ q7 _
                             (@Tropic.spot_intro q6 q24 8 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q13 (@Tropic.Mag.rootMark q6 _))) _ q244 :); have q246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ q41) _ q245 :);
                             have q247 := (Tropic.Mag.plus _ _ _ _ q246 _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.weak q6 q24 _ q35 q3 _ (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q19 _
                             (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z q6 q13 q3 q8 q1) q37) _ (@Tropic.Mag.weak q6 q24 _ q35 q21 _ (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl) q7 _
                             (Tropic.spot_intro q6 q24 9 q7 23 rfl rfl) q243 q174 q37)) _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.strong q6 q24 _ q35 q19 _ (Tropic.spot_intro q6 q24 10 q19 23 rfl rfl) q20 _
                             (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q146 q129) _ (@Tropic.Mag.weak q6 q24 _ q35 q20 _ (Tropic.spot_intro q6 q24 12 q20 23 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 11 q21 23 rfl rfl)
                             (Classical.byContradiction q173) (Tropic.Step.cmp_z _ _ _ _ q132) q37))) :); have q248 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q8 23 rfl rfl) _ _
                             (Tropic.spot_intro q6 q24 7 q3 23 rfl rfl) q1 q11 _ q247 (@Tropic.checked q6 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q233 q248) :)
                           exact Classical.byContradiction q250))

variable {Y Y' : z.total.Sub}
variable (h : z.ask.Sync Y) (h' : z.ask.Sync Y') (le : Y ≤ Y')

/-- Rebase endpoints from two ordered secure cuts. -/
def span : Span z.M where
  L := z.extend Y
  U := z.extend Y'
  le := z.extend_mono le
  syncL := (z.extend_radix h).toSync
  syncU := (z.extend_radix h').toSync

lemma amount_carry : Carry (Y'.dim - Y.dim) (z.span h h' le).amount :=
  (z.dim_extend _).sub (z.dim_extend _)

private lemma fees {R : Type*} [CommRing R] (F a b r x y : R) :
    (F - b - r * y) - (F - a - r * x) = (a - b) - r * (y-x) := by ring

set_option maxHeartbeats 4000000 in
/-- Price gain agrees with rebasing gain. -/
lemma gain_carry (j : z.Tests) :
    Carry (z.ask.price j Y' - z.ask.price j Y) ((z.span h h' le).gain (z.quote j) (z.order j)) := by
  have rate : Carry (z.ask.rate j) (z.M.G.res (z.quote j).floor) :=
    Carry.res z.zoom.le (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := Quote.floor (quote z j)
                             have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Ej 0
                             let q7 := Tropic.Step.one q5
                             have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 17) q7) (@Iff.refl _) q3
                             let q9 := Scale.v (EjS 17)
                             have q10 := Tropic.Step.cmp_link q5 q9 (Ej 17) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                             let q12 := Scale.v (Playhouse.input z.toPlayhouse View.mid).G
                             let q13 := Tropic.Step.cost q5 q9
                             have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q15 := Tropic.Op.sub q5 2 q12
                             let q16 := Slack 580000000
                             let q17 := Slack 0
                             let q18 := Tropic.Op.sub q5 q16 q17
                             let q19 := Tropic.Op.sub q5 2 q9
                             let q20 := Q 510000000
                             let q21 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 2 (fun h => q12)
                                                                (Tropic.fork q5 3 (fun h => q9) fun h => q15))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q7) fun h => Ej 17) (Tropic.fork q5 7 (fun h => q2) (Tropic.fork q5 8 (fun h =>
                                                                Tropic.Step.cost q5 q6) fun h => q6)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q16) fun h => q18) (Tropic.fork q5 12 (fun h => q17)
                               (Tropic.fork q5 13 (fun h => 2) fun h => Tropic.Op.sub q5 q12 q9))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => q19) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 q2 q16) fun h =>
                               Tropic.Op.sub q5 q17 q20)) (Tropic.fork q5 18 (fun h => q20) (Tropic.fork q5 19 (fun h => Tropic.Op.sub q5 q6 q20) fun h => Tropic.Step.cost q5 q16)))) }
                             have q22 := Tropic.spot_intro q5 q21 14 (Tropic.Op.sub q5 q12 q9) 15 rfl rfl
                             have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q12 15 rfl rfl) (Tropic.Op.subRow q5 q12 q9)
                             have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 15 q19 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 13 2 15 rfl rfl) (Tropic.Op.subRow q5 2 q9)
                             have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
                             have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 13 _ 15 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 5 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ q25
                             have q29 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 q9) rfl)
                             have q30 := @Iff.mp _ (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (EjS 17))
                             have q31 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q21 15 q19 15 rfl rfl) q30
                             have q32 := Tropic.Lin.plus q5 q21 true q7 (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q31
                             have q34 := fun (q11 : ¬Tropic.Promo q5 true q7 q12) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q12 15 rfl rfl) q11 :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.ofZero _ _ true q7 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q27 :);
                               (Tropic.Lin.finish q5 q21 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q5 _ 5 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
                                  (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 1 (@Tropic.checked q5 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                             have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
                             let q36 := Tropic.Step.two q5
                             have q37 := Tropic.spot_intro q5 q21 1 (Tropic.Step.cost q5 q12) 15 rfl rfl
                             have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q6 q12)
                             have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q21 2 q12 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_link _ q36 _ _ q35 q10) q38
                             have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))) _ q39
                             have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl)
                             have q43 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q42)
                             have q46 := fun (q44 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q44)
                             have q52 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q16)) (Tropic.Op.leSub q5 q2 q16) (@And.right _ _ (@MeshLaw.floor _ (@mesh z) _ (@client z j)))
                             have q53 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl) q52
                             have q63 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q21 8 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 q6)
                             have q64 := Tropic.Mag.ofUnit _ _ q6 _ q42
                             have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) (Tropic.Op.subRow q5 q16 q17)
                             have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 17 _ 15 rfl rfl) q20 _ (@Tropic.spot_intro q5 q21 18 q20 15 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl)
                               (@Tropic.Op.subRow q5 q17 q20)) _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 19 _ 15 rfl rfl) q20 _ (@Tropic.spot_intro q5 q21 18 q20 15 rfl rfl) q6 _
                               (Tropic.spot_intro q5 q21 9 q6 15 rfl rfl) (@Tropic.Op.subRow q5 q6 q20)))
                             have q68 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67)
                             have q71 := fun (q69 : ¬Tropic.Good q5 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q16) (@And.left _ _ (@Slack_growth _))
                               (Tropic.Step.sign_cover _ _ q69)
                             have q72 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) (Classical.byContradiction q71)
                             have q73 := Tropic.Lin.plus _ _ _ _ _ q68 (Tropic.Pack.spot (Nat.pow 15 10)) q72
                             have q74 := And.right (And.right (And.right (Slack_growth 0)))
                             have q75 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q17 q20)) (Tropic.Op.eqSub q5 q17 q20) q74
                             have q76 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q5 q21 17 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q75)
                             have q78 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q6 q20)) (Tropic.Op.eqSub q5 q6 q20) (And.left (And.right (Ej_trigger 0)))
                             have q79 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q5 q21 19 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q78)
                             have q83 := And.left (And.right (And.right (Slack_growth 580000000)))
                             have q84 := @Iff.mp _ (Tropic.Good q5 true true q18) (Tropic.Op.leSub q5 q16 q17) q83
                             have q95 := fun (q62 : Tropic.Cmp q5 q36 (Ej 17) q18) => have q86 := (fun (q82 : Tropic.Good q5 true false q18) => Tropic.Step.cmp_link _ _ _ _ q62 (Tropic.Step.cmp_z _ _ _ _ q8)
                               (Tropic.Step.sign_zero _ _ q82 q84) :); have q88 := (fun (q65 : ¬Tropic.Promo q5 true q18 q6) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q6 15 rfl rfl) q65 :);
                               have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q77 (Tropic.Pack.spot (Nat.pow 15 19)) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 17))) q76 _ q80 :); (Tropic.Lin.finish q5 q21 true q18 false (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 15 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.spot (Nat.pow 15 19))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q81) 0
                               (@Tropic.checked q5 q21 _ 15 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88) :); have q90 := (Tropic.Step.cmp_link _ _ _ _ q62 (Tropic.Step.cmp_z _ _ _ _ q8) :);
                               have q91 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q21 9 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_link _ q36 _ _ q89 q90)
                               (Tropic.Mag.twoMark q5 q6) :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q5 q21 q6 _ (@Tropic.Mag.weak q5 q21 q6 q36 _ _ (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) q18 _
                               (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q21 q6 q36 q18 _ (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) q6 _
                               (Tropic.spot_intro q5 q21 9 q6 15 rfl rfl) q89 q90 (Tropic.Mag.twoMark q5 q6))) :); have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q63) _ q92 :);
                               have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) q8 q10 _ q93 (@Tropic.checked q5 q21 _ 15 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q94 :)
                             have q98 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q21 20 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 q16)
                             have q99 := Tropic.Mag.ofUnit _ _ q16 _ q42
                             have q102 := fun (q100 : Tropic.Good q5 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q16) (@And.left _ _ (Slack_growth 580000000))
                               (Tropic.Step.of_zero q5 q16 true q100)
                             have q103 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 20 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q16) q102 (Tropic.Mag.twoMark q5 q16)
                             have q104 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
                             have q105 := @Iff.mp _ (¬Tropic.Cmp q5 q16 q17 q7) (@Iff.refl _) (Slack_gap q104)
                             have q108 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))))) 15 rfl rfl
                             have q110 := fun (q97 : Tropic.Cmp q5 q36 q17 q16) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) q97
                               (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q5 q16) :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q99 _ q98) _ (Tropic.Mag.plus _ _ _ _ q103 _ q106) :);
                               have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) q105 q10 _ q107 q108 :); (Tropic.Mag.finish _ _ q109 :)
                             have q111 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) q110
                             have q116 := fun (q96 : ¬Tropic.Cmp q5 q36 q17 q18) => have q112 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) q96 :); have q113 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q111 (Tropic.Pack.spot (Nat.pow 15 11)) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q17 _
                               (@Tropic.Lin.rzNeg q5 q21 _ q66)) _ q113 :); (Tropic.Lin.finish q5 q21 true q17 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.spot (Nat.pow 15 11)))) q114 0
                                                                               (@Tropic.checked q5 q21 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q17) (@And.left _ _ (Slack_growth 0))) :)
                             have q117 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q105)
                             have q118 := Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) q95 q117
                             have q119 := Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q5 q21 q12 _ (@Tropic.Mag.strong q5 q21 q12 q36 q16 _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) q17 _
                               (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) q110 q102) _ (@Tropic.Mag.weak q5 q21 q12 q36 q17 _ (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) q18 _ (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl)
                               (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q5 q12)))
                             have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q15 _ (Tropic.spot_intro q5 q21 4 q15 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q21 2 q12 15 rfl rfl) _ _
                               (Tropic.spot_intro q5 q21 13 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ (Tropic.Lin.rzNeg _ _ _ q23)
                             have q126 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (Tropic.spot_intro q5 q21 13 2 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) 1 2
                               (@Tropic.Op.castRow q5 2))) _ q125
                             have q128 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q42)
                             have q131 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (Tropic.spot_intro q5 q21 13 2 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) 1 2
                               (@Tropic.Op.castRow q5 2)) _ q24)
                             have q135 := fun (q130 : ¬Tropic.Promo q5 true q7 q9) => have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) q130 :); have q133 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q31 :);
                               (Tropic.Lin.finish q5 q21 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q131 _ q133) 1 (@Tropic.checked q5 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                             have q136 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135)
                             have q148 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q135)
                             have q153 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (Tropic.spot_intro q5 q21 13 2 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) 1 2
                               (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 q15 _ (Tropic.spot_intro q5 q21 4 q15 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q21 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 13 2 15 rfl rfl)
                               (@Tropic.Op.subRow q5 _ q12)))
                             have q156 := fun (q154 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q154)
                             have q157 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) (Classical.byContradiction q156)
                             have q158 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q157 2
                             have q172 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                             have q180 := fun (q178 : Tropic.Good q5 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Step.sign_zero _ _ q178 q84)
                             have q182 := fun (q174 : ¬Tropic.Promo q5 true q18 q6) => have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q6 15 rfl rfl) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q175 (Tropic.Pack.spot (Nat.pow 15 19)) q79 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))) q76 _ q176 :);
                               (Tropic.Lin.finish q5 q21 true q18 false (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 15 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.spot (Nat.pow 15 19))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q177) 0
                                  (@Tropic.checked q5 q21 _ 15 rfl rfl) q180 :)
                             have q183 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q182)
                             have q184 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q21 9 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_link _ q36 _ _ q183 q117) q38
                             have q185 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q6 _ (@Tropic.spot_intro q5 q21 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 q12 (@Tropic.Mag.rootMark q5 _))) _ q184
                             have q186 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ q42) _ q185
                             have q190 := fun (q1 : ¬Scale.Mod (Playhouse.input z.toPlayhouse View.mid).G q2) => have q58 := (fun (q56 : Tropic.Good q5 true true q2) => have q57 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _
                               (@MeshLaw.floor _ (@mesh z) _ (@client z j))) q56 :); (Tropic.Step.cmp_z q5 q12 q2 q7 q1 q57 :) :); have q60 := (fun (q50 : ¬Tropic.Cmp q5 q36 q2 q16) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                               (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) q50 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q53 :);
                               have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q2 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) q2 _
                               (Tropic.spot_intro q5 q21 7 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q16))) _ q54 :); (Tropic.Lin.finish q5 q21 true q2 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q21 7 q2 15 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) q55 0 (@Tropic.checked q5 q21 _ 15 rfl rfl) q58 :) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q5 q21 7 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) (Classical.byContradiction q60) (Tropic.Step.cmp_z q5 q12 q2 q7 q1) (Tropic.Mag.twoMark q5 q12) :); have q122 := (fun
                               (q41 : Tropic.Cmp q5 q36 q13 q7) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) q41 q46 (Tropic.Mag.twoMark q5 q12) :);
                               have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q13 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47) (@Tropic.checked q5 q21 _ 15 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q48 :); have q120 := (Tropic.Mag.plus _ _ _ _
                               (Tropic.Mag.plus _ _ _ _ q49 _ q61) _ q119 :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q2 15 rfl rfl) q1 q10 _ q120
                               (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :) :); have q123 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q21 0 q13 15 rfl rfl) _ _
                               (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q122) q46 q38 :); have q129 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q21 0 q13 15 rfl rfl) _ _
                               (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q122) q46 (Tropic.Mag.twoMark q5 q6) :); have q142 := (fun (q127 : Tropic.Cmp q5 q36 q9 q7) => have q137 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) q127 (Tropic.Step.cmp_link _ q36 _ _ q136 q10) (Tropic.Mag.twoMark q5 q6) :);
                               have q138 := (Tropic.Mag.plus _ _ _ _ q128 _ (Tropic.Mag.plus _ _ _ _ q129 _ q137) :); have q139 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q13 15 rfl rfl) _ q138
                               (@Tropic.checked q5 q21 _ 15 rfl rfl) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                               (Tropic.Step.cmp_z _ _ _ _ q8) q139 :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) q8 q10 _ q140
                               (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q141 :) :); have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) q142 :);
                               have q144 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q143 2 :); have q145 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q126) _ q144 :);
                               have q150 := (fun (q124 : ¬Tropic.Cmp q5 q36 q9 q15) => have q146 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q21 4 q15 15 rfl rfl) q124 :); have q147 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.spot (Nat.pow 15 4)) q146 (Tropic.Pack.spot (Nat.pow 15 14)) (@Tropic.Lin.ofGood q5 q21 _ q9 _ _ _ q22 q29) :); (Tropic.Lin.finish q5 q21 true q9 true (Tropic.Pack.spot (Nat.pow 15 3))
                               (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 14))))
                               (Tropic.Lin.plus _ _ _ _ _ q145 _ q147) 0 (@Tropic.checked q5 q21 _ 15 rfl rfl) q148 :) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q9 15 rfl rfl) _ _
                               (Tropic.spot_intro q5 q21 4 q15 15 rfl rfl) (Classical.byContradiction q150) (Tropic.Step.cmp_link _ q36 _ _ q136 q10) q38 :); have q164 := (fun (q161 : Tropic.Good q5 true false q15) =>
                               have q162 := (Tropic.Step.sign_zero _ _ q161 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q12) (@Scale.two_le _)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q150)
                               (Tropic.Step.cmp_link _ q36 _ _ q136 q10) q162 :) :); have q166 := (fun (q152 : ¬Tropic.Cmp q5 q36 q15 q12) => have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                               (Tropic.spot_intro q5 q21 2 q12 15 rfl rfl) q152 :); have q160 := (Tropic.Lin.plus _ _ _ _ _ q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q159 :); (Tropic.Lin.finish q5 q21 true q15 false
                               (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q21 4 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q160) 0
                               (@Tropic.checked q5 q21 _ 15 rfl rfl) q164 :) :); have q167 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q150) (Tropic.Step.cmp_link _ q36 _ _ q136 q10) :);
                               have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q12 15 rfl rfl) (Classical.byContradiction q166) q167 q38 :);
                               have q169 := (Tropic.Mag.plus _ _ _ _ q123 _ (Tropic.Mag.plus _ _ _ _ q151 _ q168) :); have q170 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl) _
                               (Tropic.Mag.plus _ _ _ _ q40 _ q169) (@Tropic.checked q5 q21 _ 15 rfl rfl) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) _ _
                               (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q8) q170 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) _ _
                               (Tropic.spot_intro q5 q21 6 (Ej 17) 15 rfl rfl) q8 q10 _ q171 q172 :); have q187 := (Tropic.Mag.plus _ _ _ _ q186 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q36 q2 _
                               (Tropic.spot_intro q5 q21 7 q2 15 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) (Classical.byContradiction q60) (Tropic.Step.cmp_z q5 q12 q2 q7 q1) q38) _ (@Tropic.Mag.weak q5 q21 _ q36 q18 _
                               (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 9 q6 15 rfl rfl) q183 q117 q38)) _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.strong q5 q21 _ q36 q16 _
                               (Tropic.spot_intro q5 q21 10 q16 15 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) q110 q102) _ (@Tropic.Mag.weak q5 q21 _ q36 q17 _ (Tropic.spot_intro q5 q21 12 q17 15 rfl rfl) q18 _
                               (Tropic.spot_intro q5 q21 11 q18 15 rfl rfl) (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q105) q38))) :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q5 q21 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q2 15 rfl rfl) q1 q10 _ q187 (@Tropic.checked q5 q21 _ 15 rfl rfl) :);
                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q173 q188) :)
                             exact Classical.byContradiction q190))
  rw [z.price,z.price,fees]
  exact ((z.toll_carry h j).sub (z.toll_carry h' j)).sub (rate.mul (z.amount_carry h h' le))

set_option maxHeartbeats 4000000 in
private lemma compare_fee {x y : View.high.level.R} {g : View.mid.level.R}
    (a : Carry (y-x) g) (b : 0 ≤ₐ[Ej 12] g.val) :
    x.val ≤ₐ[feeScale.v] y.val := by
  unfold Carry at a; (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q5 := Scale.v (View.level View.mid)
                      let q6 := Tropic.Op.sub q3 2 q5
                      let q7 := Tropic.Step.one q3
                      let q8 := Tropic.Step.cost q3 (Scale.v feeScale)
                      let q9 := Scale.v (EjS 17)
                      let q10 := Tropic.Step.cost q3 q9
                      let q11 := max (Scale.R.val x - Scale.R.val y) 0
                      let q12 := Tropic.Op.sub q3 q11 (Tropic.Step.zero q3)
                      let q13 := Ej 12
                      let q14 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 12 (Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => 2) (Tropic.fork q3 1 (fun h => q7) fun h => q6)) (Tropic.fork q3 3 (fun h => q5)
                                                         (Tropic.fork q3 4 (fun h => q8) fun h => Scale.v feeScale))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q10) (Tropic.fork q3 7 (fun h => Tropic.Step.cost q3 q5) fun h => q9))
                                                         (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => Ej 17) fun h => Scale.R.val (y - x) - Scale.R.val g) (Tropic.fork q3 11 (fun h => q11) fun h => q12)))) (Tropic.fork q3 19
                        (Tropic.fork q3 15 (Tropic.fork q3 13 (fun h => q13) (Tropic.fork q3 14 (fun h => Tropic.Step.cost q3 q13) fun h => Scale.R.val x - Scale.R.val y)) (Tropic.fork q3 17 (Tropic.fork q3 16 (fun h => Scale.R.val y)
                        fun h => Scale.R.val x) (Tropic.fork q3 18 (fun h => Tropic.Op.sub q3 q11 (Scale.R.val x - Scale.R.val y)) fun h => Tropic.Step.zero q3))) (Tropic.fork q3 22 (Tropic.fork q3 20 (fun h =>
                        Scale.R.val y - Scale.R.val x) (Tropic.fork q3 21 (fun h => Scale.R.val g) fun h => 0 - Scale.R.val g)) (Tropic.fork q3 24 (Tropic.fork q3 23 (fun h => Tropic.Op.sub q3 (max (0 - Scale.R.val g) 0)
                        (0 - Scale.R.val g)) fun h => max (0 - Scale.R.val g) 0) (Tropic.fork q3 25 (fun h => Tropic.Op.sub q3 2 (Scale.v feeScale)) fun h => Tropic.Op.sub q3 q5 q9)))) }
                      have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q14 0 2 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _ (Tropic.Op.castRow q3 2)
                      have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q14 2 q6 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 3 q5 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 0 2 21 rfl rfl) (Tropic.Op.subRow q3 2 q5)
                      have q17 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                      have q20 := fun (q18 : ¬Tropic.Good q3 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q18)
                      have q21 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (Classical.byContradiction q20)
                      have q22 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 1)) q21 2
                      let q24 := Tropic.Step.two q3
                      have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                      have q26 := @Iff.mp _ (¬Tropic.Cmp q3 (Ej 17) (Ej 50) q7) (@Iff.refl _) q25
                      have q27 := Tropic.Step.cmp_link q3 (Scale.v (EjS 50)) (Ej 50) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q26)
                      have q28 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 17 rfl)
                      have q29 := @Iff.mp _ (¬Tropic.Cmp q3 q13 (Ej 17) q7) (@Iff.refl _) q28
                      have q30 := Tropic.spot_intro q3 q14 7 (Tropic.Step.cost q3 q5) 21 rfl rfl
                      have q31 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 q13 q5) (Ej 10))
                      have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                      have q35 := @Iff.mp _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 2 q5) (Scale.two_le (View.level View.mid))
                      have q36 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q14 2 q6 21 rfl rfl) q35
                      have q40 := fun (q33 : ¬Tropic.Promo q3 true q7 q5) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q14 3 q5 21 rfl rfl) q33 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 21 3))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q14 _ q7 _
                        (Tropic.Lin.rzPlus _ _ _ q15 _ q16)) _ q37 :); (Tropic.Lin.finish q3 q14 true q7 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) q38 1 (@Tropic.checked q3 q14 _ 21 rfl rfl)
                                                                          (Tropic.Step.pos_one q3) :)
                      have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                      have q42 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 q13 q5) (Ej 10))
                      have q43 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q14 3 q5 21 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q3 q5) (Tropic.Step.cmp_link _ q24 _ _ q41 q27) q42
                      have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q30 q32) _ q43
                      have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl)
                      have q47 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q46)
                      have q50 := fun (q48 : Tropic.Good q3 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q48)
                      have q55 := fun (q45 : Tropic.Cmp q3 q24 q10 q7) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 6 q10 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) q45 q50
                        (Tropic.Mag.twoMark q3 q13) :); have q52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q14 6 q10 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q51) (@Tropic.checked q3 q14 _ 21 rfl rfl) :);
                        have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 9 (Ej 17) 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q29) q52 :);
                        have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 9 (Ej 17) 21 rfl rfl) q29 q27 _ q53 (@Tropic.checked q3 q14 _ 21 rfl rfl) :);
                        (Tropic.Mag.finish _ _ q54 :)
                      have q56 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q14 6 q10 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) (Tropic.Step.cost_ub _ _ q55) q50 q42
                      have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ q16) _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 26 _ 21 rfl rfl) q9 _
                        (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) q5 _ (Tropic.spot_intro q3 q14 3 q5 21 rfl rfl) (@Tropic.Op.subRow q3 q5 q9)))
                      have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ q15) _ q58
                      have q61 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q14 6 q10 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) (Tropic.Step.cost_ub _ _ q55) q50 (Tropic.Mag.twoMark q3 q13)
                      have q63 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzPlus q3 q14 _ q16 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 26 _ 21 rfl rfl) q9 _ (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) q5 _
                        (Tropic.spot_intro q3 q14 3 q5 21 rfl rfl) (@Tropic.Op.subRow q3 q5 q9)))
                      have q64 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q63) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q36
                      have q66 := Tropic.spot_intro q3 q14 26 (Tropic.Op.sub q3 q5 q9) 21 rfl rfl
                      have q67 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q9) rfl)
                      have q70 := fun (q62 : ¬Tropic.Promo q3 true q7 q9) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) q62 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 21 8))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 26))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q66 q67) :);
                        (Tropic.Lin.finish q3 q14 true q7 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                           (Tropic.Pack.spot (Nat.pow 21 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                           (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 26)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 21 26))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) 1 (@Tropic.checked q3 q14 _ 21 rfl rfl) (Tropic.Step.pos_one q3) :)
                      have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
                      have q77 := fun (q60 : Tropic.Cmp q3 q24 q9 q7) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) q60
                        (Tropic.Step.cmp_link _ q24 _ _ q71 q27) (Tropic.Mag.twoMark q3 q13) :); have q73 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q61 _ q72) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _
                        (Tropic.spot_intro q3 q14 6 q10 21 rfl rfl) _ q73 (@Tropic.checked q3 q14 _ 21 rfl rfl) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 9 (Ej 17) 21 rfl rfl) _ _
                        (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q29) q74 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _
                        (Tropic.spot_intro q3 q14 9 (Ej 17) 21 rfl rfl) q29 q27 _ q75 (@Tropic.checked q3 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
                      have q78 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) q77
                      have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) q78 2
                      have q80 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q59) _ q79
                      have q82 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q9) rfl)
                      have q84 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q70)
                      have q86 := fun (q57 : ¬Tropic.Cmp q3 q24 q9 q6) => have q81 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q3 q14 2 q6 21 rfl rfl) q57 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                        (Nat.pow 21 2)) q81 (Tropic.Pack.spot (Nat.pow 21 26)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q66 q82) :);
                        (Tropic.Lin.finish q3 q14 true q9 true (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 26))
                           (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 26)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q83) 0 (@Tropic.checked q3 q14 _ 21 rfl rfl) q84 :)
                      have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 8 q9 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 2 q6 21 rfl rfl) (Classical.byContradiction q86) (Tropic.Step.cmp_link _ q24 _ _ q71 q27) q42
                      have q92 := Tropic.checked q3 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) 21 rfl rfl
                      have q94 := Tropic.spot_intro q3 q14 10 (Scale.R.val (y - x) - Scale.R.val g) 21 rfl rfl
                      have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 15 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 16 _ 21 rfl rfl) _ _
                        (@Tropic.spot_intro q3 q14 17 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 18 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 15 _ 21 rfl rfl) q11 _
                        (@Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (@Tropic.Op.subRow q3 q11 _))
                      have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 20 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 17 _ 21 rfl rfl) _ _
                        (@Tropic.spot_intro q3 q14 16 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ q94 _ _ (@Tropic.spot_intro q3 q14 21 _ 21 rfl rfl) _ _
                        (@Tropic.spot_intro q3 q14 20 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                      have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 19 _ 21 rfl rfl) q11 _
                        (@Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (@Tropic.Op.subRow q3 q11 _))) _ q97
                      have q99 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q98)
                      have q100 := Tropic.spot_intro q3 q14 19 (Tropic.Step.zero q3) 21 rfl rfl
                      have q101 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                      have q102 := Tropic.Lin.plus _ _ _ _ _ q99 (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q100 q101)
                      have q104 := Tropic.Lin.ofGood _ _ false q11 true _ _ q100 rfl
                      have q116 := Tropic.spot_intro q3 q14 21 (Scale.R.val g) 21 rfl rfl
                      have q118 := Tropic.spot_intro q3 q14 14 (Tropic.Step.cost q3 q13) 21 rfl rfl
                      have q119 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 12 rfl)
                      have q120 := @Iff.mp _ (¬Tropic.Cmp q3 (Ej 10) q13 q7) (@Iff.refl _) q119
                      have q121 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Ej 10) q13)
                      have q122 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q14 13 q13 21 rfl rfl) _ _ q118 (Tropic.Step.cost_lb q3 q13) (Tropic.Step.cmp_z _ _ _ _ q120) q121
                      have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q14 _ q13 _ (@Tropic.spot_intro q3 q14 14 _ 21 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q13 (@Tropic.Mag.rootMark q3 _))) _ q122
                      have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ q46) _ q123
                      have q125 := Tropic.checked q3 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))))) 21 rfl rfl
                      have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 13 q13 21 rfl rfl) q120 q27 _ q124 q125
                      have q127 := Tropic.spot_intro q3 q14 24 (max (0 - Scale.R.val g) 0) 21 rfl rfl
                      have q129 := Tropic.spot_intro q3 q14 22 (0 - Scale.R.val g) 21 rfl rfl
                      have q130 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Scale.R.val g)
                      have q131 := Tropic.Lin.radd _ _ _ _ q129 _ _ q116 _ _ q100 q130
                      have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 23 _ 21 rfl rfl) _ _ q129 _ _ q127 (@Tropic.Op.subRow q3 _ _)))
                      have q133 := Tropic.Lin.ofZero _ _ true (Scale.R.val g) _ q132
                      have q134 := Tropic.Lin.ofGood _ _ _ (Scale.R.val g) _ _ _ q100 q101
                      have q135 := Tropic.Lin.plus _ _ _ _ _ q133 (Tropic.Pack.spot (Nat.pow 21 19)) q134
                      have q136 := Tropic.Op.maxX q3 (0 - Scale.R.val g) (Tropic.Step.zero q3)
                      have q137 := Tropic.Lin.ofGood _ _ true (Scale.R.val g) false _ _ (@Tropic.spot_intro q3 q14 23 _ 21 rfl rfl) q136
                      have q149 := Tropic.spot_intro q3 q14 5 (Scale.v feeScale) 21 rfl rfl
                      have q153 := fun (q151 : Tropic.Good q3 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q151)
                      have q175 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q3 q14 _ q15 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 25 _ 21 rfl rfl) _ _ q149 _ _ (Tropic.spot_intro q3 q14 0 2 21 rfl rfl)
                        (@Tropic.Op.subRow q3 _ _)))
                      have q176 := Tropic.spot_intro q3 q14 25 (Tropic.Op.sub q3 2 (Scale.v feeScale)) 21 rfl rfl
                      have q177 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v feeScale))) (Tropic.Op.leSub q3 2 (Scale.v feeScale)) (Scale.two_le (EjS 10))
                      have q180 := fun (q174 : ¬Tropic.Promo q3 true q7 (Scale.v feeScale)) => have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q149 q174)
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 25))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q176 q177) :);
                        (Tropic.Lin.finish q3 q14 true q7 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 21 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 25)) (Tropic.Pack.spot (Nat.pow 21 5)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 25)))))
                           (Tropic.Lin.plus _ _ _ _ _ q175 _ q178) 1 (@Tropic.checked q3 q14 _ 21 rfl rfl) (Tropic.Step.pos_one q3) :)
                      have q181 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180)
                      have q182 := Tropic.Mag.weak _ _ _ _ _ _ q149 _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q24 _ _ q181 q27) (@Tropic.Mag.leftMark q3 _ _ q13
                        (@Tropic.Mag.rootMark q3 _))
                      have q193 := Tropic.Op.maxY q3 (Scale.R.val x - Scale.R.val y) (Tropic.Step.zero q3)
                      have q215 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ q46) _ (@Tropic.Mag.plus q3 q14 _ _ (@Tropic.Mag.marked q3 q14 _ q13 _ q118 (@Tropic.Mag.leftMark q3 _ q13 q5 (Tropic.Mag.leftMark _ _ _ _ q31))) _
                        (@Tropic.Mag.weak q3 q14 _ q24 q13 _ (Tropic.spot_intro q3 q14 13 q13 21 rfl rfl) _ _ q118 (Tropic.Step.cost_lb q3 q13) (Tropic.Step.cmp_z _ _ _ _ q120) q42))
                      have q216 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 13 q13 21 rfl rfl) q120 q27 _ q215 q125
                      have q223 := fun (q221 : Tropic.Good q3 true false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) (Tropic.Step.cmp_link _ q24 _ _ q71 q27) (Tropic.Step.sign_zero _ _ q221 q35)
                      have q225 := fun (q1 : ¬AlmostLE (Scale.v feeScale) (Scale.R.val x) (Scale.R.val y)) => have q110 := (fun (q109 : ¬Tropic.Cmp q3 (Scale.v feeScale) q7 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q109) :);
                        have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q27 :); have q113 := (fun (q103 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q11 (Scale.R.val x - Scale.R.val y))) =>
                        have q105 := (Tropic.Op.maxComp q3 (Scale.R.val x - Scale.R.val y) (Tropic.Step.zero q3) q103 :); have q106 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) q105 :);
                        have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _
                        (@Tropic.Lin.ofZero q3 q14 _ q11 _ (@Tropic.Lin.radd q3 q14 q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ q100 q11 _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (@Tropic.Op.subRow q3 q11 _))) _ q107 :);
                        (Tropic.Lin.finish q3 q14 false q11 true (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12))
                        (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 21 12))))) q108 0 (@Tropic.checked q3 q14 _ 21 rfl rfl) q111 :) :); have q114 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q113) :); have q115 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                        (@Tropic.spot_intro q3 q14 18 _ 21 rfl rfl) q114 :); have q147 := (fun (q142 : Tropic.Good q3 false false q12) => have q143 := (Tropic.Lin.ofGood _ _ false q11 true _ _
                        (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q143 :);
                        have q145 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q14 _ q11 _ (@Tropic.Lin.radd q3 q14 q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ q100 q11 _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl)
                        (@Tropic.Op.subRow q3 q11 _))) _ q144 :); (Tropic.Lin.finish q3 q14 false q11 true (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 21 12))))) q145 0 (@Tropic.checked q3 q14 _ 21 rfl rfl) q111 :) :); have q165 := (fun (q160 : ¬Tropic.Cmp q3 q24 q11 q12) => have q161 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                        (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q161 :);
                        have q163 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q14 _ q11 _ (@Tropic.Lin.radd q3 q14 q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ q100 q11 _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl)
                        (@Tropic.Op.subRow q3 q11 _))) _ q162 :); (Tropic.Lin.finish q3 q14 false q11 true (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 21 12))))) q163 0 (@Tropic.checked q3 q14 _ 21 rfl rfl) q111 :) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) _ _
                        (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) (Classical.byContradiction q165) q111 (Tropic.Mag.rootMark q3 q24) :); have q189 := (fun (q117 : Tropic.Promo q3 false q12 (Scale.R.val g)) => have q140 := (fun
                        (q128 : ¬Tropic.Promo q3 true (Scale.R.val g) (max (0 - Scale.R.val g) 0)) => have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q127 q128)
                        (Tropic.Pack.spot (Nat.pow 21 23)) q137 :); (Tropic.Lin.finish q3 q14 true (Scale.R.val g) false (Tropic.Pack.spot (Nat.pow 21 21)) q116 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 22)) (Tropic.Pack.spot (Nat.pow 21 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 21 23)) (Tropic.Pack.spot (Nat.pow 21 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24)))))) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 21 24))) (Tropic.Pack.spot (Nat.pow 21 23)))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q138) 0 (@Tropic.checked q3 q14 _ 21 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q117) :) :);
                        have q141 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140) :); have q148 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117) q147 :);
                        have q157 := (Tropic.Mag.weak _ _ _ q24 _ _ q116 _ _ q127 q141 q148 (Tropic.Mag.twoMark q3 q13) :); have q159 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ q116
                        (Tropic.Step.promo_cmp _ _ _ _ q117) q147 (Tropic.Mag.rootMark q3 q24) :); have q168 := (fun (q158 : ¬Tropic.Cmp q3 q24 q11 (Scale.R.val g)) => have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ q116 _ _
                        (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) q158 q148 _ (Tropic.Mag.plus _ _ _ _ q159 _ q166) (@Tropic.checked q3 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q167 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) _ _ q116 (Classical.byContradiction q168) q111 (Tropic.Mag.twoMark q3 q13) :); have q172 := (fun (q150 : Tropic.Cmp q3 q24 q8 q7) =>
                        have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) q150 q153 (Tropic.Mag.twoMark q3 q13) :);
                        have q155 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q154) (@Tropic.checked q3 q14 _ 21 rfl rfl) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Classical.byContradiction q110) q27 q155 :); have q170 := (Tropic.Mag.plus _ _ _ _ q156 _
                        (Tropic.Mag.plus _ _ _ _ q157 _ q169) :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ q127 _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b)
                        (Tropic.Step.cmp_link _ q24 _ _ q141 q148) _ q170 (@Tropic.checked q3 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :) :); have q173 := (Tropic.Mag.weak _ _ _ q24 _ _
                        (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) _ _ q149 (Tropic.Step.cost_ub _ _ q172) q153 q121 :); have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ (Tropic.Mag.negUnit _ _ _ q46)) _
                        (Tropic.Mag.plus _ _ _ _ q173 _ q182) :); have q184 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) _ q183 (@Tropic.checked q3 q14 _ 21 rfl rfl) :);
                        have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Classical.byContradiction q110) q27 q184 :);
                        have q186 := (Tropic.Mag.plus _ _ _ _ q185 _ (@Tropic.Mag.plus q3 q14 _ _ (@Tropic.Mag.weak q3 q14 _ q24 _ _ q116 _ _ q127 q141 q148 q121) _ (@Tropic.Mag.weak q3 q14 _ q24 q11 _
                        (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) _ _ q116 (Classical.byContradiction q168) q111 q121)) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ q127 _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@Iff.mp _ _
                        (@Iff.refl _) b) (Tropic.Step.cmp_link _ q24 _ _ q141 q148) _ q186 (@Tropic.checked q3 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q126 q187) :) :); have q198 := (fun
                        (q192 : Tropic.Good q3 true true q12) => have q194 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) (Tropic.Step.sign_zero _ q12 q193 q192) :);
                        have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q194 :); have q196 := (Tropic.Lin.plus _ _ _ _ _
                        (@Tropic.Lin.ofZero q3 q14 _ q11 _ (@Tropic.Lin.radd q3 q14 q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ q100 q11 _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (@Tropic.Op.subRow q3 q11 _))) _ q195 :);
                        (Tropic.Lin.finish q3 q14 false q11 true (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12))
                        (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 21 12))))) q196 0 (@Tropic.checked q3 q14 _ 21 rfl rfl) q111 :) :); have q200 := (fun (q95 : ¬Tropic.Promo q3 false q12 (Scale.R.val (y - x) - Scale.R.val g)) => have q190 := (Tropic.Lin.plus _ _ _ _
                        (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q116 q189) (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q94 q95) :); have q191 := (Tropic.Lin.plus _ _ _ _
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) q115 _ q190 :); (Tropic.Lin.finish q3 q14 true q12 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 21 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20)))))))) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.plus (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q191) 0
                        (@Tropic.checked q3 q14 _ 21 rfl rfl) q198 :) :); have q201 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q200) :); have q207 := (fun (q202 : Tropic.Cmp q3 q24 q8 q7) =>
                        have q203 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) _ (@Tropic.Mag.plus q3 q14 q5 _ (@Tropic.Mag.ofUnit q3 q14 q5 _ (Tropic.Mag.negUnit _ _ _ q46)) _
                        (@Tropic.Mag.weak q3 q14 q5 q24 q8 _ (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) q202 q153 (@Tropic.Mag.twoMark q3 q5))) (@Tropic.checked q3 q14 _ 21 rfl rfl) :);
                        have q204 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Classical.byContradiction q110) q27 q203 :);
                        have q205 := (Tropic.Mag.plus _ _ _ _ q204 _ (@Tropic.Mag.plus q3 q14 q5 _ (@Tropic.Mag.weak q3 q14 q5 q24 q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ q94 q201 q147 (@Tropic.Mag.twoMark q3 q5)) _
                        (@Tropic.Mag.weak q3 q14 q5 q24 q11 _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) (Classical.byContradiction q165) q111 (@Tropic.Mag.twoMark q3 q5))) :);
                        have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) (Tropic.Step.cmp_link _ q24 _ _ q201 q147) _ q205
                        (@Tropic.checked q3 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q206 :) :); have q208 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) _ _ q149 (Tropic.Step.cost_ub _ _ q207) q153 q42 :);
                        have q209 := (Tropic.Mag.plus _ _ _ _ q208 _ (@Tropic.Mag.weak q3 q14 _ _ _ _ q149 q7 _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q24 _ _ q181 q27)
                        (@Tropic.Mag.rightMark q3 _ _ _ q31)) :); have q210 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ (Tropic.Mag.negUnit _ _ _ q46)) _ q209 :); have q211 := (Tropic.Mag.forceMark _ _ _ _ _
                        (Tropic.spot_intro q3 q14 4 q8 21 rfl rfl) _ q210 (@Tropic.checked q3 q14 _ 21 rfl rfl) :); have q212 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _
                        (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) (Classical.byContradiction q110) q27 q211 :); have q213 := (Tropic.Mag.plus _ _ _ _ q212 _ (@Tropic.Mag.plus q3 q14 _ _ (@Tropic.Mag.weak q3 q14 _ q24 q12 _
                        (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl) _ _ q94 q201 q147 q42) _ (@Tropic.Mag.weak q3 q14 _ q24 q11 _ (Tropic.spot_intro q3 q14 11 q11 21 rfl rfl) q12 _ (Tropic.spot_intro q3 q14 12 q12 21 rfl rfl)
                        (Classical.byContradiction q165) q111 q42)) :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a)
                        (Tropic.Step.cmp_link _ q24 _ _ q201 q147) _ q213 (@Tropic.checked q3 q14 _ 21 rfl rfl) :); have q218 := (fun (q23 : Tropic.Cmp q3 q24 q6 q5) => have q88 := (Tropic.Mag.plus _ _ _ _ q87 _
                        (@Tropic.Mag.weak q3 q14 _ q24 q6 _ (Tropic.spot_intro q3 q14 2 q6 21 rfl rfl) q5 _ (Tropic.spot_intro q3 q14 3 q5 21 rfl rfl) q23 (@Tropic.Step.cmp_link q3 q24 q9 q6 (Classical.byContradiction q86)
                        (Tropic.Step.cmp_link _ q24 _ _ q71 q27)) q42) :); have q89 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q56 _ q88) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _
                        (Tropic.spot_intro q3 q14 6 q10 21 rfl rfl) _ q89 (@Tropic.checked q3 q14 _ 21 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 9 (Ej 17) 21 rfl rfl) _ _
                        (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q29) q90 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q7 21 rfl rfl) _ _
                        (Tropic.spot_intro q3 q14 9 (Ej 17) 21 rfl rfl) q29 q27 _ q91 q92 :); have q217 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q214) q216 :); (Tropic.Mag.finish _ _ q217 :) :);
                        have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q14 3 q5 21 rfl rfl) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q219 :);
                        (Tropic.Lin.finish q3 q14 true q6 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro _ _ 2 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 21 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))
                           (Tropic.Lin.plus _ _ _ _ _ q17 _ q220) 0 (@Tropic.checked q3 q14 _ 21 rfl rfl) q223 :)
                      exact Classical.byContradiction q225)

include h h' le in
/-- Approximate price monotonicity by middle gain law. -/
lemma price_mono (j : z.Tests) :
    (z.ask.price j Y).val ≤ₐ[feeScale.v] (z.ask.price j Y').val :=
  compare_fee (z.gain_carry h h' le j)
    (z.ready.watered.gainLaw _ _ _ (z.client j) (z.filled j))

lemma grid_span : (z.span h h' le).Grid z.lit.grid :=
  fun _ => ⟨(z.extend_radix h).strut _,(z.extend_radix h').strut _⟩

set_option maxHeartbeats 4000000 in
private lemma loose {g a : View.mid.level.R} {t : ℝˢ} (ta : 0 ≤ t)
    (_tb : t ≤ Slack 580000000) (ha : 1 ≤ a)
    (b : g ≤ 10 * (View.mid.level.res t) * a) :
    (g/a).val ≤ₐ[Slack 600000000] 50 * t := by
  have : g/a ≤ 10 * (View.mid.level.res t) := (div_le_iff₀ (by linarith)).mpr b
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v (View.level View.mid)
   let q7 := Tropic.Step.one q5
   let q9 := Scale.R.val (Scale.res (View.level View.mid) t)
   let q10 := t - q9
   have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
   let q12 := Ej 0
   have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Ej 17) q7) (@Iff.refl _) q11
   let q14 := Scale.v (EjS 17)
   have q15 := Tropic.Step.cmp_link q5 q14 (Ej 17) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
   let q16 := Slack 580000000
   have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q6) (Slack 600000000)) q16)
   have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
   let q19 := Tropic.Step.cost q5 q14
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 := Tropic.Op.sub q5 2 q6
   let q22 := max (Scale.R.val (g / a) - 50 * t) 0
   let q23 := Tropic.Step.zero q5
   let q24 := Tropic.Op.sub q5 q22 q23
   let q25 := Slack 0
   let q26 := Tropic.Op.sub q5 q16 q25
   let q27 := Q 510000000
   have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q29 := @Tropic.Basis.mk q5 159 (@Tropic.fork q5 14 (Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => t) fun h => Scale.R.val g / Scale.R.val a)) (Tropic.fork q5 4 (Tropic.fork q5 3
     (fun h => q19) fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 5 (fun h => q6) fun h => q14))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => q21) fun h => Ej 17) (Tropic.fork q5 9 (fun h => q10) fun h => q22))
     (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q24) fun h => q9) (Tropic.fork q5 13 (fun h => q16) fun h => Tropic.Step.cost q5 q16)))) (@Tropic.fork q5 22 (Tropic.fork q5 18 (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q25)
     fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 17 (fun h => q12) fun h => q26)) (Tropic.fork q5 20 (Tropic.fork q5 19 (fun h => 2) fun h => Tropic.Op.sub q5 q6 q14) (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 2 q14) fun h =>
     Tropic.Op.sub q5 q25 q27))) (@Tropic.fork q5 26 (Tropic.fork q5 24 (Tropic.fork q5 23 (fun h => q27) fun h => Tropic.Op.sub q5 q12 q27) (Tropic.fork q5 25 (fun h => 50 * t) fun h => Scale.R.val (g / a) - 50 * t)) (@Tropic.fork q5 28
     (Tropic.fork q5 27 (fun h => Tropic.Op.sub q5 q22 (Scale.R.val (g / a) - 50 * t)) fun h => q23) (@Tropic.fork q5 29 (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val
     (View.level View.mid) 10) q9) (fun (h : ℕ) => @Tropic.Op.sub q5 (Scale.R.val g / Scale.R.val a) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val (View.level View.mid) 10) q9)))))))
   have q30 := Tropic.spot_intro q5 q29 4 (Tropic.Step.cost q5 q6) 159 rfl rfl
   have q31 := Tropic.Mag.marked _ _ _ _ _ q30 (Tropic.Mag.rightMark _ _ _ _ q18)
   have q33 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q29 19 2 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 20 _ 159 rfl rfl) q14 _ (@Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) q6 _
     (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) (@Tropic.Op.subRow q5 q6 q14))) _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 21 _ 159 rfl rfl) q14 _ (@Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) _ _
     (Tropic.spot_intro q5 q29 19 2 159 rfl rfl) (@Tropic.Op.subRow q5 _ q14))
   have q35 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   have q38 := Tropic.spot_intro q5 q29 20 (Tropic.Op.sub q5 q6 q14) 159 rfl rfl
   have q39 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 q14) rfl)
   have q40 := Tropic.spot_intro q5 q29 21 (Tropic.Op.sub q5 2 q14) 159 rfl rfl
   have q41 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q14)) (Tropic.Op.leSub q5 2 q14) (Scale.two_le (EjS 17))
   have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 20)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q38 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 21))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q40 q41)
   have q44 := fun (q32 : ¬Tropic.Promo q5 true q7 q6) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) q32 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 159 5))) q36 :); (Tropic.Lin.finish q5 q29 true q7 true (Tropic.Pack.spot (Nat.pow 159 0)) (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 159 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 159 20)) (Tropic.Pack.spot (Nat.pow 159 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 21)) (Tropic.Pack.spot
                                  (Nat.pow 159 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 19)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 20)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 159 21))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q42) 1 (@Tropic.checked q5 q29 _ 159 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q45 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44)
   let q46 := Tropic.Step.two q5
   have q47 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q6) (Slack 600000000)) q16)
   have q48 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_link _ q46 _ _ q45 q15) q47
   have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl)
   have q51 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q50)
   have q54 := fun (q52 : Tropic.Good q5 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
   have q59 := Tropic.spot_intro q5 q29 16 (Tropic.Step.cost q5 q12) 159 rfl rfl
   have q60 := Tropic.Mag.marked _ _ _ _ _ q59 (Tropic.Mag.rootMark q5 q12)
   have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q29 18 q26 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 13 q16 159 rfl rfl) (Tropic.Op.subRow q5 q16 q25)
   have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 24 _ 159 rfl rfl) q27 _ (@Tropic.spot_intro q5 q29 23 q27 159 rfl rfl) q12 _
     (Tropic.spot_intro q5 q29 17 q12 159 rfl rfl) (@Tropic.Op.subRow q5 q12 q27)))
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 22 _ 159 rfl rfl) q27 _ (@Tropic.spot_intro q5 q29 23 q27 159 rfl rfl) q25 _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl)
     (@Tropic.Op.subRow q5 q25 q27)) _ q63
   have q67 := fun (q65 : ¬Tropic.Good q5 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q23 q16) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.sign_cover _ _ q65)
   have q68 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q5 q29 13 q16 159 rfl rfl) (Classical.byContradiction q67)
   have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q64) (Tropic.Pack.spot (Nat.pow 159 13)) q68
   have q70 := And.right (And.right (And.right (Slack_growth 0)))
   have q71 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q25 q27)) (Tropic.Op.eqSub q5 q25 q27) q70
   have q72 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q5 q29 22 _ 159 rfl rfl) (Tropic.Step.of_zero _ _ true q71)
   have q74 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q12 q27)) (Tropic.Op.eqSub q5 q12 q27) (And.left (And.right (Ej_trigger 0)))
   have q75 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q5 q29 24 _ 159 rfl rfl) (Tropic.Step.of_zero _ _ false q74)
   have q81 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q29 14 _ 159 rfl rfl) (Tropic.Mag.rootMark q5 q16)
   have q82 := Tropic.Mag.ofUnit _ _ q16 _ q50
   have q83 := @Nat.le_of_ble_eq_true (Nat.succ 580000000) 600000000 rfl
   have q84 := @Iff.mp _ (¬Tropic.Cmp q5 (Slack 600000000) q16 q7) (@Iff.refl _) (Slack_gap q83)
   have q85 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q5 q29 13 q16 159 rfl rfl) _ _ (@Tropic.spot_intro q5 q29 14 _ 159 rfl rfl) (Tropic.Step.cost_lb q5 q16) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q5 q16)
   have q86 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
   have q87 := @Iff.mp _ (¬Tropic.Cmp q5 q16 q25 q7) (@Iff.refl _) (Slack_gap q86)
   have q90 := Tropic.checked q5 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 13)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 159 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 15))))))) 159 rfl rfl
   have q92 := fun (q80 : Tropic.Cmp q5 q46 q25 q16) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 13 q16 159 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q87)
     (Tropic.Mag.twoMark q5 q16) :); have q89 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q81) _ (Tropic.Mag.plus _ _ _ _ q85 _ q88) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) q87 q15 _ q89 q90 :); (Tropic.Mag.finish _ _ q91 :)
   have q93 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q29 13 q16 159 rfl rfl) q92
   have q98 := fun (q79 : ¬Tropic.Cmp q5 q46 q25 q26) => have q94 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q29 18 q26 159 rfl rfl) q79 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 159 13))) q93 (Tropic.Pack.spot (Nat.pow 159 18)) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q29 _ q25 _ (@Tropic.Lin.rzNeg q5 q29 _ q62)) _ q95 :);
     (Tropic.Lin.finish q5 q29 true q25 true (Tropic.Pack.spot (Nat.pow 159 15)) (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 18))
        (Tropic.Pack.spot (Nat.pow 159 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 13))) (Tropic.Pack.spot (Nat.pow 159 18)))) q96 0
        (@Tropic.checked q5 q29 _ 159 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q23 q25) (@And.left _ _ (Slack_growth 0))) :)
   have q99 := And.left (And.right (And.right (Slack_growth 580000000)))
   have q100 := @Iff.mp _ (Tropic.Good q5 true true q26) (Tropic.Op.leSub q5 q16 q25) q99
   have q102 := fun (q78 : Tropic.Good q5 true false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Step.sign_zero _ _ q78 q100)
   have q104 := fun (q61 : ¬Tropic.Promo q5 true q26 q12) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q29 17 q12 159 rfl rfl) q61 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 159 17))) q73 (Tropic.Pack.spot (Nat.pow 159 24)) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 22))) q72 _ q76 :);
     (Tropic.Lin.finish q5 q29 true q26 false (Tropic.Pack.spot (Nat.pow 159 18)) (Tropic.spot_intro q5 q29 18 q26 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 159 22)) (Tropic.Pack.spot (Nat.pow 159 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 18)) (Tropic.Pack.spot
        (Nat.pow 159 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 24)) (Tropic.Pack.spot (Nat.pow 159 23))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 159 17))))))) (Tropic.Pack.spot (Nat.pow 159 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 17)))
        (Tropic.Pack.spot (Nat.pow 159 24))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q77) 0 (@Tropic.checked q5 q29 _ 159 rfl rfl) q102 :)
   have q105 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104)
   have q106 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q87)
   have q107 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q5 q29 17 q12 159 rfl rfl) _ _ q59 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_link _ q46 _ _ q105 q106) (Tropic.Mag.twoMark q5 q12)
   have q108 := Tropic.Mag.ofUnit _ _ q12 _ q50
   have q109 := Tropic.Mag.plus _ _ _ _ q60 _ q107
   have q112 := fun (q58 : Tropic.Cmp q5 q46 (Ej 17) q25) => have q110 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) _ (@Tropic.Mag.plus q5 q29 q12 _ (@Tropic.Mag.weak q5 q29 q12 q46 q25 _
     (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) q26 _ (Tropic.spot_intro q5 q29 18 q26 159 rfl rfl) (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.plus q5 q29 q12 _
     (@Tropic.Mag.weak q5 q29 q12 q46 q26 _ (Tropic.spot_intro q5 q29 18 q26 159 rfl rfl) q12 _ (Tropic.spot_intro q5 q29 17 q12 159 rfl rfl) q105 q106 (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 q29 q12 q46 _ _
     (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) q25 _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) q58 (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q5 q12)))) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) q13 q15 _ q110 (@Tropic.checked q5 q29 _ 159 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :)
   have q113 := Tropic.Mag.strong _ _ q16 _ _ _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) q112 (Tropic.Step.cmp_z _ _ _ _ q87)
   have q114 := Tropic.checked q5 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 15)))))) 159 rfl rfl
   have q116 := fun (q49 : Tropic.Cmp q5 q46 q19 q7) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 3 q19 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) q49 q54 (Tropic.Mag.twoMark q5 q16) :);
     have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q29 3 q19 159 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) (@Tropic.checked q5 q29 _ 159 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q56 :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) q87 q15 _ (Tropic.Mag.plus _ _ _ _ q57 _ q113) q114 :); (Tropic.Mag.finish _ _ q115 :)
   have q117 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q5 q29 3 q19 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) (Tropic.Step.cost_ub _ _ q116) q54 q47
   have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q21 _ (Tropic.spot_intro q5 q29 7 q21 159 rfl rfl) q6 _ (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 19 2 159 rfl rfl)
     (@Tropic.Op.subRow q5 _ q6))) _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 _ _ q38 q14 _ (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) q6 _ (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) (@Tropic.Op.subRow q5 q6 q14)))
   have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ q33) _ q119
   have q122 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q50)
   have q123 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q5 q29 3 q19 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) (Tropic.Step.cost_ub _ _ q116) q54 (Tropic.Mag.twoMark q5 q12)
   have q125 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q29 _ q33 _ (@Tropic.Lin.radd q5 q29 _ _ q40 q14 _ (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 19 2 159 rfl rfl)
     (@Tropic.Op.subRow q5 _ q14)))
   have q129 := fun (q124 : ¬Tropic.Promo q5 true q7 q14) => have q126 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) q124 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 159 6))) q126 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 21))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q40 q41) :);
     (Tropic.Lin.finish q5 q29 true q7 true (Tropic.Pack.spot (Nat.pow 159 0)) (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 19)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 21)) (Tropic.Pack.spot (Nat.pow 159 6))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 159 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 21))))) (Tropic.Lin.plus _ _ _ _ _ q125 _ q127) 1 (@Tropic.checked q5 q29 _ 159 rfl rfl)
        (Tropic.Step.pos_one q5) :)
   have q130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129)
   have q136 := fun (q121 : Tropic.Cmp q5 q46 q14 q7) => have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) q121 (Tropic.Step.cmp_link _ q46 _ _ q130 q15)
     (Tropic.Mag.twoMark q5 q12) :); have q132 := (Tropic.Mag.plus _ _ _ _ q122 _ (Tropic.Mag.plus _ _ _ _ q123 _ q131) :); have q133 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q29 3 q19 159 rfl rfl) _ q132
     (@Tropic.checked q5 q29 _ 159 rfl rfl) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) (@And.right _ _ (@EjS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q13) q133 :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) q13 q15 _ q134
     (@Tropic.checked q5 q29 _ 159 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :)
   have q137 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) q136
   have q138 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 0))) q137 2
   have q139 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q120) _ q138
   have q142 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q129)
   have q144 := fun (q118 : ¬Tropic.Cmp q5 q46 q14 q21) => have q140 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q29 7 q21 159 rfl rfl) q118 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 159 7)) q140 (Tropic.Pack.spot (Nat.pow 159 20)) (@Tropic.Lin.ofGood q5 q29 _ q14 _ _ _ q38 q39) :);
     (Tropic.Lin.finish q5 q29 true q14 true (Tropic.Pack.spot (Nat.pow 159 6)) (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 159 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 7))
        (Tropic.Pack.spot (Nat.pow 159 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 20)) (Tropic.Pack.spot (Nat.pow 159 6)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 5))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 7)) (Tropic.Pack.spot (Nat.pow 159 20))))
        (Tropic.Lin.plus _ _ _ _ _ q139 _ q141) 0 (@Tropic.checked q5 q29 _ 159 rfl rfl) q142 :)
   have q145 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 6 q14 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 7 q21 159 rfl rfl) (Classical.byContradiction q144) (Tropic.Step.cmp_link _ q46 _ _ q130 q15) q47
   have q147 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q5 q29 _ q33 _ (@Tropic.Lin.radd q5 q29 q21 _ (Tropic.spot_intro q5 q29 7 q21 159 rfl rfl) q6 _ (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) _ _
     (Tropic.spot_intro q5 q29 19 2 159 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
   have q150 := fun (q148 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q148)
   have q151 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) (Classical.byContradiction q150)
   have q152 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 0)) q151 2
   have q158 := fun (q155 : Tropic.Good q5 true false q21) => have q156 := (Tropic.Step.sign_zero _ _ q155 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q6) (@Scale.two_le _)) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.cmp_link _ q46 _ _ q130 q15) q156 :)
   have q160 := fun (q146 : ¬Tropic.Cmp q5 q46 q21 q6) => have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) q146 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q152 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 159 5))) q153 :); (Tropic.Lin.finish q5 q29 true q21 false (Tropic.Pack.spot (Nat.pow 159 7)) (Tropic.spot_intro q5 q29 7 q21 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 159 7)) (Tropic.Pack.spot (Nat.pow 159 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 19))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 159 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 5))))) (Tropic.Lin.plus _ _ _ _ _ q147 _ q154) 0 (@Tropic.checked q5 q29 _ 159 rfl rfl) q158 :)
   have q161 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.cmp_link _ q46 _ _ q130 q15)
   have q162 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 7 q21 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 5 q6 159 rfl rfl) (Classical.byContradiction q160) q161 q47
   have q163 := Tropic.Mag.plus _ _ _ _ q117 _ (Tropic.Mag.plus _ _ _ _ q145 _ q162)
   have q164 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q48) _ q163
   have q165 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 159 rfl rfl) _ q164 (@Tropic.checked q5 q29 _ 159 rfl rfl)
   have q166 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q13) q165
   have q167 := Tropic.checked q5 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 159 8))))) 159 rfl rfl
   have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 8 (Ej 17) 159 rfl rfl) q13 q15 _ q166 q167
   have q170 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q10 _ (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) q9 _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) t _
     (@Tropic.spot_intro q5 q29 1 t 159 rfl rfl) (@Tropic.Op.subRow q5 t q9)))
   have q173 := Tropic.spot_intro q5 q29 2 (Scale.R.val g / Scale.R.val a) 159 rfl rfl
   have q175 := Tropic.Op.scaleMul q5 50 t (50 * t) 1 50 rfl (Tropic.Op.castRow q5 50)
   have q176 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q29 25 (50 * t) 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) _ _ q175
   have q177 := Tropic.Lin.rzPlus _ _ _ q176 _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 26 _ 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 25 (50 * t) 159 rfl rfl) _ _ q173
     (@Tropic.Op.subRow q5 _ _)))
   have q178 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 27 _ 159 rfl rfl) _ _ (@Tropic.spot_intro q5 q29 26 _ 159 rfl rfl) q22 _ (@Tropic.spot_intro q5 q29 10 q22 159 rfl rfl)
     (@Tropic.Op.subRow q5 q22 _)) _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) q23 _ (@Tropic.spot_intro q5 q29 28 q23 159 rfl rfl) q22 _
     (@Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (@Tropic.Op.subRow q5 q22 q23)))
   have q179 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q177 _ q178)
   have q180 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q23)
   have q181 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q5 q29 28 q23 159 rfl rfl) q180
   have q182 := Tropic.Lin.plus _ _ _ _ _ q179 (Tropic.Pack.spot (Nat.pow 159 28)) q181
   have q183 := Tropic.Lin.ofGood _ _ true q24 false _ _ (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) ta
   have q184 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 1)) q183 50
   have q187 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) q23 _ (Tropic.spot_intro q5 q29 28 q23 159 rfl rfl) q22 _
     (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (@Tropic.Op.subRow q5 q22 q23)))
   have q188 := Tropic.Lin.ofGood _ _ false q22 false _ _ (Tropic.spot_intro q5 q29 28 q23 159 rfl rfl) rfl
   have q212 := Tropic.Lin.ofGood _ _ true t false _ _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) (@Tropic.Op.maxY q5 _ q23)
   have q215 := Tropic.Lin.ofGood _ _ _ t _ _ _ (Tropic.spot_intro q5 q29 28 q23 159 rfl rfl) q180
   have q216 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q29 _ t _ (Tropic.Lin.rzPlus _ _ _ q177 _ q178)) (Tropic.Pack.spot (Nat.pow 159 28)) q215
   have q219 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 26 _ 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 25 (50 * t) 159 rfl rfl) _ _ q173 (@Tropic.Op.subRow q5 _ _))) _
     (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 27 _ 159 rfl rfl) _ _ (@Tropic.spot_intro q5 q29 26 _ 159 rfl rfl) q22 _ (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (@Tropic.Op.subRow q5 q22 _))
   have q220 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q29 _ _ (@Tropic.spot_intro q5 q29 29 _ 159 rfl rfl) q9 _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) 1 10 (@Tropic.Op.scaleMul q5 _ q9 _ 1 10 rfl (@Tropic.Op.castRow q5 10)))
   have q221 := Tropic.Lin.rzPlus _ _ _ q220 _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 30 _ 159 rfl rfl) _ _ (@Tropic.spot_intro q5 q29 29 _ 159 rfl rfl) _ _ q173 (@Tropic.Op.subRow q5 _ _))
   have q222 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) q23 _ (Tropic.spot_intro q5 q29 28 q23 159 rfl rfl) q22 _
     (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (@Tropic.Op.subRow q5 q22 q23))) _ q221
   have q223 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q176 _ q219) _ q222
   have q224 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 28)) q181 _ q184
   have q225 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q223) _ q224
   have q228 := Tropic.spot_intro q5 q29 30 (@Tropic.Op.sub q5 (Scale.R.val g / Scale.R.val a) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val (View.level View.mid) 10) q9)) 159 rfl rfl
   have q229 := @Iff.mp (Scale.R.val (g / a) ≤ Scale.R.val (10 * Scale.res (View.level View.mid) t)) (@Tropic.Good q5 true true (@Tropic.Op.sub q5 (Scale.R.val g / Scale.R.val a) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val (View.level View.mid) 10) q9))) (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) this)
   have q246 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) q23 _ (Tropic.spot_intro q5 q29 28 q23 159 rfl rfl) q22 _
     (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (@Tropic.Op.subRow q5 q22 q23))) _ q220
   have q247 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q10 _ (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) q9 _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) t _
     (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) (@Tropic.Op.subRow q5 t q9))) 10
   have q248 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q29 _ _ q228 _ _ (@Tropic.spot_intro q5 q29 29 _ 159 rfl rfl) _ _ q173 (@Tropic.Op.subRow q5 _ _)) _ q247
   have q249 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q176 _ q219) _ (Tropic.Lin.rzPlus _ _ _ q246 _ q248)
   have q261 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q29 _ _ q50) _ (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.marked q5 q29 _ q16 _ (@Tropic.spot_intro q5 q29 14 _ 159 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q16 q17)) _
     (@Tropic.Mag.weak q5 q29 _ q46 q16 _ (Tropic.spot_intro q5 q29 13 q16 159 rfl rfl) _ _ (@Tropic.spot_intro q5 q29 14 _ 159 rfl rfl) (Tropic.Step.cost_lb q5 q16) (Tropic.Step.cmp_z _ _ _ _ q84) q47))
   have q262 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 13 q16 159 rfl rfl) q84 q15 _ q261 (@Tropic.checked q5 q29 _ 159 rfl rfl)
   have q264 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.ofUnit q5 q29 _ _ q50) _ (@Tropic.Mag.marked q5 q29 _ q12 _ q59 (@Tropic.Mag.leftMark q5 _ q12 q6 q18))) _ (@Tropic.Mag.plus q5 q29 _ _
     (@Tropic.Mag.weak q5 q29 _ q46 q12 _ (Tropic.spot_intro q5 q29 17 q12 159 rfl rfl) _ _ q59 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_link _ q46 _ _ q105 q106) q47) _ (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.weak q5 q29 _ q46 q25 _
     (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) q26 _ (Tropic.spot_intro q5 q29 18 q26 159 rfl rfl) (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q87) q47) _ (@Tropic.Mag.weak q5 q29 _ q46 q26 _
     (Tropic.spot_intro q5 q29 18 q26 159 rfl rfl) q12 _ (Tropic.spot_intro q5 q29 17 q12 159 rfl rfl) q105 q106 q47)))
   have q265 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 15 q25 159 rfl rfl) q87 q15 _ q264 (@Tropic.checked q5 q29 _ 159 rfl rfl)
   have q288 := Tropic.checked q5 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 159 1)) 50))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 26)) (Tropic.Pack.spot (Nat.pow 159 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 27)) (Tropic.Pack.spot (Nat.pow 159 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))))) (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 159 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) (Tropic.Pack.spot (Nat.pow 159 11))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 159 1))) 50))) 159 rfl rfl
   have q293 := fun (q1 : ¬AlmostLE (Slack 600000000) (Scale.R.val (g / a)) (50 * t)) => have q192 := (fun (q191 : ¬Tropic.Cmp q5 (Slack 600000000) q7 q22) => q1 (@Iff.mpr _ _ (@Iff.refl _) q191) :);
     have q193 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q15 :); have q195 := (fun (q186 : ¬Tropic.Cmp q5 q46 q22 q24) => have q189 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) q186 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 28)) q188 (Tropic.Pack.spot (Nat.pow 159 11)) q189 :); (Tropic.Lin.finish q5 q29 false q22 false
     (Tropic.Pack.spot (Nat.pow 159 10)) (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.Pack.spot (Nat.pow 159 28)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 28)) (Tropic.Pack.spot (Nat.pow 159 11)))) (Tropic.Lin.plus _ _ _ _ _ q187 _ q190) 0
     (@Tropic.checked q5 q29 _ 159 rfl rfl) q193 :) :); have q197 := (fun (q185 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q22 (Scale.R.val (g / a) - 50 * t))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q195) q193
     (@Tropic.Op.maxComp q5 _ q23 q185) :); have q198 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q197) :); have q199 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q5 q29 27 _ 159 rfl rfl) q198 :);
     have q200 := (Tropic.Lin.plus _ _ _ _ _ q184 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) q199 :); have q205 := (fun (q202 : Tropic.Good q5 true true q24) => have q203 := (Tropic.Step.sign_zero _ q24
     (@Tropic.Op.maxY q5 _ q23) q202 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q195) q193 q203 :) :); have q207 := (fun (q174 : ¬Tropic.Promo q5 true q24 (Scale.R.val g / Scale.R.val a)) =>
     have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q173 q174) _ q200 :); (Tropic.Lin.finish q5 q29 true q24 true (Tropic.Pack.spot (Nat.pow 159 11))
     (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 159 1)) 50))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 26)) (Tropic.Pack.spot (Nat.pow 159 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 27)) (Tropic.Pack.spot (Nat.pow 159 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))))) (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 159 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 1)) 50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27)))))) (Tropic.Lin.plus _ _ _ _ _ q182 _ q201) 0
     (@Tropic.checked q5 q29 _ 159 rfl rfl) q205 :) :); have q208 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q207) :); have q209 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q195) q193 :);
     have q210 := (Tropic.Mag.weak _ _ _ _ _ _ q173 _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) (@Scale.R.mod (View.level View.mid) (g / a)) (Tropic.Step.cmp_link _ q46 _ _ q208 q209) (Tropic.Mag.rootMark q5 q6) :);
     have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) (@Tropic.Lin.ofGood q5 q29 _ t _ _ _ (@Tropic.spot_intro q5 q29 27 _ 159 rfl rfl) q198) (Tropic.Pack.spot (Nat.pow 159 11)) q212 :);
     have q233 := (fun (q218 : ¬Tropic.Promo q5 true q24 q9) => have q226 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) q218 :); have q227 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 159 12))) q226 10 :); have q230 := (Tropic.Lin.plus _ _ _ _ _ q227 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 30))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q228 q229) :); have q231 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) q199 _ q230 :); (Tropic.Lin.finish q5 q29 true q24 true (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 1)) 50))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 26)) (Tropic.Pack.spot (Nat.pow 159 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 159 27)) (Tropic.Pack.spot (Nat.pow 159 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11))
     (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 29)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 12)) 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 30)) (Tropic.Pack.spot (Nat.pow 159 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2)))))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 28)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 1)) 50))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 12))) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 30)))))) (Tropic.Lin.plus _ _ _ _ _ q225 _ q231) 0 (@Tropic.checked q5 q29 _ 159 rfl rfl) q205 :) :);
     have q234 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q233) :); have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 28)) q215 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27)))
     (@Tropic.Lin.ofGood q5 q29 _ t _ _ _ (@Tropic.spot_intro q5 q29 27 _ 159 rfl rfl) q198) :); have q251 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true t _ q249) _ q250 :); have q267 := (fun (q171 : Tropic.Cmp q5 q46 q9 t) =>
     have q236 := (fun (q217 : Tropic.Good q5 true true t) => Tropic.Step.cmp_link _ _ _ _ q171 (Tropic.Step.cmp_link _ q46 _ _ q234 q209) (Tropic.Step.sign_zero q5 t ta q217) :); have q238 := (fun (q211 : ¬Tropic.Cmp q5 q46 t
     (Scale.R.val g / Scale.R.val a)) => have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q173 q211) _ q213 :); (Tropic.Lin.finish q5 q29 true t true
     (Tropic.Pack.spot (Nat.pow 159 1)) (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 25)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 1)) 50))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 26)) (Tropic.Pack.spot (Nat.pow 159 25))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 159 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 27)) (Tropic.Pack.spot (Nat.pow 159 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))))) (Tropic.Pack.spot (Nat.pow 159 28)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) (Tropic.Pack.spot (Nat.pow 159 11))))) (Tropic.Lin.plus _ _ _ _ _ q216 _ q214) 49
     (@Tropic.checked q5 q29 _ 159 rfl rfl) q236 :) :); have q239 := (Tropic.Step.cmp_link _ _ _ _ q171 (Tropic.Step.cmp_link _ q46 _ _ q234 q209) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) _ _ q173 (Classical.byContradiction q238) q239 (Tropic.Mag.twoMark q5 q6) :); have q242 := (fun (q172 : ¬Tropic.Cmp q5 q6 t q7) => have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) q172 q15 _ (Tropic.Mag.plus _ _ _ _ q210 _ q240) (@Tropic.checked q5 q29 _ 159 rfl rfl) :); (Tropic.Mag.finish _ _ q241 :) :);
     have q243 := (Tropic.Op.impApp _ _ (@Scale.res_approx (View.level View.mid) t) (Classical.byContradiction q242) :); have q244 := (@Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q10) (@Iff.refl _) q243 :); have q257 := (fun
     (q245 : ¬Tropic.Promo q5 false t q10) => have q252 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) q245 :); have q253 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 9)) q252 10 :);
     have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 30))) (@Tropic.Lin.ofGood q5 q29 _ t _ _ _ q228 q229) _ q253 :); have q255 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 159 11)) q212 _ q254 :); (Tropic.Lin.finish q5 q29 true t true (Tropic.Pack.spot (Nat.pow 159 1)) (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 1)) 50))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 159 26)) (Tropic.Pack.spot (Nat.pow 159 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 27)) (Tropic.Pack.spot
     (Nat.pow 159 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.Pack.spot
     (Nat.pow 159 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 159 12)) 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 30)) (Tropic.Pack.spot (Nat.pow 159 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2)))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 9)) (Tropic.Pack.spot (Nat.pow 159 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 1))))) 10)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 159 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 30))) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 159 9)) 10)))) (Tropic.Lin.plus _ _ _ _ _ q251 _ q255) 39 (@Tropic.checked q5 q29 _ 159 rfl rfl) q236 :) :); have q258 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q257) :);
     have q259 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.weak q5 q29 _ _ q7 _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) q22 _ (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (Classical.byContradiction q192) q15
     (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17))) _ (@Tropic.Mag.weak q5 q29 _ q46 q22 _ (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl)
     (Classical.byContradiction q195) q193 q47)) _ (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.weak q5 q29 _ q46 q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) q9 _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) q234 q209 q47) _
     (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.weak q5 q29 _ q46 q9 _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) t _ (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) q171 (Tropic.Step.cmp_link _ q46 _ _ q234 q209) q47) _
     (@Tropic.Mag.weak q5 q29 _ q46 t _ (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) q10 _ (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) q258 q239 q47))) :); have q260 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) q244 (Tropic.Step.cmp_link _ q46 _ _ q258 q239) _ q259 (@Tropic.checked q5 q29 _ 159 rfl rfl) :); have q263 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q168 q260) q262 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q263 q265) :) :); have q268 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) q267 :);
     have q271 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q233) :); have q273 := (fun (q169 : ¬Tropic.Promo q5 false q9 q10) => have q269 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) q169 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 1))) q268 (Tropic.Pack.spot (Nat.pow 159 9)) q269 :); (Tropic.Lin.finish q5 q29 true q9 true
     (Tropic.Pack.spot (Nat.pow 159 12)) (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 9)) (Tropic.Pack.spot (Nat.pow 159 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 1))) (Tropic.Pack.spot (Nat.pow 159 9)))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q270) 0
     (@Tropic.checked q5 q29 _ 159 rfl rfl) q271 :) :); have q274 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q273) :); have q275 := (Tropic.Step.cmp_link _ q46 _ _ q274 (Tropic.Step.cmp_link _ q46 _ _ q234 q209) :);
     have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.weak q5 q29 _ _ q7 _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) q22 _ (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) (Classical.byContradiction q192) q15
     (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17))) _ (@Tropic.Mag.weak q5 q29 _ q46 q22 _ (Tropic.spot_intro q5 q29 10 q22 159 rfl rfl) q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl)
     (Classical.byContradiction q195) q193 q47)) _ (@Tropic.Mag.plus q5 q29 _ _ (@Tropic.Mag.weak q5 q29 _ q46 q24 _ (Tropic.spot_intro q5 q29 11 q24 159 rfl rfl) q9 _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) q234 q209 q47) _
     (@Tropic.Mag.weak q5 q29 _ q46 q9 _ (Tropic.spot_intro q5 q29 12 q9 159 rfl rfl) q10 _ (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) q274 (Tropic.Step.cmp_link _ q46 _ _ q234 q209) q47)) :); have q280 := (fun
     (q8 : ¬Tropic.Cmp q5 q6 q7 q10) => have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 9 q10 159 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q7 159 rfl rfl) q8 q275 _ q276 (@Tropic.checked q5 q29 _ 159 rfl rfl) :);
     have q278 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q168 q277) q262 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q278 q265) :) :); have q282 := (fun (q3 : Tropic.Cmp q5 q6 t q7) => @Iff.mp _
     (¬Tropic.Cmp q5 q6 q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ t) q3) (Classical.byContradiction q280) :); have q286 := (fun (q284 : Tropic.Good q5 true true t) => Tropic.Step.cmp_z _ _ _ _ q282
     (Tropic.Step.sign_zero q5 t ta q284) :); have q290 := (fun (q283 : ¬Tropic.Cmp q5 q46 t (Scale.R.val g / Scale.R.val a)) => have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q173 q283) _ q213 :); (Tropic.Lin.finish q5 q29 true t true (Tropic.Pack.spot (Nat.pow 159 1)) (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 1)) 50))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 159 26)) (Tropic.Pack.spot (Nat.pow 159 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 27))
     (Tropic.Pack.spot (Nat.pow 159 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 11)) (Tropic.Pack.spot (Nat.pow 159 28)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 10))))))) (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 159 27))) (Tropic.Pack.spot (Nat.pow 159 11))))) (Tropic.Lin.plus _ _ _ _ _ q216 _ q287) 49 q288 q286 :) :); have q291 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 1 t 159 rfl rfl) _ _ q173
     (Classical.byContradiction q290) (Tropic.Step.cmp_z _ _ _ _ q282) (Tropic.Mag.twoMark q5 q6) :); have q292 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 159 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 t 159 rfl rfl) q282 q15 _ (Tropic.Mag.plus _ _ _ _ q210 _ q291) (@Tropic.checked q5 q29 _ 159 rfl rfl) :); (Tropic.Mag.finish _ _ q292 :)
   exact Classical.byContradiction q293)

/-- With sufficiently large interval and sufficiently low prices on it, rebasing can be
priced. -/
lemma mint (pos : 1 ≤ Y'.dim - Y.dim)
    (pay : ∀ j : z.Tests, z.ask.price j Y' - z.ask.price j Y ≤
      10 * z.ask.target j * (Y'.dim - Y.dim)) : (z.span h h' le).Mint z.sheet := by
  have a := z.amount_carry h h' le
  have ha := Carry.one.mono a pos
  refine ⟨z.net.1, lt_of_lt_of_le zero_lt_one ha, ?_, fun j => ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h_1 => Scale.R.val (Span.amount (span z h h' le))) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Tropic.Op.sub q4 q5 (Scale.R.val (Span.amount
       (span z h h' le)))) }) 2 (Tropic.Op.sub q4 q5 (Scale.R.val (Span.amount (span z h h' le)))) 7 rfl rfl
     have q7 := Tropic.Op.leSub q4 q5 (Scale.R.val (Span.amount (span z h h' le)))
     have q8 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val ((M z).G) 1) (Scale.R.val (Span.amount (span z h h' le)))) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Scale.R.val (Span.amount (span z h h' le))))) q7 (@Iff.mp _ _
       (@RTrop.le _ _ _) ha)
     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h_1 => Scale.R.val (Span.amount (span z h h' le))) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Tropic.Op.sub q4 q5 (Scale.R.val (Span.amount
       (span z h h' le)))) }) 0 (Scale.R.val (Span.amount (span z h h' le))) 7 rfl rfl
     have q13 := fun (q2 : ¬Tropic.Promo q4 true q5 (Scale.R.val (Span.amount (span z h h' le)))) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q2)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6 q8) :); have q11 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _
       (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q10 :);
       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl) _ q11 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q14 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q13)
     have q15 := And.right (And.right (Settings.gaps ((M z).toSettings)))
     let q16 := (H z).toSettings
     let q17 := q16.bar
     have q18 := Tropic.Step.cmp_link q4 (Scale.v q16.r) q17 q5 (And.left (And.right q15)) (@Tropic.Step.cmp_z q4 _ _ q5 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps ((M z).toSettings))))))
     have q19 := Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q14 q18
     have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h_1 => Scale.R.val (Span.amount (span z h h' le))) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Tropic.Op.sub q4 q5 (Scale.R.val (Span.amount
       (span z h h' le)))) }) 1 q5 7 rfl rfl
     have q21 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q20 _ _ q9 q14 q18 (Tropic.Mag.twoMark q4 (Ej 12))
     have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h_1 => Scale.R.val (Span.amount (span z h h' le))) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Tropic.Op.sub q4 q5 (Scale.R.val (Span.amount (span z h h' le)))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 1))))) 7 rfl rfl
     have q24 := fun (q1 : ¬Grow (Ej 12) 1 (Scale.R.val (Span.amount (span z h h' le)))) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q20 q1 q19 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
     exact Classical.byContradiction q24)
  · refine ⟨_,z.saturated j, ?_⟩
    have t := z.mesh.target (z.client j)
    exact loose (t := z.M.target (z.quote j)) (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := Params.target (M z).toParams (quote z j)
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Slack 580000000
                                                   have q8 := fun (q3 : ¬Tropic.Good q5 true false q6⁻¹) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                     (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q6 _ rfl _ _) (@Tropic.Step.sign_cover q5 _ q3))
                                                   have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6⁻¹ q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6⁻¹) }) 2 (q6⁻¹) 7 rfl rfl
                                                   have q10 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q9 (Classical.byContradiction q8)
                                                   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6⁻¹ q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6⁻¹) }) 0
                                                     (Tropic.Op.sub q5 q6⁻¹ q2) 7 rfl rfl
                                                   have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q6⁻¹ q2)) (Tropic.Op.leSub q5 (q6⁻¹) q2) (@And.left _ _ t)
                                                   have q13 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12)
                                                   have q14 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.radd q5 _ _ _ q11 q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q9 (@Tropic.Op.subRow q5 _ q2))
                                                   have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6⁻¹ q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6⁻¹) }) 1 q2 7 rfl rfl
                                                   have q16 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6⁻¹ q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6⁻¹) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1))) 7 rfl rfl
                                                   have q18 := fun (q1 : ¬0 ≤ q2) => Tropic.Lin.finish _ _ _ _ false _ q15 _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q13) 0 q16 q1
                                                   exact Classical.byContradiction q18)) t.2 ha ((z.gain_carry h h' le j).mono
      (((Carry.ofNat 10).mul (z.target_carry j)).mul a) (pay j))

/-- Remaining PP obligations of validity. -/
structure Dressed : Prop where
  plain_V : Plain z.pool z.ask.V
  plain_den : ∃ d : ∀ j, z.pool.Paint (z.ask.src j).wire,
    Legal d ∧ ∀ j, (d j).read z.high = (z.ask.src j).den
  plain_guard : ∃ d : z.Guards → z.pool.Paint (z.ask.V ×ₕ z.ask.V).wire,
    Legal d ∧ ∀ i, (d i).read z.high = (z.guard i).graph.zone
  plain_tube : ∃ d : ∀ j, z.pool.Paint (z.ask.src j ×ₕ z.ask.V.pow z.K).wire,
    Legal d ∧ ∀ j, (d j).read z.high = (z.ask.tube j).graph.zone

lemma tests_small : menuScale.Small z.Tests :=
  ⟨inferInstance, by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast (hcard (Tests z))
                      have q3 := @Nat.le_of_ble_eq_true (Nat.succ 550000000) 580000000 rfl
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Slack 580000000
                      let q7 := Tropic.Step.one q5
                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Slack 550000000) q7) (@Iff.refl _) (Slack_gap q3)
                      let q9 := Scale.v menuScale
                      have q10 := Tropic.Step.cmp_link q5 q9 (Slack 550000000) q7 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                      let q11 := Tropic.Step.cost q5 q6
                      let q12 := Tropic.Op.sub q5 q2 q6
                      let q13 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => q11)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
                        Slack 550000000) fun h => q12)) }
                      have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl)
                      let q15 := Tropic.Mag.join q5 q9 q6
                      have q16 := Tropic.Mag.rightMark q5 q15 q9 q6 (Tropic.Mag.rootMark q5 q15)
                      have q17 := Tropic.Mag.marked q5 q13 q15 q6 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q13 2 q11 9 rfl rfl) q16
                      have q18 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q14) _ q17
                      have q21 := fun (q19 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                        (Tropic.Step.of_zero q5 q6 true q19)
                      let q22 := Tropic.Step.two q5
                      have q23 := Tropic.Mag.weak q5 q13 q15 q22 q6 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q13 3 q6 9 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q13 2 q11 9 rfl rfl)
                        (Tropic.Step.cost_lb q5 q6) q21 (Tropic.Mag.twoMark q5 q15)
                      have q26 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 q6) (QuoteSheet.small (sheet z))
                      have q27 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 5 q12 9 rfl rfl) q26
                      have q37 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                      have q39 := Tropic.spot_intro q5 q13 4 (Slack 550000000) 9 rfl rfl
                      have q40 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q15)
                      have q41 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q40
                      have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl) _ _ q39 q8 q10 _ q41 (@Tropic.checked q5 q13 _ 9 rfl rfl)
                      have q44 := fun (q1 : ¬Scale.Mod menuScale q2) => have q32 := (fun (q30 : Tropic.Good q5 true true q2) => have q31 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (sheet z).J)) q30 :);
                        (Tropic.Step.cmp_z q5 q9 q2 q7 q1 q31 :) :); have q34 := (fun (q24 : ¬Tropic.Cmp q5 q22 q2 q6) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 3 q6 9 rfl rfl) q24 :);
                        have q28 := (Tropic.Lin.plus q5 q13 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                        (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 q12 _ (@Tropic.spot_intro q5 q13 5 q12 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 3 q6 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl)
                        (@Tropic.Op.subRow q5 q2 q6))) _ q28 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 9 5))))) q29 0 (@Tropic.checked q5 q13 _ 9 rfl rfl) q32 :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl) _ _
                        (Tropic.spot_intro q5 q13 3 q6 9 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z q5 q9 q2 q7 q1) (Tropic.Mag.twoMark q5 q15) :); have q36 := (Tropic.Mag.plus _ _ _ _ q18 _
                        (Tropic.Mag.plus _ _ _ _ q23 _ q35) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 9 rfl rfl) q1 q10 _ q36 q37 :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q42) :)
                      exact Classical.byContradiction q44)⟩

lemma columns_small : payScale.Small z.K :=
  Scale.small_hFin z.ports_mod

lemma legal_src : Legal (fun j => z.H.Load (z.quote j)) := by exact fun I => plot_fun fun J r x a => Plot.app (Plates.legal_load (H z) J) (Plot.app (legal_quote z J) a)

lemma legal_duct :
    Legal (z.duct) := by unfold duct; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Marquee.legal_tube (upper z) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                           (plot_id J_1)))) a_1

lemma legal_tube : Legal z.ask.tube :=
  (show Legal (fun j => z.duct (z.quote j) (z.order j)) from by
    unfold duct; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Marquee.legal_tube (upper z) J) (Plot.app (legal_quote z J) a)) (Plot.app (legal_ieval_const (order z) J) a))

lemma legal_rate : Legal (fun j => z.H.G.res (z.quote j).floor) := by
  change Legal (fun j => z.H.G.res' (z.quote j).floor (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := (H z).toSettings
                                                           let q3 := q2.G
                                                           let q4 := Quote.floor (quote z j)
                                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                           let q8 := Q 300000000
                                                           let q9 := Tropic.Step.zero q7
                                                           have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Q_large _))
                                                             (Tropic.Step.of_zero q7 q8 true q5)
                                                           let q12 := Tropic.Step.one q7
                                                           have q13 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q12 (@And.right _ _ (@QS_cmp _)) q11
                                                           have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                           let q15 := Ej 0
                                                           have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q15 (Ej 50) q12) (@Iff.refl _) q14
                                                           let q17 := Scale.v (EjS 50)
                                                           let q18 := Tropic.Step.cost q7 q17
                                                           let q19 := Scale.v q3
                                                           let q20 := Slack 580000000
                                                           let q21 := Slack 0
                                                           let q22 := Tropic.Op.sub q7 q20 q21
                                                           let q23 := Q 510000000
                                                           let q24 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q18) fun h => Tropic.Step.cost q7 q19)
                                                                                              (Tropic.fork q7 2 (fun h => q19) fun h => q17)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q12) fun h => Ej 50) (Tropic.fork q7 6 (fun h => q4)
                                                                                              (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q20) fun h => q20)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q21)
                                                             fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 11 (fun h => q15) fun h => q22)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 q19 q17) fun h =>
                                                             Tropic.Op.sub q7 q4 q20) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q21 q23) (Tropic.fork q7 16 (fun h => q23) fun h => Tropic.Op.sub q7 q15 q23)))) }
                                                           have q25 := Tropic.spot_intro q7 q24 1 (Tropic.Step.cost q7 q19) 15 rfl rfl
                                                           have q26 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q19) q20)
                                                           have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
                                                           have q28 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q29 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q19 q12) (@Iff.refl _) (And.right (And.right q28))
                                                           let q30 := Tropic.Step.two q7
                                                           have q31 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q19) q20)
                                                           have q32 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q24 2 q19 15 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q29) q31
                                                           have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q25 q27) _ q32
                                                           have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl)
                                                           have q36 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q35)
                                                           have q39 := fun (q37 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                                                           have q44 := fun (q34 : Tropic.Cmp q7 q30 q18 q12) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q18 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) q34 q39 (Tropic.Mag.twoMark q7 q15) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q18 15 rfl rfl) _
                                                             (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 (Ej 50) 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16) q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 (Ej 50) 15 rfl rfl) q16 q13 _ q42 (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
                                                             (Tropic.Mag.finish _ _ q43 :)
                                                           have q45 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q24 0 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q17 15 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39 q31
                                                           have q48 := Tropic.Lin.ofGood _ _ false q17 true _ _ (@Tropic.spot_intro q7 q24 13 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q19 q17) rfl)
                                                           have q53 := Tropic.Lin.ofGood _ _ false q19 true _ _ (@Tropic.spot_intro q7 q24 13 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q19 q17) rfl)
                                                           have q57 := fun (q51 : ¬Tropic.Cmp q7 q30 q19 q17) => have q52 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 3 q17 15 rfl rfl) q51 :);
                                                             have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q53 :);
                                                             have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q19 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 13 _ 15 rfl rfl) q17 _
                                                             (Tropic.spot_intro q7 q24 3 q17 15 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 2 q19 15 rfl rfl) (@Tropic.Op.subRow q7 q19 q17))) _ q54 :);
                                                             (Tropic.Lin.finish q7 q24 false q19 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q7 q24 2 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q55 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q29) :)
                                                           have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                           have q60 := fun (q46 : ¬Tropic.Cmp q7 q30 q17 q19) => have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 2 q19 15 rfl rfl) q46 :);
                                                             have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _
                                                             (@Tropic.Lin.ofZero q7 q24 _ q17 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 13 _ 15 rfl rfl) q17 _ (Tropic.spot_intro q7 q24 3 q17 15 rfl rfl) q19 _
                                                             (Tropic.spot_intro q7 q24 2 q19 15 rfl rfl) (@Tropic.Op.subRow q7 q19 q17))) _ q49 :);
                                                             (Tropic.Lin.finish q7 q24 false q17 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q7 q24 3 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q50 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q58 :)
                                                           have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q19 15 rfl rfl) (Classical.byContradiction q60) q58 q31
                                                           have q62 := Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q45 _ q61)
                                                           have q63 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 _ 15 rfl rfl) _ q62 (@Tropic.checked q7 q24 _ 15 rfl rfl)
                                                           have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) (And.right (EjS_cmp 50))
                                                             (Tropic.Step.cmp_z _ _ _ _ q16) q63
                                                           have q65 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
                                                           have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 (Ej 50) 15 rfl rfl) q16 q13 _ q64 q65
                                                           have q69 := fun (q67 : Tropic.Good q7 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q9 q20) (@And.left _ _ (@Slack_growth _))
                                                             (Tropic.Step.of_zero q7 q20 true q67)
                                                           have q70 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 7 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q20) q69 q31
                                                           have q73 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 q20)) (Tropic.Op.leSub q7 q4 q20) (@And.right _ _ (@MeshLaw.floor _ (@mesh z) _ (@client z j)))
                                                           have q74 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q7 q24 14 _ 15 rfl rfl) q73
                                                           have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 12 q22 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q21 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl)
                                                             (Tropic.Op.subRow q7 q20 q21)
                                                           have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 15 _ 15 rfl rfl) q23 _ (@Tropic.spot_intro q7 q24 16 q23 15 rfl rfl) q21 _
                                                             (Tropic.spot_intro q7 q24 9 q21 15 rfl rfl) (@Tropic.Op.subRow q7 q21 q23)) _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _
                                                             (@Tropic.spot_intro q7 q24 17 _ 15 rfl rfl) q23 _ (@Tropic.spot_intro q7 q24 16 q23 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 11 q15 15 rfl rfl) (@Tropic.Op.subRow q7 q15 q23)))
                                                           have q88 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q87)
                                                           have q91 := fun (q89 : ¬Tropic.Good q7 true false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q9 q20) (@And.left _ _ (@Slack_growth _))
                                                             (Tropic.Step.sign_cover _ _ q89)
                                                           have q92 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) (Classical.byContradiction q91)
                                                           have q93 := Tropic.Lin.plus _ _ _ _ _ q88 (Tropic.Pack.spot (Nat.pow 15 8)) q92
                                                           have q94 := And.right (And.right (And.right (Slack_growth 0)))
                                                           have q95 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q21 q23)) (Tropic.Op.eqSub q7 q21 q23) q94
                                                           have q96 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q7 q24 15 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q95)
                                                           have q98 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q15 q23)) (Tropic.Op.eqSub q7 q15 q23) (And.left (And.right (Ej_trigger 0)))
                                                           have q99 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q7 q24 17 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q98)
                                                           have q105 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 7 _ 15 rfl rfl) (Tropic.Mag.rootMark q7 q20)
                                                           have q106 := Tropic.Mag.ofUnit _ _ q20 _ q35
                                                           have q107 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
                                                           have q108 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q21 q12) (@Iff.refl _) (Slack_gap q107)
                                                           have q112 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) 15 rfl rfl
                                                           have q114 := fun (q104 : Tropic.Cmp q7 q30 q21 q20) => have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q21 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) q104 (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q7 q20) :); have q110 := (Tropic.Mag.plus _ _ _ _
                                                             (@Tropic.Mag.weak q7 q24 q20 q30 q20 _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 7 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q20) q69
                                                             (@Tropic.Mag.twoMark q7 q20)) _ q109 :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q105) _ q110 :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q21 15 rfl rfl) q108 q13 _ q111 q112 :); (Tropic.Mag.finish _ _ q113 :)
                                                           have q115 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) q114
                                                           have q120 := fun (q103 : ¬Tropic.Cmp q7 q30 q21 q22) => have q116 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q24 12 q22 15 rfl rfl) q103 :);
                                                             have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q115 (Tropic.Pack.spot (Nat.pow 15 12)) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _ _
                                                             (@Tropic.Lin.ofZero q7 q24 _ q21 _ (@Tropic.Lin.rzNeg q7 q24 _ q86)) _ q117 :);
                                                             (Tropic.Lin.finish q7 q24 true q21 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q7 q24 9 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 12)))) q118 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q9 q21)
                                                             (@And.left _ _ (Slack_growth 0))) :)
                                                           have q121 := And.left (And.right (And.right (Slack_growth 580000000)))
                                                           have q122 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q20 q21) q121
                                                           have q124 := fun (q102 : Tropic.Good q7 true false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120) (Tropic.Step.cmp_z _ _ _ _ q108)
                                                             (Tropic.Step.sign_zero _ _ q102 q122)
                                                           have q126 := fun (q85 : ¬Tropic.Promo q7 true q22 q15) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 11 q15 15 rfl rfl) q85 :);
                                                             have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q97 (Tropic.Pack.spot (Nat.pow 15 17)) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q96 _ q100 :);
                                                             (Tropic.Lin.finish q7 q24 true q22 false (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q7 q24 12 q22 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 15 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 15 11))))))) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q101) 0
                                                                (@Tropic.checked q7 q24 _ 15 rfl rfl) q124 :)
                                                           have q127 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q126)
                                                           have q128 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120) (Tropic.Step.cmp_z _ _ _ _ q108)
                                                           have q129 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q24 11 q15 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 10 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q15)
                                                             (Tropic.Step.cmp_link _ q30 _ _ q127 q128) q31
                                                           have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q30 q22 _ (Tropic.spot_intro q7 q24 12 q22 15 rfl rfl) q15 _
                                                             (Tropic.spot_intro q7 q24 11 q15 15 rfl rfl) q127 q128 q31) _ (@Tropic.Mag.weak q7 q24 _ q30 q21 _ (Tropic.spot_intro q7 q24 9 q21 15 rfl rfl) q22 _
                                                             (Tropic.spot_intro q7 q24 12 q22 15 rfl rfl) (Classical.byContradiction q120) (Tropic.Step.cmp_z _ _ _ _ q108) q31))
                                                           have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ q35) _ (@Tropic.Mag.marked q7 q24 _ q15 _
                                                             (@Tropic.spot_intro q7 q24 10 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ q15 q19 (Tropic.Mag.leftMark _ _ _ _ q26)))) _ q130
                                                           have q132 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))))) 15 rfl rfl
                                                           have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q21 15 rfl rfl) q108 q13 _ q131 q132
                                                           have q135 := fun (q1 : ¬Scale.Mod q3 q4) => have q79 := (fun (q77 : Tropic.Good q7 true true q4) => have q78 := (Tropic.Step.sign_zero q7 q4 (@And.left _ _ (@MeshLaw.floor _
                                                             (@mesh z) _ (@client z j))) q77 :); (Tropic.Step.cmp_z q7 q19 q4 q12 q1 q78 :) :); have q81 := (fun (q71 : ¬Tropic.Cmp q7 q30 q4 q20) =>
                                                             have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) q71 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 15 8))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q4 _
                                                             (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 14 _ 15 rfl rfl) q20 _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q24 6 q4 15 rfl rfl)
                                                             (@Tropic.Op.subRow q7 q4 q20))) _ q75 :); (Tropic.Lin.finish q7 q24 true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q7 q24 6 q4 15 rfl rfl) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) q76 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q79 :) :);
                                                             have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 6 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q20 15 rfl rfl) (Classical.byContradiction q81)
                                                             (Tropic.Step.cmp_z q7 q19 q4 q12 q1) q31 :); have q83 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ q35) _
                                                             (@Tropic.Mag.marked q7 q24 _ q20 _ (@Tropic.spot_intro q7 q24 7 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q20 q26))) _ (Tropic.Mag.plus _ _ _ _ q70 _ q82) :);
                                                             have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 4 q12 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q4 15 rfl rfl) q1 q13 _ q83
                                                             (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q134 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q84) q133 :); (Tropic.Mag.finish _ _ q134 :)
                                                           exact Classical.byContradiction q135)))
  (set_option backward.isDefEq.respectTransparency false in
   let q6 := (H z).toSettings
   let q7 := q6.G
   let q9 := fixed ℝ
   have q67 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q68 : Tropic.Kit := { K := NSA.Obj.El q9, field := instFieldHy, order := instLinearOrderHy, strict := q67 }
   let q69 := Q 300000000
   let q70 := Tropic.Step.zero q68
   have q72 := fun (q66 : Tropic.Good q68 false false q69) => @Iff.mp (0 < q69) (¬Tropic.Good q68 true true q69) (Tropic.Op.ltNot q68 q70 q69) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q68 q69 true q66)
   let q73 := Scale.v q6.r
   let q74 := Tropic.Step.one q68
   have q75 := Tropic.Step.cmp_link q68 q73 q69 q74 (@And.right _ _ (@QS_cmp _)) q72
   have q76 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   let q77 := Ej 0
   let q78 := Ej 50
   have q79 := @Iff.mp _ (¬Tropic.Cmp q68 q77 q78 q74) (@Iff.refl _) q76
   let q80 := Scale.v (EjS 50)
   let q81 := Tropic.Step.cost q68 q80
   let q82 := Scale.v q7
   let q83 := Tropic.Step.cost q68 q82
   let q84 := Tropic.fork q68 1 (Tropic.fork q68 0 (fun h => q81) fun h => q83) (Tropic.fork q68 2 (fun h => q82) fun h => q80)
   let q85 := Tropic.fork q68 4 (fun h => q74) fun h => q78
   let q86 := Slack 580000000
   let q87 := Tropic.Step.cost q68 q86
   let q88 := Tropic.fork q68 7 (fun h => q87) fun h => q86
   let q89 := Slack 0
   let q90 := Tropic.Step.cost q68 q77
   let q91 := Tropic.Op.sub q68 q86 q89
   let q92 := Tropic.fork q68 10 (Tropic.fork q68 9 (fun h => q89) fun h => q90) (Tropic.fork q68 11 (fun h => q77) fun h => q91)
   let q93 := Tropic.Op.sub q68 q82 q80
   let q94 := fun (h : ℕ) => q93
   let q96 := Q 510000000
   let q97 := Tropic.Op.sub q68 q89 q96
   let q98 := Tropic.Op.sub q68 q77 q96
   let q99 := Tropic.fork q68 15 (fun h => q97) (Tropic.fork q68 16 (fun h => q96) fun h => q98)
   let q101 := Tropic.Mag.join q68 q77 q82
   let q102 := Tropic.Mag.join q68 q101 q86
   have q103 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q68 q102)
   have q105 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q6)))
   let q106 := Scale.v q6.h
   have q107 := @Iff.mp _ (¬Tropic.Cmp q68 q106 q82 q74) (@Iff.refl _) (And.right (And.right q105))
   let q108 := Tropic.Step.two q68
   have q115 := fun (q113 : Tropic.Good q68 false false q81) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q113)
   have q143 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q68 q102)
   have q148 := fun (q146 : Tropic.Good q68 false false q86) => @Iff.mp (0 < q86) (¬Tropic.Good q68 true true q86) (Tropic.Op.ltNot q68 q70 q86) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q68 q86 true q146)
   have q173 := fun (q171 : ¬Tropic.Good q68 true false q86) => @Iff.mp (0 < q86) (¬Tropic.Good q68 true true q86) (Tropic.Op.ltNot q68 q70 q86) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.sign_cover _ _ q171)
   have q176 := And.right (And.right (And.right (Slack_growth 0)))
   have q177 := @Iff.mp _ (Tropic.Good q68 false false q97) (Tropic.Op.eqSub q68 q89 q96) q176
   have q180 := @Iff.mp _ (Tropic.Good q68 false false q98) (Tropic.Op.eqSub q68 q77 q96) (And.left (And.right (Ej_trigger 0)))
   have q190 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
   have q191 := @Iff.mp _ (¬Tropic.Cmp q68 q86 q89 q74) (@Iff.refl _) (Slack_gap q190)
   have q203 := And.left (And.right (And.right (Slack_growth 580000000)))
   have q204 := @Iff.mp _ (Tropic.Good q68 true true q91) (Tropic.Op.leSub q68 q86 q89) q203
   have q239 := @Iff.mp _ (Tropic.Good q68 false false q93) (Tropic.Op.eqSub q68 q82 q80) rfl
   have q317 := fun (q220 : NSA.Obj.El (Tests z)) => have q223 := (Tropic.spot_intro q68 ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88)))
                                                                                              (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h => Tropic.Op.sub q68 (Quote.floor
     (quote z q220)) q86) q99)) }) 4 q74 15 rfl rfl :); have q224 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q223) :); have q226 := (Tropic.Mag.ofUnit q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q224 :); have q228 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 5 q78 15 rfl rfl :); have q231 := (fun (q222 : Tropic.Cmp q68 q108 q81 q74) => have q225 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q68 _ 0 q81 15 rfl rfl) _ _ q223 q222 q115 (Tropic.Mag.twoMark q68 q77) :); have q227 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q68 _ 0 q81 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q226 _ q225)
     (@Tropic.checked q68 _ _ 15 rfl rfl) :); have q229 := (Tropic.Mag.weak _ _ _ _ _ _ q228 _ _ q223 (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q79) q227 :); have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q68 _ 4 q74 15 rfl rfl) _ _ (@Tropic.spot_intro q68 _ 5 q78 15 rfl rfl) q79 q75 _ q229 (@Tropic.checked q68 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q230 :) :); have q232 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 0 q81 15 rfl rfl :); have q233 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 3 q80 15 rfl rfl :); have q234 := (Tropic.Mag.weak _ _ _ q108 _ _ q232 _ _ q233 (Tropic.Step.cost_ub _ _ q231) q115 (Tropic.Mag.twoMark q68 q102) :);
     have q236 := (Tropic.spot_intro q68 ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14
     (Tropic.fork q68 13 q94 fun h => Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 2 q82 15 rfl rfl :); have q238 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 13 q93 15 rfl rfl :); have q240 := (Tropic.Lin.ofGood _ _ false q80 true _ _ q238 q239 :); have q244 := (Tropic.Lin.ofZero _ _ false q82 _
     (@Tropic.Lin.radd q68 _ q93 _ q238 q80 _ q233 q82 _ q236 (@Tropic.Op.subRow q68 q82 q80)) :); have q246 := (Tropic.Lin.ofGood _ _ false q82 true _ _ q238 q239 :); have q249 := (fun (q243 : ¬Tropic.Cmp q68 q108 q82 q80) =>
     have q245 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q233 q243 :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q245 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q246 :);
     (Tropic.Lin.finish q68 ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14
     (Tropic.fork q68 13 q94 fun h => Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) false q82 true (Tropic.Pack.spot (Nat.pow 15 2)) q236 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))
     (Tropic.Lin.plus _ _ _ _ _ q244 _ q247) 0 (@Tropic.checked q68 _ _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q107) :) :); have q250 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q249) (Tropic.Step.cmp_z _ _ _ _ q107) :);
     have q252 := (fun (q235 : ¬Tropic.Cmp q68 q108 q80 q82) => have q237 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q236 q235 :); have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q237 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 13))) q240 :); have q242 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q68 _ _ q80 _ (@Tropic.Lin.radd q68 _ q93 _ (@Tropic.spot_intro q68 _ 13 q93 15 rfl rfl) q80 _ q233 q82 _
     (@Tropic.spot_intro q68 _ 2 q82 15 rfl rfl) (@Tropic.Op.subRow q68 q82 q80))) _ q241 :); (Tropic.Lin.finish q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) false q80 false (Tropic.Pack.spot (Nat.pow 15 3)) q233 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
     (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q242 0 (@Tropic.checked q68 _ _ 15 rfl rfl) q250 :) :);
     have q253 := (Tropic.Mag.weak _ _ _ _ _ _ q233 _ _ (@Tropic.spot_intro q68 _ 2 q82 15 rfl rfl) (Classical.byContradiction q252) q250 (Tropic.Mag.twoMark q68 q102) :); have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q68 _ q102 _
     (@Tropic.Mag.marked q68 _ q102 q82 _ (@Tropic.spot_intro q68 _ 1 q83 15 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q103)) _ (@Tropic.Mag.weak q68 _ q102 q108 q82 _ (@Tropic.spot_intro q68 _ 2 q82 15 rfl rfl) q83 _
     (@Tropic.spot_intro q68 _ 1 q83 15 rfl rfl) (Tropic.Step.cost_lb q68 q82) (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.twoMark q68 q102))) _ (Tropic.Mag.plus _ _ _ _ q234 _ q253) :); have q255 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q68 _ 0 q81 15 rfl rfl) _ q254 (@Tropic.checked q68 _ _ 15 rfl rfl) :); have q256 := (Tropic.Mag.weak _ _ _ _ _ _ q228 _ _ q223 (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q79) q255 :);
     have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q68 _ 4 q74 15 rfl rfl) _ _ (@Tropic.spot_intro q68 _ 5 q78 15 rfl rfl) q79 q75 _ q256 (@Tropic.checked q68 _ _ 15 rfl rfl) :); have q259 := (Tropic.Op.leSub q68
     (Quote.floor (quote z q220)) q86 :); have q260 := (@Iff.mp _ (Tropic.Good q68 true true (Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86)) q259 (@And.right _ _ (@MeshLaw.floor _ (@mesh z) _ (@client z q220))) :);
     have q261 := (Tropic.spot_intro q68 ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14
     (Tropic.fork q68 13 q94 fun h => Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 14 (Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) 15 rfl rfl :); have q262 := (Tropic.Lin.ofGood _ _ _ (Quote.floor
     (quote z q220)) _ _ _ q261 q260 :); have q263 := (Tropic.spot_intro q68 ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88)))
                                                                                  (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h => Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 8 q86 15 rfl rfl :);
     have q273 := (Tropic.spot_intro q68 ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14
     (Tropic.fork q68 13 q94 fun h => Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 6 (Quote.floor (quote z q220)) 15 rfl rfl :); have q279 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 15 q97 15 rfl rfl :); have q280 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 16 q96 15 rfl rfl :); have q281 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 9 q89 15 rfl rfl :); have q282 := (Tropic.Lin.radd _ _ _ _ q279 _ _ q280 _ _ q281 (Tropic.Op.subRow q68 q89 q96) :); have q283 := (Tropic.Lin.rzNeg _ _ _
     (@Tropic.Lin.radd q68 _ q98 _ (@Tropic.spot_intro q68 _ 17 q98 15 rfl rfl) q96 _ q280 q77 _ (@Tropic.spot_intro q68 _ 11 q77 15 rfl rfl) (@Tropic.Op.subRow q68 q77 q96)) :); have q284 := (Tropic.Lin.rzPlus _ _ _
     (@Tropic.Lin.radd q68 _ q91 _ (@Tropic.spot_intro q68 _ 12 q91 15 rfl rfl) q89 _ (@Tropic.spot_intro q68 _ 9 q89 15 rfl rfl) q86 _ q263 (Tropic.Op.subRow q68 q86 q89)) _ (Tropic.Lin.rzPlus _ _ _ q282 _ q283) :);
     have q285 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q91 _ q284) (Tropic.Pack.spot (Nat.pow 15 8)) (@Tropic.Lin.ofGood q68 _ _ q91 _ q86 _ q263 (Classical.byContradiction q173)) :);
     have q286 := (Tropic.Lin.ofGood _ _ _ q91 _ _ _ q279 (Tropic.Step.of_zero _ _ true q177) :); have q287 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 11 q77 15 rfl rfl :); have q288 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 17 q98 15 rfl rfl :); have q289 := (Tropic.Lin.ofGood _ _ _ q91 _ _ _ q288 (Tropic.Step.of_zero _ _ false q180) :); have q294 := (Tropic.Lin.ofZero _ _ true q89 _
     (@Tropic.Lin.rzNeg q68 _ _ (@Tropic.Lin.radd q68 _ q91 _ (@Tropic.spot_intro q68 _ 12 q91 15 rfl rfl) q89 _ q281 q86 _ q263 (Tropic.Op.subRow q68 q86 q89))) :); have q298 := (fun (q295 : Tropic.Cmp q68 q108 q89 q86) =>
     have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q68 _ q86 _ (@Tropic.Mag.ofUnit q68 _ q86 _ (Tropic.Mag.ofOne _ _ _ q223)) _ (@Tropic.Mag.marked q68 _ q86 q86 _ (@Tropic.spot_intro q68 _ 7 q87 15 rfl rfl)
     (Tropic.Mag.rootMark q68 q86))) _ (@Tropic.Mag.plus q68 _ q86 _ (@Tropic.Mag.weak q68 _ q86 q108 q86 _ q263 q87 _ (@Tropic.spot_intro q68 _ 7 q87 15 rfl rfl) (Tropic.Step.cost_lb q68 q86) q148 (Tropic.Mag.twoMark q68 q86)) _
     (@Tropic.Mag.weak q68 _ q86 q108 q89 _ q281 q86 _ q263 q295 (Tropic.Step.cmp_z _ _ _ _ q191) (Tropic.Mag.twoMark q68 q86))) :); have q297 := (Tropic.Mag.forceOut _ _ _ _ _ _ q223 _ _ q281 q191 q75 _ q296
     (@Tropic.checked q68 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q297 :) :); have q299 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 12 q91 15 rfl rfl :); have q303 := (fun (q293 : ¬Tropic.Cmp q68 q108 q89 q91) => have q300 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q299 q293 :);
     have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q263 q298) (Tropic.Pack.spot (Nat.pow 15 12)) q300 :); (Tropic.Lin.finish q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) true q89 true (Tropic.Pack.spot (Nat.pow 15 9)) q281 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
     (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 12))))
     (Tropic.Lin.plus _ _ _ _ _ q294 _ q301) 0 (@Tropic.checked q68 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q68 q70 q89) (@And.left _ _ (Slack_growth 0))) :) :); have q305 := (fun (q292 : Tropic.Good q68 true false q91) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q303) (Tropic.Step.cmp_z _ _ _ _ q191) (Tropic.Step.sign_zero _ _ q292 q204) :); have q307 := (fun (q278 : ¬Tropic.Promo q68 true q91 q77) => have q290 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q287 q278) (Tropic.Pack.spot (Nat.pow 15 17)) q289 :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 15))) q286 _ q290 :); (Tropic.Lin.finish q68 ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92
     (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h => Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) true q91 false (Tropic.Pack.spot (Nat.pow 15 12)) (@Tropic.spot_intro q68 _ 12 q91 15 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17))
     (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))))) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q285 _ q291) 0 (@Tropic.checked q68 _ _ 15 rfl rfl) q305 :) :); have q308 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q307) :); have q309 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q303) (Tropic.Step.cmp_z _ _ _ _ q191) :); have q310 := (Tropic.spot_intro q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) 10 q90 15 rfl rfl :); have q311 := (Tropic.Mag.weak _ _ _ q108 _ _ q287 _ _ q310 (Tropic.Step.cost_lb q68 q77) (Tropic.Step.cmp_link _ q108 _ _ q308 q309)
     (Tropic.Mag.twoMark q68 q102) :); have q312 := (Tropic.Mag.plus _ _ _ _ q311 _ (@Tropic.Mag.plus q68 _ q102 _ (@Tropic.Mag.weak q68 _ q102 q108 q91 _ q299 q77 _ q287 q308 q309 (Tropic.Mag.twoMark q68 q102)) _
     (@Tropic.Mag.weak q68 _ q102 q108 q89 _ q281 q91 _ q299 (Classical.byContradiction q303) (Tropic.Step.cmp_z _ _ _ _ q191) (Tropic.Mag.twoMark q68 q102))) :); have q313 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q68 _ q102 _
     (@Tropic.Mag.ofUnit q68 _ q102 _ (Tropic.Mag.ofOne _ _ _ q223)) _ (@Tropic.Mag.marked q68 _ q102 q77 _ (@Tropic.spot_intro q68 _ 10 q90 15 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q103))) _ q312 :);
     have q314 := (Tropic.Mag.forceOut _ _ _ _ _ _ q223 _ _ (@Tropic.spot_intro q68 _ 9 q89 15 rfl rfl) q191 q75 _ q313 (@Tropic.checked q68 _ _ 15 rfl rfl) :); have q316 := (fun (q221 : ¬Scale.Mod q7 (Quote.floor (quote z q220))) =>
     have q269 := (fun (q266 : Tropic.Good q68 true true (Quote.floor (quote z q220))) => have q267 := (Tropic.Step.sign_zero q68 (Quote.floor (quote z q220)) (@And.left _ _ (@MeshLaw.floor _ (@mesh z) _ (@client z q220))) q266 :);
     (Tropic.Step.cmp_z q68 q82 (Quote.floor (quote z q220)) q74 q221 q267 :) :); have q271 := (fun (q258 : ¬Tropic.Cmp q68 q108 (Quote.floor (quote z q220)) q86) => have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q263 q258) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q262 :); have q265 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q68 _ _ _ _ (@Tropic.Lin.radd q68 _ _ _
     (@Tropic.spot_intro q68 _ 14 _ 15 rfl rfl) q86 _ (@Tropic.spot_intro q68 _ 8 q86 15 rfl rfl) _ _ (@Tropic.spot_intro q68 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow q68 _ q86))) _ q264 :); (Tropic.Lin.finish q68
     ({ base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => Quote.floor (quote z q220)) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     Tropic.Op.sub q68 (Quote.floor (quote z q220)) q86) q99)) }) true (Quote.floor (quote z q220)) true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q68 _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 14))))) q265 0 (@Tropic.checked q68 _ _ 15 rfl rfl) q269 :) :); have q272 := (Tropic.Step.cmp_z q68 q82 (Quote.floor (quote z q220)) q74 q221 :); have q274 := (Tropic.Mag.weak _ _ _ _ _ _ q273 _ _ q263
     (Classical.byContradiction q271) q272 (Tropic.Mag.twoMark q68 q102) :); have q275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q68 _ q102 q108 q86 _ (@Tropic.spot_intro q68 _ 8 q86 15 rfl rfl) q87 _
     (@Tropic.spot_intro q68 _ 7 q87 15 rfl rfl) (Tropic.Step.cost_lb q68 q86) q148 (Tropic.Mag.twoMark q68 q102)) _ q274 :); have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q68 _ q102 _ (@Tropic.Mag.ofUnit q68 _ q102 _
     (Tropic.Mag.ofOne _ _ _ q223)) _ (@Tropic.Mag.marked q68 _ q102 q86 _ (@Tropic.spot_intro q68 _ 7 q87 15 rfl rfl) q143)) _ q275 :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _ q223 _ _
     (@Tropic.spot_intro q68 _ 6 _ 15 rfl rfl) q221 q75 _ q276 (@Tropic.checked q68 _ _ 15 rfl rfl) :); have q315 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q257 q277) q314 :); (Tropic.Mag.finish _ _ q315 :) :);
     (Classical.byContradiction q316 :)
   exact fun (q1 : Probe) => have q219 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Tests z)) (q5 : Plot q4) => have q11 := (fun (q8 : NSA.Obj.El q2.obj) =>
     @instMulHy._proof_1 ℝ Real.instMul (Quote.y (quote z (q4 q8)) - Slot.mu (Quote.s (quote z (q4 q8)))) (Slot.nu (Quote.s (quote z (q4 q8)))) :); have q12 := (@legal_auto _ _ _ (instAllLegalEl (fixed
     (Option Unit))) Transfer.Prog.empty q2 :); have q15 := (fun (q13 : NSA.Obj.El q2.obj) => @instSubHy._proof_1 ℝ Real.instSub (Quote.y (quote z (q4 q13))) (Slot.mu (Quote.s (quote z (q4 q13)))) :); have q17 := (fun
     (q16 : NSA.Obj.El q2.obj) => Quote.y._proof_1 (quote z (q4 q16)) :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => QuoteData) q12 (Plot.app (legal_quote z q2) q5) :); have q19 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
     (fun i => Quote.y (quote z (q4 i))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q18) :); have q22 := (fun (q20 : NSA.Obj.El q2.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (quote z (q4 q20)))) (Slot.ell (Quote.s
     (quote z (q4 q20)))) :); have q24 := (fun (q23 : NSA.Obj.El q2.obj) => Slot.t._proof_1 (Quote.s (quote z (q4 q23))) :); have q26 := (fun (q25 : NSA.Obj.El q2.obj) => Quote.s._proof_1 (quote z (q4 q25)) :);
     have q27 := (@Transfer.Prog.plot_push _ _ (fun ρ => Stamp) _ _ (fun i => Quote.s (quote z (q4 i))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q18) :); have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t
     (Quote.s (quote z (q4 i)))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q27) :); have q31 := (fun (q29 : NSA.Obj.El q2.obj) => HB.ell._proof_1 (Slot.I (Quote.s (quote z (q4 q29)))) :); have q33 := (fun (q32 : NSA.Obj.El q2.obj) =>
     Slot.I._proof_1 (Quote.s (quote z (q4 q32))) :); have q34 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (Quote.s (quote z (q4 i)))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q27) :);
     have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (Quote.s (quote z (q4 i)))) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q34) :); have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
     Slot.mu (Quote.s (quote z (q4 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q35) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q36) :); have q40 := (fun
     (q38 : NSA.Obj.El q2.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (quote z (q4 q38)))) ((Slot.a (Quote.s (quote z (q4 q38))))⁻¹ - (Slot.b (Quote.s (quote z (q4 q38))))⁻¹) :); have q43 := (fun (q41 : NSA.Obj.El q2.obj) =>
     @instSubHy._proof_1 ℝ Real.instSub ((Slot.a (Quote.s (quote z (q4 q41))))⁻¹) ((Slot.b (Quote.s (quote z (q4 q41))))⁻¹) :); have q46 := (fun (q44 : NSA.Obj.El q2.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (Quote.s (quote z
     (q4 q44)))) :); have q49 := (fun (q47 : NSA.Obj.El q2.obj) => HB.a._proof_1 (Slot.I (Quote.s (quote z (q4 q47)))) :); have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (Quote.s (quote z (q4 i)))) q12
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q34) :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q50) :); have q54 := (fun (q52 : NSA.Obj.El q2.obj) =>
     @instInvHy._proof_1 ℝ Real.instInv (Slot.b (Quote.s (quote z (q4 q52)))) :); have q57 := (fun (q55 : NSA.Obj.El q2.obj) => HB.b._proof_1 (Slot.I (Quote.s (quote z (q4 q55)))) :); have q58 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
     ℝ) _ _ (fun i => Slot.b (Quote.s (quote z (q4 i)))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q34) :); have q59 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q58) :);
     have q60 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q59) :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.nu (Quote.s (quote z (q4 i)))) q37
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q60) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' q7 q2) (fun i => Quote.floor (quote z (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 q61) :);
     have q217 : (∀ (q63 : NSA.Obj.El q2.obj), Scale.Mod q7 (Quote.floor (quote z (q4 q63)))) := (fun (q63 : NSA.Obj.El q2.obj) => let q65 := (Quote.floor (quote z (q4 q63)) :); let q95 := (Tropic.Op.sub q68 q65 q86 :);
     let q100 : (Tropic.Basis q68) := { base := 15, env := Tropic.fork q68 8 (Tropic.fork q68 3 q84 (Tropic.fork q68 5 q85 (Tropic.fork q68 6 (fun h => q65) q88))) (Tropic.fork q68 12 q92 (Tropic.fork q68 14 (Tropic.fork q68 13 q94 fun h =>
     q95) q99)) }; have q104 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q68 q100 1 q83 15 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q103) :); have q109 := (Tropic.Mag.weak _ _ _ q108 _ _
     (Tropic.spot_intro q68 q100 2 q82 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 1 q83 15 rfl rfl) (Tropic.Step.cost_lb q68 q82) (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.twoMark q68 q102) :); have q111 := (Tropic.Mag.ofOne _ _ _
     (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) :); have q112 := (Tropic.Mag.ofUnit _ _ q77 _ (Tropic.Mag.negUnit _ _ _ q111) :); have q120 := (fun (q110 : Tropic.Cmp q68 q108 q81 q74) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q68 q100 0 q81 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) q110 q115 (Tropic.Mag.twoMark q68 q77) :); have q117 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q68 q100 0 q81 15 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q112 _ q116) (@Tropic.checked q68 q100 _ 15 rfl rfl) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q68 q100 5 q78 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) (@And.right _ _
     (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q79) q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 5 q78 15 rfl rfl) q79 q75 _ q118
     (@Tropic.checked q68 q100 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Mag.weak _ _ _ q108 _ _ (Tropic.spot_intro q68 q100 0 q81 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 3 q80 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q120) q115 (Tropic.Mag.twoMark q68 q102) :); have q124 := (Tropic.Lin.ofGood _ _ false q80 true _ _ (Tropic.spot_intro q68 q100 13 q93 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q68 q82 q80) rfl) :);
     have q129 := (Tropic.Lin.ofGood _ _ false q82 true _ _ (Tropic.spot_intro q68 q100 13 q93 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q68 q82 q80) rfl) :); have q133 := (fun (q127 : ¬Tropic.Cmp q68 q108 q82 q80) =>
     have q128 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q68 q100 3 q80 15 rfl rfl) q127 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q128 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 13))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q68 q100 _ q82 _ (@Tropic.Lin.radd q68 q100 q93 _ (Tropic.spot_intro q68 q100 13 q93 15 rfl rfl) q80 _
     (Tropic.spot_intro q68 q100 3 q80 15 rfl rfl) q82 _ (Tropic.spot_intro q68 q100 2 q82 15 rfl rfl) (@Tropic.Op.subRow q68 q82 q80))) _ q130 :); (Tropic.Lin.finish q68 q100 false q82 true (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.spot_intro q68 q100 2 q82 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q131 0 (@Tropic.checked q68 q100 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q107) :) :);
     have q134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) (Tropic.Step.cmp_z _ _ _ _ q107) :); have q136 := (fun (q122 : ¬Tropic.Cmp q68 q108 q80 q82) => have q123 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q68 q100 2 q82 15 rfl rfl) q122 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q68 q100 _ q80 _ (@Tropic.Lin.radd q68 q100 q93 _ (@Tropic.spot_intro q68 q100 13 q93 15 rfl rfl) q80 _ (Tropic.spot_intro q68 q100 3 q80 15 rfl rfl) q82 _ (Tropic.spot_intro q68 q100 2 q82 15 rfl rfl)
     (@Tropic.Op.subRow q68 q82 q80))) _ q125 :); (Tropic.Lin.finish q68 q100 false q80 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q68 q100 3 q80 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 13))))) q126 0 (@Tropic.checked q68 q100 _ 15 rfl rfl) q134 :) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q68 q100 3 q80 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 2 q82 15 rfl rfl)
     (Classical.byContradiction q136) q134 (Tropic.Mag.twoMark q68 q102) :); have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q104 _ q109) _ (Tropic.Mag.plus _ _ _ _ q121 _ q137) :);
     have q139 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q68 _ 0 _ 15 rfl rfl) _ q138 (@Tropic.checked q68 q100 _ 15 rfl rfl) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q68 q100 5 q78 15 rfl rfl) _ _
     (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q79) q139 :); have q141 := (Tropic.checked q68 q100 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 5 q78 15 rfl rfl) q79 q75 _ q140 q141 :); have q144 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q68 q100 7 q87 15 rfl rfl) q143 :);
     have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q102 _ q111) _ q144 :); have q149 := (Tropic.Mag.weak _ _ _ q108 _ _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 7 q87 15 rfl rfl)
     (Tropic.Step.cost_lb q68 q86) q148 (Tropic.Mag.twoMark q68 q102) :); have q152 := (@Iff.mp _ (Tropic.Good q68 true true q95) (Tropic.Op.leSub q68 q65 q86) (@And.right _ _ (@MeshLaw.floor _ (@mesh z) _ (@client z _))) :);
     have q153 := (Tropic.Lin.ofGood _ _ _ q65 _ _ _ (Tropic.spot_intro q68 q100 14 q95 15 rfl rfl) q152 :); have q164 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q68 q100 10 q90 15 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q103) :);
     have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q102 _ q111) _ q164 :); have q167 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q68 q100 12 q91 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 9 q89 15 rfl rfl) _ _
     (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) (Tropic.Op.subRow q68 q86 q89) :); have q168 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q68 q100 15 q97 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 16 q96 15 rfl rfl) _ _
     (Tropic.spot_intro q68 q100 9 q89 15 rfl rfl) (Tropic.Op.subRow q68 q89 q96) :); have q169 := (Tropic.Lin.rzPlus _ _ _ q168 _ (@Tropic.Lin.rzNeg q68 q100 _ (@Tropic.Lin.radd q68 q100 q98 _
     (@Tropic.spot_intro q68 q100 17 q98 15 rfl rfl) q96 _ (Tropic.spot_intro q68 q100 16 q96 15 rfl rfl) q77 _ (Tropic.spot_intro q68 q100 11 q77 15 rfl rfl) (@Tropic.Op.subRow q68 q77 q96))) :);
     have q170 := (Tropic.Lin.ofZero _ _ true q91 _ (Tropic.Lin.rzPlus _ _ _ q167 _ q169) :); have q174 := (Tropic.Lin.ofGood _ _ _ q91 _ _ _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) (Classical.byContradiction q173) :);
     have q175 := (Tropic.Lin.plus _ _ _ _ _ q170 (Tropic.Pack.spot (Nat.pow 15 8)) q174 :); have q178 := (Tropic.Lin.ofGood _ _ _ q91 _ _ _ (Tropic.spot_intro q68 q100 15 q97 15 rfl rfl) (Tropic.Step.of_zero _ _ true q177) :);
     have q181 := (Tropic.Lin.ofGood _ _ _ q91 _ _ _ (Tropic.spot_intro q68 q100 17 q98 15 rfl rfl) (Tropic.Step.of_zero _ _ false q180) :); have q187 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q68 q100 7 q87 15 rfl rfl)
     (Tropic.Mag.rootMark q68 q86) :); have q188 := (Tropic.Mag.ofUnit _ _ q86 _ q111 :); have q189 := (Tropic.Mag.weak _ _ _ q108 _ _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 7 q87 15 rfl rfl)
     (Tropic.Step.cost_lb q68 q86) q148 (Tropic.Mag.twoMark q68 q86) :); have q194 := (Tropic.checked q68 q100 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) 15 rfl rfl :); have q196 := (fun (q186 : Tropic.Cmp q68 q108 q89 q86) =>
     have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q68 q100 9 q89 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) q186 (Tropic.Step.cmp_z _ _ _ _ q191) (Tropic.Mag.twoMark q68 q86) :);
     have q193 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q188 _ q187) _ (Tropic.Mag.plus _ _ _ _ q189 _ q192) :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) _ _
     (Tropic.spot_intro q68 q100 9 q89 15 rfl rfl) q191 q75 _ q193 q194 :); (Tropic.Mag.finish _ _ q195 :) :); have q197 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) q196 :); have q202 := (fun
     (q185 : ¬Tropic.Cmp q68 q108 q89 q91) => have q198 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q68 q100 12 q91 15 rfl rfl) q185 :); have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 8))) q197 (Tropic.Pack.spot (Nat.pow 15 12)) q198 :); have q200 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q68 q100 _ q89 _ (@Tropic.Lin.rzNeg q68 q100 _ q167)) _ q199 :); (Tropic.Lin.finish q68 q100 true q89 true
     (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q68 q100 9 q89 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 12)))) q200 0 (@Tropic.checked q68 q100 _ 15 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q68 q70 q89) (@And.left _ _ (Slack_growth 0))) :) :); have q206 := (fun (q184 : Tropic.Good q68 true false q91) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q191)
     (Tropic.Step.sign_zero _ _ q184 q204) :); have q208 := (fun (q166 : ¬Tropic.Promo q68 true q91 q77) => have q179 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q68 q100 11 q77 15 rfl rfl) q166 :);
     have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q179 (Tropic.Pack.spot (Nat.pow 15 17)) q181 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 15))) q178 _ q182 :); (Tropic.Lin.finish q68 q100 true q91 false (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q68 q100 12 q91 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15))
     (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 11))))))) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
     (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q175 _ q183) 0 (@Tropic.checked q68 q100 _ 15 rfl rfl) q206 :) :); have q209 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q208) :);
     have q210 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q191) :); have q211 := (Tropic.Mag.weak _ _ _ q108 _ _ (Tropic.spot_intro q68 q100 11 q77 15 rfl rfl) _ _
     (Tropic.spot_intro q68 q100 10 q90 15 rfl rfl) (Tropic.Step.cost_lb q68 q77) (Tropic.Step.cmp_link _ q108 _ _ q209 q210) (Tropic.Mag.twoMark q68 q102) :); have q212 := (Tropic.Mag.plus _ _ _ _ q211 _ (@Tropic.Mag.plus q68 q100 q102 _
     (@Tropic.Mag.weak q68 q100 q102 q108 q91 _ (Tropic.spot_intro q68 q100 12 q91 15 rfl rfl) q77 _ (Tropic.spot_intro q68 q100 11 q77 15 rfl rfl) q209 q210 (Tropic.Mag.twoMark q68 q102)) _ (@Tropic.Mag.weak q68 q100 q102 q108 q89 _
     (Tropic.spot_intro q68 q100 9 q89 15 rfl rfl) q91 _ (Tropic.spot_intro q68 q100 12 q91 15 rfl rfl) (Classical.byContradiction q202) (Tropic.Step.cmp_z _ _ _ _ q191) (Tropic.Mag.twoMark q68 q102))) :);
     have q213 := (Tropic.checked q68 q100 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))))) 15 rfl rfl :);
     have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 9 q89 15 rfl rfl) q191 q75 _ (Tropic.Mag.plus _ _ _ _ q165 _ q212) q213 :); have q216 := (fun
     (q64 : ¬Scale.Mod q7 q65) => have q158 := (fun (q156 : Tropic.Good q68 true true q65) => have q157 := (Tropic.Step.sign_zero q68 q65 (@And.left _ _ (@MeshLaw.floor _ (@mesh z) _ (@client z _))) q156 :);
     (Tropic.Step.cmp_z q68 q82 q65 q74 q64 q157 :) :); have q160 := (fun (q150 : ¬Tropic.Cmp q68 q108 q65 q86) => have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) q150 :);
     have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q153 :); have q155 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q68 q100 _ q65 _
     (@Tropic.Lin.radd q68 q100 q95 _ (@Tropic.spot_intro q68 q100 14 q95 15 rfl rfl) q86 _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) q65 _ (Tropic.spot_intro q68 q100 6 q65 15 rfl rfl) (@Tropic.Op.subRow q68 q65 q86))) _ q154 :);
     (Tropic.Lin.finish q68 q100 true q65 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q68 q100 6 q65 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot
     (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) q155 0
     (@Tropic.checked q68 q100 _ 15 rfl rfl) q158 :) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q68 q100 6 q65 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 8 q86 15 rfl rfl) (Classical.byContradiction q160)
     (Tropic.Step.cmp_z q68 q82 q65 q74 q64) (Tropic.Mag.twoMark q68 q102) :); have q162 := (Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q149 _ q161) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q68 q100 4 q74 15 rfl rfl) _ _ (Tropic.spot_intro q68 q100 6 q65 15 rfl rfl) q64 q75 _ q162 (@Tropic.checked q68 q100 _ 15 rfl rfl) :); have q215 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q142 q163) q214 :); (Tropic.Mag.finish _ _ q215 :) :); (Classical.byContradiction q216 :) :); (@Plot.app _ _ _ _ _ _ _ _ q62 q217 (@plot_proof q2 _ q217) :) :);
     (@plot_fun q1 (fun i => NSA.Obj.El (Tests z)) (fun i x => Scale.R q7) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (Tests z)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn q7)
        (fun i j => Scale.res' q7 (Quote.floor (quote z j)) (q317 j)) q219 :))

set_option maxHeartbeats 4000000 in
lemma legal_target : Legal (fun j => z.H.G.res (z.M.target (z.quote j))) := by
  change Legal (fun j => z.H.G.res' (z.M.target (z.quote j)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 := (H z).toSettings
                                                                  let q3 := q2.G
                                                                  let q4 := Params.target (M z).toParams (quote z j)
                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                  let q8 := Q 300000000
                                                                  let q9 := Tropic.Step.zero q7
                                                                  have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Q_large _))
                                                                    (Tropic.Step.of_zero q7 q8 true q5)
                                                                  let q12 := Tropic.Step.one q7
                                                                  have q13 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q12 (@And.right _ _ (@QS_cmp _)) q11
                                                                  have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                                  let q15 := Ej 0
                                                                  have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q15 (Ej 50) q12) (@Iff.refl _) q14
                                                                  let q17 := Scale.v (EjS 50)
                                                                  let q18 := Tropic.Step.cost q7 q17
                                                                  let q19 := Scale.v q3
                                                                  let q20 := Slack 580000000
                                                                  let q21 := q20⁻¹
                                                                  let q22 := Tropic.Op.sub q7 q21 q4
                                                                  let q23 := Slack 0
                                                                  let q24 := Tropic.Op.sub q7 q20 q23
                                                                  let q25 := Tropic.Op.sub q7 q4 q20
                                                                  let q26 := Q 510000000
                                                                  let q27 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q18) fun h => Tropic.Step.cost q7 q19)
                                                                                                     (Tropic.fork q7 2 (fun h => q19) (Tropic.fork q7 3 (fun h => q17) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Ej 50)
                                                                                                     fun h => q4) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q20) (Tropic.fork q7 8 (fun h => q20) fun h => q22)))) (Tropic.fork q7 14
                                                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q23) fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 12 (fun h => q15) (Tropic.fork q7 13 (fun h => q24) fun h =>
                                                                    Tropic.Op.sub q7 q19 q17))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q21) fun h => q25) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 q23 q26) (Tropic.fork q7 18
                                                                    (fun h => q26) fun h => Tropic.Op.sub q7 q15 q26)))) }
                                                                  have q28 := Tropic.spot_intro q7 q27 1 (Tropic.Step.cost q7 q19) 23 rfl rfl
                                                                  have q29 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q19) q20)
                                                                  have q30 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                                                                  have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                  have q32 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q19 q12) (@Iff.refl _) (And.right (And.right q31))
                                                                  let q33 := Tropic.Step.two q7
                                                                  have q34 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q19) q20)
                                                                  have q35 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q27 2 q19 23 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q32) q34
                                                                  have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q30) _ q35
                                                                  have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl)
                                                                  have q39 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q38)
                                                                  have q42 := fun (q40 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                                                                  have q47 := fun (q37 : Tropic.Cmp q7 q33 q18 q12) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 0 q18 23 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) q37 q42 (Tropic.Mag.twoMark q7 q15) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 0 q18 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q43) (@Tropic.checked q7 q27 _ 23 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 5 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16) q44 :);
                                                                    have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 5 (Ej 50) 23 rfl rfl) q16 q13 _ q45
                                                                    (@Tropic.checked q7 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :)
                                                                  have q48 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q27 0 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 3 q17 23 rfl rfl) (Tropic.Step.cost_ub _ _ q47) q42 q34
                                                                  have q51 := Tropic.Lin.ofGood _ _ false q17 true _ _ (@Tropic.spot_intro q7 q27 14 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q19 q17) rfl)
                                                                  have q55 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 14 _ 23 rfl rfl) q17 _
                                                                    (Tropic.spot_intro q7 q27 3 q17 23 rfl rfl) q19 _ (Tropic.spot_intro q7 q27 2 q19 23 rfl rfl) (@Tropic.Op.subRow q7 q19 q17)))
                                                                  have q57 := Tropic.spot_intro q7 q27 14 (Tropic.Op.sub q7 q19 q17) 23 rfl rfl
                                                                  have q58 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q19 q17)) (Tropic.Op.eqSub q7 q19 q17) rfl
                                                                  have q61 := fun (q54 : ¬Tropic.Cmp q7 q33 q19 q17) => have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q27 3 q17 23 rfl rfl) q54 :);
                                                                    have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q56 (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q57 q58) :);
                                                                    (Tropic.Lin.finish q7 q27 false q19 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q27 2 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q59) 0 (@Tropic.checked q7 q27 _ 23 rfl rfl)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q32) :)
                                                                  have q62 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q32)
                                                                  have q64 := fun (q49 : ¬Tropic.Cmp q7 q33 q17 q19) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q27 2 q19 23 rfl rfl) q49 :);
                                                                    have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q51 :);
                                                                    have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q27 _ q17 _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 14 _ 23 rfl rfl) q17 _
                                                                    (Tropic.spot_intro q7 q27 3 q17 23 rfl rfl) q19 _ (Tropic.spot_intro q7 q27 2 q19 23 rfl rfl) (@Tropic.Op.subRow q7 q19 q17))) _ q52 :);
                                                                    (Tropic.Lin.finish q7 q27 false q17 false (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q7 q27 3 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q53 0 (@Tropic.checked q7 q27 _ 23 rfl rfl) q62 :)
                                                                  have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 2 q19 23 rfl rfl) (Classical.byContradiction q64) q62 q34
                                                                  have q66 := Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q48 _ q65)
                                                                  have q67 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 _ 23 rfl rfl) _ q66 (@Tropic.checked q7 q27 _ 23 rfl rfl)
                                                                  have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 5 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) (And.right (EjS_cmp 50))
                                                                    (Tropic.Step.cmp_z _ _ _ _ q16) q67
                                                                  have q69 := Tropic.checked q7 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) 23 rfl rfl
                                                                  have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 5 (Ej 50) 23 rfl rfl) q16 q13 _ q68 q69
                                                                  have q75 := fun (q71 : Tropic.Good q7 false false q20) => have q72 := (Iff.mpr (Tropic.Step.inv_good q7 q20 q21 rfl false false) q71 :); have q73 := (Iff.mp
                                                                    (Tropic.Step.inv_good q7 q20 q21 rfl true true) (Tropic.Step.of_zero q7 q21 true q72) :);
                                                                    (@Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q9 q20) (@And.left _ _ (@Slack_growth _)) q73 :)
                                                                  have q76 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 7 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q20) q75 q34
                                                                  have q78 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 q22 _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q4 _
                                                                    (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q21 _ (@Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (@Tropic.Op.subRow q7 q21 q4)))
                                                                  have q80 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q38) 2
                                                                  have q81 := Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.ofUnit q7 q27 q19 _ (@Tropic.Mag.negUnit q7 q27 _ (@Tropic.Mag.ofInv q7 q27 q20 _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) rfl q75)))
                                                                  have q82 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q20 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                  have q83 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q82 q13
                                                                  have q95 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q7 q27 _ (@Tropic.Lin.radd q7 q27 q22 _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q4 _
                                                                    (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (@Tropic.Op.subRow q7 q21 q4)) _ (@Tropic.Lin.radd q7 q27 q25 _
                                                                    (@Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q20 _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl)
                                                                    (@Tropic.Op.subRow q7 q4 q20)))
                                                                  have q100 := fun (q98 : ¬Tropic.Good q7 true false q21) => @Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q9 q20) (@And.left _ _ (@Slack_growth _))
                                                                    (@Iff.mp _ _ (Tropic.Step.inv_good q7 q20 q21 rfl true true) (@Tropic.Step.sign_cover q7 q21 q98))
                                                                  have q101 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (Classical.byContradiction q100)
                                                                  have q102 := @Iff.mp _ (Tropic.Good q7 true true q25) (Tropic.Op.leSub q7 q4 q20) (@And.right _ _ (@MeshLaw.target _ (@mesh z) _ (@client z j)))
                                                                  have q103 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q102
                                                                  have q104 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q103
                                                                  have q106 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q21 q4) (@And.left _ _ (@MeshLaw.target _ (@mesh z) _ (@client z j)))
                                                                  have q117 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q27 13 q24 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) (Tropic.Op.subRow q7 q20 q23)
                                                                  have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q27 _ _ (@Tropic.spot_intro q7 q27 17 _ 23 rfl rfl) q26 _ (@Tropic.spot_intro q7 q27 18 q26 23 rfl rfl) q23 _
                                                                    (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) (@Tropic.Op.subRow q7 q23 q26)) _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 _ _
                                                                    (@Tropic.spot_intro q7 q27 19 _ 23 rfl rfl) q26 _ (@Tropic.spot_intro q7 q27 18 q26 23 rfl rfl) q15 _ (Tropic.spot_intro q7 q27 12 q15 23 rfl rfl)
                                                                    (@Tropic.Op.subRow q7 q15 q26)))
                                                                  have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q27 _ (@Tropic.Lin.radd q7 q27 q22 _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q4 _
                                                                    (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (@Tropic.Op.subRow q7 q21 q4)) _ (@Tropic.Lin.radd q7 q27 q25 _
                                                                    (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q20 _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl)
                                                                    (@Tropic.Op.subRow q7 q4 q20))) _ (Tropic.Lin.rzPlus _ _ _ q117 _ q118)
                                                                  have q120 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (Classical.byContradiction q100)
                                                                  have q121 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q106
                                                                  have q122 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q121
                                                                  have q123 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q119) _ q122
                                                                  have q124 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q102
                                                                  have q125 := And.right (And.right (And.right (Slack_growth 0)))
                                                                  have q126 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q23 q26)) (Tropic.Op.eqSub q7 q23 q26) q125
                                                                  have q127 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q7 q27 17 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ true q126)
                                                                  have q128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q124 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q127
                                                                  have q130 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q15 q26)) (Tropic.Op.eqSub q7 q15 q26) (And.left (And.right (Ej_trigger 0)))
                                                                  have q131 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q7 q27 19 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q130)
                                                                  have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 q25 _ (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q20 _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) (@Tropic.Op.subRow q7 q4 q20))) _ (@Tropic.Lin.rzNeg q7 q27 _ q117)
                                                                  have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q27 _ (@Tropic.Lin.radd q7 q27 q22 _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q4 _
                                                                    (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (@Tropic.Op.subRow q7 q21 q4))) _ q136
                                                                  have q139 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q38) 2
                                                                  have q144 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
                                                                  have q145 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q23 q12) (@Iff.refl _) (Slack_gap q144)
                                                                  have q149 := Tropic.checked q7 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 15))))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 23 10)))))))) 23 rfl rfl
                                                                  have q155 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q27 7 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q20)
                                                                  have q156 := Tropic.Mag.ofUnit _ _ q20 _ q38
                                                                  have q163 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzPlus q7 q27 _ (@Tropic.Lin.radd q7 q27 q22 _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q4 _
                                                                    (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (@Tropic.Op.subRow q7 q21 q4)) _ (@Tropic.Lin.radd q7 q27 q25 _
                                                                    (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q20 _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl)
                                                                    (@Tropic.Op.subRow q7 q4 q20)))
                                                                  have q166 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) (Classical.byContradiction q100)
                                                                  have q167 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q106
                                                                  have q168 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) q166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q167
                                                                  have q180 := fun (q161 : Tropic.Cmp q7 q33 q23 q25) => have q171 := (fun (q169 : Tropic.Good q7 true false q25) => Tropic.Step.cmp_link _ _ _ _ q161
                                                                    (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Step.sign_zero _ _ q169 q102) :); have q173 := (fun (q162 : ¬Tropic.Cmp q7 q33 q25 q20) =>
                                                                    have q164 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q162 :); have q165 := (Tropic.Lin.plus _ _ _ _ _ q163 (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 23 8))) q164 :); (Tropic.Lin.finish q7 q27 true q25 false (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Lin.plus _ _ _ _ _ q165 _ q168) 0 (@Tropic.checked q7 q27 _ 23 rfl rfl) q171 :) :);
                                                                    have q174 := (Tropic.Step.cmp_link _ _ _ _ q161 (Tropic.Step.cmp_z _ _ _ _ q145) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) (Classical.byContradiction q173) q174 (Tropic.Mag.twoMark q7 q20) :);
                                                                    have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q161
                                                                    (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Mag.twoMark q7 q20) :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q27 q20 q33 q20 _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 7 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q20) q75 (Tropic.Mag.twoMark q7 q20)) _
                                                                    (Tropic.Mag.plus _ _ _ _ q175 _ q176) :); have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q156 _ q155) _ q177 :);
                                                                    have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) q145 q13 _ q178
                                                                    (@Tropic.checked q7 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q179 :)
                                                                  have q181 := Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q27 16 q25 23 rfl rfl) q180
                                                                  have q187 := And.left (And.right (And.right (Slack_growth 580000000)))
                                                                  have q188 := @Iff.mp _ (Tropic.Good q7 true true q24) (Tropic.Op.leSub q7 q20 q23) q187
                                                                  have q198 := Tropic.checked q7 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 23 10)))))))) 23 rfl rfl
                                                                  have q201 := fun (q1 : ¬Scale.Mod q3 q4) => have q87 := (fun (q79 : Tropic.Cmp q7 q33 q4 q21) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) q79 (Tropic.Step.cmp_z q7 q19 q4 q12 q1) (Tropic.Mag.twoMark q7 q19) :);
                                                                    have q85 := (Tropic.Mag.plus _ _ _ _ q81 _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q1 q13 _ q85 (@Tropic.checked q7 q27 _ 23 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) q87 :); have q92 := (fun
                                                                    (q77 : ¬Tropic.Cmp q7 q33 q4 q22) => have q89 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q77 :);
                                                                    have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q88 (Tropic.Pack.spot (Nat.pow 23 9)) q89 :);
                                                                    (Tropic.Lin.finish q7 q27 false q4 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q90) 0 (@Tropic.checked q7 q27 _ 23 rfl rfl)
                                                                    (Tropic.Step.cmp_z q7 q19 q4 q12 q1) :) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) (Classical.byContradiction q92) (Tropic.Step.cmp_z q7 q19 q4 q12 q1) q34 :); have q108 := (fun
                                                                    (q105 : Tropic.Good q7 true false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.cmp_z q7 q19 q4 q12 q1)
                                                                    (Tropic.Step.sign_zero _ _ q105 q106) :); have q110 := (fun (q94 : ¬Tropic.Cmp q7 q33 q22 q20) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q94 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q96 :);
                                                                    (Tropic.Lin.finish q7 q27 true q22 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ q97 _ q104) 0 (@Tropic.checked q7 q27 _ 23 rfl rfl) q108 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92)
                                                                    (Tropic.Step.cmp_z q7 q19 q4 q12 q1) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) (Classical.byContradiction q110) q111 q34 :); have q113 := (Tropic.Mag.plus _ _ _ _ q76 _
                                                                    (Tropic.Mag.plus _ _ _ _ q93 _ q112) :); have q114 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q27 _ _ (@Tropic.Mag.ofUnit q7 q27 _ _ q38) _
                                                                    (@Tropic.Mag.marked q7 q27 _ q20 _ (@Tropic.spot_intro q7 q27 7 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q20 q29))) _ q113 :);
                                                                    have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q1 q13 _ q114
                                                                    (@Tropic.checked q7 q27 _ 23 rfl rfl) :); have q140 := (Tropic.Mag.strong _ _ q20 _ _ _ (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) q1 q13 :); have q141 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.ofUnit q7 q27 q20 _ (@Tropic.Mag.negUnit q7 q27 _
                                                                    (@Tropic.Mag.ofInv q7 q27 q20 _ (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) rfl q75))) :);
                                                                    have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 6 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) (Classical.byContradiction q92)
                                                                    (Tropic.Step.cmp_z q7 q19 q4 q12 q1) (Tropic.Mag.twoMark q7 q20) :); have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) (Classical.byContradiction q110) q111 (Tropic.Mag.twoMark q7 q20) :); have q151 := (fun (q138 : Tropic.Cmp q7 q33 q23 q21) =>
                                                                    have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) q138
                                                                    (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Mag.twoMark q7 q20) :); have q147 := (Tropic.Mag.plus _ _ _ _ q142 _ (Tropic.Mag.plus _ _ _ _ q143 _ q146) :);
                                                                    have q148 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q139 _ q141) _ q147 :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) q145 q13 _ q148 q149 :); (Tropic.Mag.finish _ _ q150 :) :);
                                                                    have q152 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q27 15 q21 23 rfl rfl) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.ofZero _ _ true q23 _ q137) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q152 :); have q159 := (fun (q154 : Tropic.Cmp q7 q33 q23 q22) =>
                                                                    have q157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q156 _ q155) _ (@Tropic.Mag.plus q7 q27 q20 _ (@Tropic.Mag.weak q7 q27 q20 q33 q20 _
                                                                    (Tropic.spot_intro q7 q27 8 q20 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q27 7 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q20) q75 (Tropic.Mag.twoMark q7 q20)) _
                                                                    (@Tropic.Mag.plus q7 q27 q20 _ q143 _ (@Tropic.Mag.weak q7 q27 q20 q33 q23 _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) q22 _
                                                                    (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q154 (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Mag.twoMark q7 q20)))) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) q145 q13 _ q157 (@Tropic.checked q7 q27 _ 23 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q27 9 q22 23 rfl rfl) q159 :); have q186 := (fun
                                                                    (q135 : ¬Tropic.Cmp q7 q33 q23 q24) => have q182 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q27 13 q24 23 rfl rfl) q135 :);
                                                                    have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q181 (Tropic.Pack.spot (Nat.pow 23 13)) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.spot (Nat.pow 23 9)) q160 _ q183 :); (Tropic.Lin.finish q7 q27 true q23 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                                                                    (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 13)))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ q153 _ q184) 0 (@Tropic.checked q7 q27 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q9 q23) (@And.left _ _ (Slack_growth 0))) :) :);
                                                                    have q190 := (fun (q134 : Tropic.Good q7 true false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q186) (Tropic.Step.cmp_z _ _ _ _ q145)
                                                                    (Tropic.Step.sign_zero _ _ q134 q188) :); have q192 := (fun (q116 : ¬Tropic.Promo q7 true q24 q15) => have q129 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 12 q15 23 rfl rfl) q116 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q129 (Tropic.Pack.spot
                                                                    (Nat.pow 23 19)) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ q123 _ (Tropic.Lin.plus _ _ _ _ _ q128 _ q132) :); (Tropic.Lin.finish q7 q27 true q24 false
                                                                    (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q7 q27 13 q24 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 23 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.spot (Nat.pow 23 19))))) q133 0 (@Tropic.checked q7 q27 _ 23 rfl rfl) q190 :) :);
                                                                    have q193 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q192) :); have q194 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q186)
                                                                    (Tropic.Step.cmp_z _ _ _ _ q145) :); have q195 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q27 12 q15 23 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q7 q27 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q33 _ _ q193 q194) q34 :); have q196 := (Tropic.Mag.plus _ _ _ _ q195 _
                                                                    (@Tropic.Mag.plus q7 q27 _ _ (@Tropic.Mag.weak q7 q27 _ q33 q24 _ (Tropic.spot_intro q7 q27 13 q24 23 rfl rfl) q15 _
                                                                    (Tropic.spot_intro q7 q27 12 q15 23 rfl rfl) q193 q194 q34) _ (@Tropic.Mag.weak q7 q27 _ q33 q23 _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) q24 _
                                                                    (Tropic.spot_intro q7 q27 13 q24 23 rfl rfl) (Classical.byContradiction q186) (Tropic.Step.cmp_z _ _ _ _ q145) q34)) :); have q197 := (Tropic.Mag.plus _ _ _ _
                                                                    (@Tropic.Mag.plus q7 q27 _ _ (@Tropic.Mag.ofUnit q7 q27 _ _ q38) _ (@Tropic.Mag.marked q7 q27 _ q15 _ (@Tropic.spot_intro q7 q27 11 _ 23 rfl rfl)
                                                                    (@Tropic.Mag.leftMark q7 _ q15 q19 (Tropic.Mag.leftMark _ _ _ _ q29)))) _ q196 :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (Tropic.spot_intro q7 q27 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q27 10 q23 23 rfl rfl) q145 q13 _ q197 q198 :); have q200 := (Tropic.Mag.joinOut _ _ _ _
                                                                    (Tropic.Mag.joinOut _ _ _ _ q70 q115) q199 :); (Tropic.Mag.finish _ _ q200 :)
                                                                  exact Classical.byContradiction q201)))
  (set_option backward.isDefEq.respectTransparency false in
   let q6 := (H z).toSettings
   let q7 := q6.G
   let q9 := fixed ℝ
   let q10 := (M z).toParams
   let q11 := q10.K0 / 100
   have q14 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
   have q77 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q78 : Tropic.Kit := { K := NSA.Obj.El q9, field := instFieldHy, order := instLinearOrderHy, strict := q77 }
   let q79 := Q 300000000
   let q80 := Tropic.Step.zero q78
   have q82 := fun (q76 : Tropic.Good q78 false false q79) => @Iff.mp (0 < q79) (¬Tropic.Good q78 true true q79) (Tropic.Op.ltNot q78 q80 q79) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q78 q79 true q76)
   let q83 := Scale.v q6.r
   let q84 := Tropic.Step.one q78
   have q85 := Tropic.Step.cmp_link q78 q83 q79 q84 (@And.right _ _ (@QS_cmp _)) q82
   have q86 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   let q87 := Ej 0
   let q88 := Ej 50
   have q89 := @Iff.mp _ (¬Tropic.Cmp q78 q87 q88 q84) (@Iff.refl _) q86
   let q90 := Scale.v (EjS 50)
   let q91 := Tropic.Step.cost q78 q90
   let q92 := Scale.v q7
   let q93 := Tropic.Step.cost q78 q92
   let q94 := Tropic.fork q78 1 (Tropic.fork q78 0 (fun h => q91) fun h => q93) (Tropic.fork q78 2 (fun h => q92) (Tropic.fork q78 3 (fun h => q90) fun h => q84))
   let q95 := fun (h : ℕ) => q88
   let q96 := Slack 580000000
   let q97 := Tropic.Step.cost q78 q96
   let q98 := fun (h : ℕ) => q97
   let q99 := fun (h : ℕ) => q96
   let q100 := q96⁻¹
   let q102 := Slack 0
   let q103 := Tropic.Step.cost q78 q87
   let q104 := Tropic.Op.sub q78 q96 q102
   let q105 := Tropic.Op.sub q78 q92 q90
   let q106 := Tropic.fork q78 11 (Tropic.fork q78 10 (fun h => q102) fun h => q103) (Tropic.fork q78 12 (fun h => q87) (Tropic.fork q78 13 (fun h => q104) fun h => q105))
   let q107 := fun (h : ℕ) => q100
   let q109 := Q 510000000
   let q110 := Tropic.Op.sub q78 q102 q109
   let q111 := Tropic.Op.sub q78 q87 q109
   let q112 := Tropic.fork q78 17 (fun h => q110) (Tropic.fork q78 18 (fun h => q109) fun h => q111)
   let q114 := Tropic.Mag.join q78 q87 q92
   let q115 := Tropic.Mag.join q78 q114 q96
   have q116 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q78 q115)
   have q118 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q6)))
   let q119 := Scale.v q6.h
   have q120 := @Iff.mp _ (¬Tropic.Cmp q78 q119 q92 q84) (@Iff.refl _) (And.right (And.right q118))
   let q121 := Tropic.Step.two q78
   have q128 := fun (q126 : Tropic.Good q78 false false q91) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q126)
   have q143 := @Iff.mp _ (Tropic.Good q78 false false q105) (Tropic.Op.eqSub q78 q92 q90) rfl
   have q157 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q78 q115)
   have q161 := Tropic.Step.inv_good q78 q96 q100 rfl false false
   have q165 := fun (q160 : Tropic.Good q78 false false q96) => have q162 := (Tropic.Step.of_zero q78 q100 true (Iff.mpr q161 q160) :); have q163 := (Iff.mp (Tropic.Step.inv_good q78 q96 q100 rfl true true) q162 :);
     (@Iff.mp (0 < q96) (¬Tropic.Good q78 true true q96) (Tropic.Op.ltNot q78 q80 q96) (@And.left _ _ (@Slack_growth _)) q163 :)
   let q172 := Q 509999999
   have q173 := @Iff.mp _ (¬Tropic.Cmp q78 q172 q96 q84) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q191 := fun (q189 : ¬Tropic.Good q78 true false q100) => @Iff.mp (0 < q96) (¬Tropic.Good q78 true true q96) (Tropic.Op.ltNot q78 q80 q96) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
     (Tropic.Step.inv_good q78 q96 q100 rfl true true) (@Tropic.Step.sign_cover q78 q100 q189))
   have q218 := And.right (And.right (And.right (Slack_growth 0)))
   have q219 := @Iff.mp _ (Tropic.Good q78 false false q110) (Tropic.Op.eqSub q78 q102 q109) q218
   have q223 := @Iff.mp _ (Tropic.Good q78 false false q111) (Tropic.Op.eqSub q78 q87 q109) (And.left (And.right (Ej_trigger 0)))
   have q237 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
   have q238 := @Iff.mp _ (¬Tropic.Cmp q78 q96 q102 q84) (@Iff.refl _) (Slack_gap q237)
   have q281 := And.left (And.right (And.right (Slack_growth 580000000)))
   have q282 := @Iff.mp _ (Tropic.Good q78 true true q104) (Tropic.Op.leSub q78 q96 q102) q281
   have q443 := fun (q298 : NSA.Obj.El (Tests z)) => have q301 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298))
                                                                                              (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106
     (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 4 q84 23 rfl rfl :); have q302 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q301) :);
     have q304 := (Tropic.Mag.ofUnit q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99
                                              fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10
     (quote z q298)) q96) q112)) }) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q302 :); have q306 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 5 q88 23 rfl rfl :); have q309 := (fun
     (q300 : Tropic.Cmp q78 q121 q91 q84) => have q303 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q78 _ 0 q91 23 rfl rfl) _ _ q301 q300 q128 (Tropic.Mag.twoMark q78 q87) :); have q305 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q78 _ 0 q91 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q304 _ q303) (@Tropic.checked q78 _ _ 23 rfl rfl) :); have q307 := (Tropic.Mag.weak _ _ _ _ _ _ q306 _ _ q301 (And.right (EjS_cmp 50))
     (Tropic.Step.cmp_z _ _ _ _ q89) q305 :); have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q78 _ 4 q84 23 rfl rfl) _ _ (@Tropic.spot_intro q78 _ 5 q88 23 rfl rfl) q89 q85 _ q307 (@Tropic.checked q78 _ _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q308 :) :); have q310 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298))
                                                                                 (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106
     (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 0 q91 23 rfl rfl :); have q311 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 3 q90 23 rfl rfl :);
     have q312 := (Tropic.Mag.weak _ _ _ q121 _ _ q310 _ _ q311 (Tropic.Step.cost_ub _ _ q309) q128 (Tropic.Mag.twoMark q78 q115) :); have q314 := (Tropic.Lin.ofZero _ _ false q90 _ (@Tropic.Lin.radd q78 _ q105 _
     (@Tropic.spot_intro q78 _ 14 q105 23 rfl rfl) q90 _ q311 q92 _ (@Tropic.spot_intro q78 _ 2 q92 23 rfl rfl) (@Tropic.Op.subRow q78 q92 q90)) :); have q315 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 2 q92 23 rfl rfl :);
     have q317 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99
                                              fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10
     (quote z q298)) q96) q112)) }) 14 q105 23 rfl rfl :); have q318 := (Tropic.Lin.ofGood _ _ false q90 true _ _ q317 q143 :); have q321 := (Tropic.Lin.ofZero _ _ false q92 _ (@Tropic.Lin.rzNeg q78 _ _
     (@Tropic.Lin.radd q78 _ q105 _ q317 q90 _ q311 q92 _ q315 (@Tropic.Op.subRow q78 q92 q90))) :); have q325 := (fun (q320 : ¬Tropic.Cmp q78 q121 q92 q90) => have q322 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q311 q320 :);
     have q323 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q322 (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Lin.ofGood _ _ _ q92 _ _ _ q317 q143) :); (Tropic.Lin.finish q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) false q92 false (Tropic.Pack.spot
     (Nat.pow 23 2)) q315 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Lin.plus _ _ _ _ _ q321 _ q323) 0 (@Tropic.checked q78 _ _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q120) :) :); have q326 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q325) (Tropic.Step.cmp_z _ _ _ _ q120) :); have q328 := (fun (q313 : ¬Tropic.Cmp q78 q121 q90 q92) => have q316 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q315 q313 :); have q319 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 2)) q316 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q318 :); (Tropic.Lin.finish q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) false q90 false (Tropic.Pack.spot
     (Nat.pow 23 3)) q311 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Lin.plus _ _ _ _ _ q314 _ q319) 0 (@Tropic.checked q78 _ _ 23 rfl rfl) q326 :) :); have q329 := (Tropic.Mag.weak _ _ _ _ _ _ q311 _ _
     (@Tropic.spot_intro q78 _ 2 q92 23 rfl rfl) (Classical.byContradiction q328) q326 (Tropic.Mag.twoMark q78 q115) :); have q330 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q78 _ q115 _ (@Tropic.Mag.marked q78 _ q115 q92 _
     (@Tropic.spot_intro q78 _ 1 q93 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q116)) _ (@Tropic.Mag.weak q78 _ q115 q121 q92 _ (@Tropic.spot_intro q78 _ 2 q92 23 rfl rfl) q93 _ (@Tropic.spot_intro q78 _ 1 q93 23 rfl rfl)
     (Tropic.Step.cost_lb q78 q92) (Tropic.Step.cmp_z _ _ _ _ q120) (Tropic.Mag.twoMark q78 q115))) _ (Tropic.Mag.plus _ _ _ _ q312 _ q329) :); have q331 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q78 _ 0 q91 23 rfl rfl) _ q330
     (@Tropic.checked q78 _ _ 23 rfl rfl) :); have q332 := (Tropic.Mag.weak _ _ _ _ _ _ q306 _ _ q301 (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q89) q331 :); have q333 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q78 _ 4 q84 23 rfl rfl) _ _ (@Tropic.spot_intro q78 _ 5 q88 23 rfl rfl) q89 q85 _ q332 (@Tropic.checked q78 _ _ 23 rfl rfl) :); have q335 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 9 (Tropic.Op.sub q78 q100 (Params.target q10
     (quote z q298))) 23 rfl rfl :); have q336 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298))
                                                                              (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16
     (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 6 (Params.target q10 (quote z q298)) 23 rfl rfl :); have q337 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 15 q100 23 rfl rfl :);
     have q338 := (Tropic.Op.subRow q78 q100 (Params.target q10 (quote z q298)) :); have q339 := (Tropic.Lin.radd _ _ _ _ q335 _ _ q336 _ _ q337 q338 :); have q340 := (Tropic.Lin.ofZero _ _ false (Params.target q10 (quote z q298)) _
     (Tropic.Lin.rzNeg _ _ _ q339) :); have q342 := (Tropic.Mag.ofUnit _ _ q92 _ (@Tropic.Mag.negUnit q78 _ _ (@Tropic.Mag.ofInv q78 _ q96 _ (@Tropic.spot_intro q78 _ 8 q96 23 rfl rfl) q100 _ q337 rfl q165)) :);
     have q343 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q78 _ q92 _ (@Tropic.Mag.ofUnit q78 _ q92 _ (Tropic.Mag.ofOne _ _ _ q301)) 2) _ q342 :); have q355 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q78 q100 (Params.target q10
     (quote z q298))) _ (@Tropic.Lin.rzPlus q78 _ _ q339 _ (@Tropic.Lin.radd q78 _ _ _ (@Tropic.spot_intro q78 _ 16 _ 23 rfl rfl) q96 _ (@Tropic.spot_intro q78 _ 8 q96 23 rfl rfl) _ _ q336 (@Tropic.Op.subRow q78 _ q96))) :);
     have q356 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99
                                              fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10
     (quote z q298)) q96) q112)) }) 8 q96 23 rfl rfl :); have q358 := (@Iff.mp _ (Tropic.Good q78 true true (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96)) (@Tropic.Op.leSub q78 _ q96) (@And.right _ _ (@MeshLaw.target q10
     (@mesh z) _ (@client z q298))) :); have q359 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298))
                                                                                 (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106
     (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 16 (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) 23 rfl rfl :);
     have q360 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298))) _ _ _ q359 q358 :); have q361 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) (@Tropic.Lin.ofGood q78 _ _ _ _ q100 _ q337
     (Classical.byContradiction q191)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q360 :); have q363 := (@Iff.mp _ (Tropic.Good q78 true true (Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298))))
     (@Tropic.Op.leSub q78 q100 _) (@And.left _ _ (@MeshLaw.target q10 (@mesh z) _ (@client z q298))) :); have q373 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 17 q110 23 rfl rfl :);
     have q374 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99
                                              fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10
     (quote z q298)) q96) q112)) }) 18 q109 23 rfl rfl :); have q375 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 10 q102 23 rfl rfl :);
     have q376 := (Tropic.Lin.radd _ _ _ _ q373 _ _ q374 _ _ q375 (Tropic.Op.subRow q78 q102 q109) :); have q377 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q78 _ q111 _ (@Tropic.spot_intro q78 _ 19 q111 23 rfl rfl) q109 _ q374 q87 _
     (@Tropic.spot_intro q78 _ 12 q87 23 rfl rfl) (@Tropic.Op.subRow q78 q87 q109)) :); have q378 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q78 _ q104 _ (@Tropic.spot_intro q78 _ 13 q104 23 rfl rfl) q102 _
     (@Tropic.spot_intro q78 _ 10 q102 23 rfl rfl) q96 _ q356 (Tropic.Op.subRow q78 q96 q102)) _ (Tropic.Lin.rzPlus _ _ _ q376 _ q377) :); have q379 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q78 _ _ q339 _
     (@Tropic.Lin.radd q78 _ _ _ q359 q96 _ q356 _ _ q336 (@Tropic.Op.subRow q78 _ q96))) _ q378 :); have q380 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) (@Tropic.Lin.ofGood q78 _ _ q104 _ q100 _ q337
     (Classical.byContradiction q191)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (@Tropic.Lin.ofGood q78 _ _ q104 _ _ _ q335 q363) :); have q381 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q104 _ q379) _ q380 :);
     have q382 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (@Tropic.Lin.ofGood q78 _ _ q104 _ _ _ q359 q358) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))
     (@Tropic.Lin.ofGood q78 _ _ q104 _ q110 _ q373 (Tropic.Step.of_zero _ _ true q219)) :); have q383 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 12 q87 23 rfl rfl :);
     have q384 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99
                                              fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10
     (quote z q298)) q96) q112)) }) 19 q111 23 rfl rfl :); have q385 := (Tropic.Lin.ofGood _ _ _ q104 _ _ _ q384 (Tropic.Step.of_zero _ _ false q223) :); have q390 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q78 _ _
     (@Tropic.Lin.radd q78 _ _ _ q359 q96 _ q356 _ _ q336 (@Tropic.Op.subRow q78 _ q96))) _ (@Tropic.Lin.rzNeg q78 _ _ (@Tropic.Lin.radd q78 _ q104 _ (@Tropic.spot_intro q78 _ 13 q104 23 rfl rfl) q102 _ q375 q96 _ q356
     (Tropic.Op.subRow q78 q96 q102))) :); have q391 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q339) _ q390 :); have q407 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) _
     (@Tropic.Lin.rzPlus q78 _ _ q339 _ (@Tropic.Lin.radd q78 _ _ _ q359 q96 _ q356 _ _ q336 (@Tropic.Op.subRow q78 _ q96))) :); have q409 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) _ _ _ q337
     (Classical.byContradiction q191) :); have q410 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) _ _ _ q335 q363 :); have q411 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) q409
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q410 :); have q422 := (fun (q405 : Tropic.Cmp q78 q121 q102 (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96)) => have q414 := (fun (q412 : Tropic.Good q78 true false
     (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96)) => Tropic.Step.cmp_link _ _ _ _ q405 (Tropic.Step.cmp_z _ _ _ _ q238) (@Tropic.Step.sign_zero q78 _ q412 q358) :); have q416 := (fun (q406 : ¬Tropic.Cmp q78 q121
     (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q96) => have q408 := (Tropic.Lin.plus _ _ _ _ _ q407 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q356 q406) :);
     (Tropic.Lin.finish q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h =>
                                 Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10
     (quote z q298)) q96) q112)) }) true (Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) false (Tropic.Pack.spot (Nat.pow 23 16)) q359 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q408 _ q411) 0 (@Tropic.checked q78 _ _ 23 rfl rfl) q414 :) :); have q417 := (Tropic.Mag.weak _ _ _ _ _ _ q359 _ _ q356 (Classical.byContradiction q416) (@Tropic.Step.cmp_link q78 q121 q102 _ q405
     (Tropic.Step.cmp_z _ _ _ _ q238)) (Tropic.Mag.twoMark q78 q96) :); have q418 := (Tropic.Mag.plus _ _ _ _ q417 _ (@Tropic.Mag.weak q78 _ q96 q121 q102 _ q375 _ _ q359 q405 (Tropic.Step.cmp_z _ _ _ _ q238)
     (Tropic.Mag.twoMark q78 q96)) :); have q419 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q78 _ q96 q121 q96 _ q356 q97 _ (@Tropic.spot_intro q78 _ 7 q97 23 rfl rfl) (Tropic.Step.cost_lb q78 q96) q165
     (Tropic.Mag.twoMark q78 q96)) _ q418 :); have q420 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q78 _ q96 _ (@Tropic.Mag.ofUnit q78 _ q96 _ (Tropic.Mag.ofOne _ _ _ q301)) _ (@Tropic.Mag.marked q78 _ q96 q96 _
     (@Tropic.spot_intro q78 _ 7 q97 23 rfl rfl) (Tropic.Mag.rootMark q78 q96))) _ q419 :); have q421 := (Tropic.Mag.forceOut _ _ _ _ _ _ q301 _ _ q375 q238 q85 _ q420 (@Tropic.checked q78 _ _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q421 :) :); have q423 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q359 q422 :); have q424 := (Tropic.spot_intro q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) 13 q104 23 rfl rfl :);
     have q436 := (Tropic.spot_intro q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99
                                              fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10
     (quote z q298)) q96) q112)) }) 11 q103 23 rfl rfl :); have q442 := (fun (q299 : ¬Scale.Mod q7 (Params.target q10 (quote z q298))) => have q346 := (fun (q341 : Tropic.Cmp q78 q121 (Params.target q10 (quote z q298)) q100) =>
     have q344 := (Tropic.Mag.plus _ _ _ _ q343 _ (@Tropic.Mag.plus q78 _ q92 _ (@Tropic.Mag.strong q78 _ q92 q172 q84 _ q301 q96 _ (@Tropic.spot_intro q78 _ 8 q96 23 rfl rfl) q173 q85) _
     (@Tropic.Mag.weak q78 _ q92 q121 _ _ q336 q100 _ q337 q341 (@Tropic.Step.cmp_z q78 q92 _ q84 q299) (Tropic.Mag.twoMark q78 q92))) :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ q301 _ _ q336 q299 q85 _ q344
     (@Tropic.checked q78 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q345 :) :); have q347 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q337 q346 :); have q351 := (fun (q334 : ¬Tropic.Cmp q78 q121 (Params.target q10 (quote z q298))
     (Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))) => have q348 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q335 q334 :); have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q347
     (Tropic.Pack.spot (Nat.pow 23 9)) q348 :); (Tropic.Lin.finish q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298))
                                                                            (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16
     (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) false (Params.target q10 (quote z q298)) true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro q78 _ 6 _ 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Lin.plus _ _ _ _ _ q340 _ q349) 0 (@Tropic.checked q78 _ _ 23 rfl rfl) (@Tropic.Step.cmp_z q78 q92 _ q84 q299) :) :);
     have q352 := (Tropic.Step.cmp_z q78 q92 (Params.target q10 (quote z q298)) q84 q299 :); have q353 := (Tropic.Mag.weak _ _ _ _ _ _ q336 _ _ q335 (Classical.byContradiction q351) q352 (Tropic.Mag.twoMark q78 q115) :); have q365 := (fun
     (q362 : Tropic.Good q78 true false (Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q351) q352 (Tropic.Step.sign_zero _ _ q362 q363) :); have q367 := (fun
     (q354 : ¬Tropic.Cmp q78 q121 (Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298))) q96) => have q357 := (Tropic.Lin.plus _ _ _ _ _ q355 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q356 q354) :); (Tropic.Lin.finish q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298))
                                                                                        (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106
     (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) true (Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298))) false (Tropic.Pack.spot (Nat.pow 23 9)) q335
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))) (Tropic.Lin.plus _ _ _ _ _ q357 _ q361) 0 (@Tropic.checked q78 _ _ 23 rfl rfl) q365 :) :); have q368 := (Tropic.Mag.weak _ _ _ _ _ _ q335 _ _
     (@Tropic.spot_intro q78 _ 8 q96 23 rfl rfl) (Classical.byContradiction q367) (@Tropic.Step.cmp_link q78 q121 _ _ (Classical.byContradiction q351) q352) (Tropic.Mag.twoMark q78 q115) :); have q369 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q78 _ q115 q121 q96 _ (@Tropic.spot_intro q78 _ 8 q96 23 rfl rfl) q97 _ (@Tropic.spot_intro q78 _ 7 q97 23 rfl rfl) (Tropic.Step.cost_lb q78 q96) q165 (Tropic.Mag.twoMark q78 q115)) _
     (Tropic.Mag.plus _ _ _ _ q353 _ q368) :); have q370 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q78 _ q115 _ (@Tropic.Mag.ofUnit q78 _ q115 _ (Tropic.Mag.ofOne _ _ _ q301)) _ (@Tropic.Mag.marked q78 _ q115 q96 _
     (@Tropic.spot_intro q78 _ 7 q97 23 rfl rfl) q157)) _ q369 :); have q371 := (Tropic.Mag.forceOut _ _ _ _ _ _ q301 _ _ (@Tropic.spot_intro q78 _ 6 _ 23 rfl rfl) q299 q85 _ q370 (@Tropic.checked q78 _ _ 23 rfl rfl) :);
     have q393 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q78 _ q96 q92 q84 _ q301 _ _ q336 q299 q85) _ (@Tropic.Mag.ofUnit q78 _ q96 _ (@Tropic.Mag.negUnit q78 _ _ (@Tropic.Mag.ofInv q78 _ q96 _ q356 q100 _ q337 rfl q165))) :);
     have q394 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q78 _ q96 _ (@Tropic.Mag.ofUnit q78 _ q96 _ (Tropic.Mag.ofOne _ _ _ q301)) 2) _ q393 :); have q397 := (fun (q392 : Tropic.Cmp q78 q121 q102 q100) =>
     have q395 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q78 _ q96 q121 _ _ q336 _ _ q335 (Classical.byContradiction q351) q352 (Tropic.Mag.twoMark q78 q96)) _ (@Tropic.Mag.plus q78 _ q96 _
     (@Tropic.Mag.weak q78 _ q96 q121 _ _ q335 q96 _ q356 (Classical.byContradiction q367) (@Tropic.Step.cmp_link q78 q121 _ _ (Classical.byContradiction q351) q352) (Tropic.Mag.twoMark q78 q96)) _
     (@Tropic.Mag.weak q78 _ q96 q121 q102 _ q375 q100 _ q337 q392 (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Mag.twoMark q78 q96))) :); have q396 := (Tropic.Mag.forceOut _ _ _ _ _ _ q301 _ _ q375 q238 q85 _
     (Tropic.Mag.plus _ _ _ _ q394 _ q395) (@Tropic.checked q78 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q396 :) :); have q398 := (Tropic.Lin.plus q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) true q102 (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
     (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Lin.ofZero _ _ true q102 _ q391) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q337 q397) :); have q403 := (fun (q399 : Tropic.Cmp q78 q121 q102 (Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))) => have q400 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q78 _ q96 q121 q96 _ q356 q97 _ (@Tropic.spot_intro q78 _ 7 q97 23 rfl rfl) (Tropic.Step.cost_lb q78 q96) q165 (Tropic.Mag.twoMark q78 q96)) _ (@Tropic.Mag.plus q78 _ q96 _
     (@Tropic.Mag.weak q78 _ q96 q121 _ _ q335 q96 _ q356 (Classical.byContradiction q367) (@Tropic.Step.cmp_link q78 q121 _ _ (Classical.byContradiction q351) q352) (Tropic.Mag.twoMark q78 q96)) _
     (@Tropic.Mag.weak q78 _ q96 q121 q102 _ q375 _ _ q335 q399 (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Mag.twoMark q78 q96))) :); have q401 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q78 _ q96 _ (@Tropic.Mag.ofUnit q78 _ q96 _
     (Tropic.Mag.ofOne _ _ _ q301)) _ (@Tropic.Mag.marked q78 _ q96 q96 _ (@Tropic.spot_intro q78 _ 7 q97 23 rfl rfl) (Tropic.Mag.rootMark q78 q96))) _ q400 :); have q402 := (Tropic.Mag.forceOut _ _ _ _ _ _ q301 _ _ q375 q238 q85 _ q401
     (@Tropic.checked q78 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q402 :) :); have q404 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q335 q403 :); have q429 := (fun (q389 : ¬Tropic.Cmp q78 q121 q102 q104) =>
     have q425 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q424 q389 :); have q426 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q423 (Tropic.Pack.spot (Nat.pow 23 13)) q425 :); have q427 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 9)) q404 _ q426 :); (Tropic.Lin.finish q78 ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298))
                                                                                   (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100 (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106
     (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) true q102 true (Tropic.Pack.spot (Nat.pow 23 10)) q375 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
     (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q398 _ q427) 0 (@Tropic.checked q78 _ _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q78 q80 q102) (@And.left _ _ (Slack_growth 0))) :) :);
     have q431 := (fun (q388 : Tropic.Good q78 true false q104) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q429) (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Step.sign_zero _ _ q388 q282) :); have q433 := (fun
     (q372 : ¬Tropic.Promo q78 true q104 q87) => have q386 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q383 q372) (Tropic.Pack.spot (Nat.pow 23 19)) q385 :);
     have q387 := (Tropic.Lin.plus _ _ _ _ _ q381 _ (Tropic.Lin.plus _ _ _ _ _ q382 _ q386) :); (Tropic.Lin.finish q78
     ({ base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => Params.target q10 (quote z q298)) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => Tropic.Op.sub q78 q100
          (Params.target q10 (quote z q298)))))) (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => Tropic.Op.sub q78 (Params.target q10 (quote z q298)) q96) q112)) }) true q104 false (Tropic.Pack.spot
     (Nat.pow 23 13)) (@Tropic.spot_intro q78 _ 13 q104 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot
     (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.spot (Nat.pow 23 19))))) q387 0
     (@Tropic.checked q78 _ _ 23 rfl rfl) q431 :) :); have q434 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q433) :); have q435 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q429)
     (Tropic.Step.cmp_z _ _ _ _ q238) :); have q437 := (Tropic.Mag.weak _ _ _ q121 _ _ q383 _ _ q436 (Tropic.Step.cost_lb q78 q87) (Tropic.Step.cmp_link _ q121 _ _ q434 q435) (Tropic.Mag.twoMark q78 q115) :);
     have q438 := (Tropic.Mag.plus _ _ _ _ q437 _ (@Tropic.Mag.plus q78 _ q115 _ (@Tropic.Mag.weak q78 _ q115 q121 q104 _ q424 q87 _ q383 q434 q435 (Tropic.Mag.twoMark q78 q115)) _ (@Tropic.Mag.weak q78 _ q115 q121 q102 _ q375 q104 _ q424
     (Classical.byContradiction q429) (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Mag.twoMark q78 q115))) :); have q439 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q78 _ q115 _ (@Tropic.Mag.ofUnit q78 _ q115 _
     (Tropic.Mag.ofOne _ _ _ q301)) _ (@Tropic.Mag.marked q78 _ q115 q87 _ (@Tropic.spot_intro q78 _ 11 q103 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q116))) _ q438 :); have q440 := (Tropic.Mag.forceOut _ _ _ _ _ _ q301 _ _
     (@Tropic.spot_intro q78 _ 10 q102 23 rfl rfl) q238 q85 _ q439 (@Tropic.checked q78 _ _ 23 rfl rfl) :); have q441 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q333 q371) q440 :); (Tropic.Mag.finish _ _ q441 :) :);
     (Classical.byContradiction q442 :)
   exact fun (q1 : Probe) => have q297 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Tests z)) (q5 : Plot q4) => have q13 := (fun (q8 : NSA.Obj.El q2.obj) =>
     @instMulHy._proof_1 ℝ Real.instMul q11 (Slot.self (Quote.s (quote z (q4 q8)))) :); have q15 := (@legal_auto _ _ _ q14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q9 Transfer.Prog.empty q11) q2 :); have q18 := (fun
     (q16 : NSA.Obj.El q2.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (quote z (q4 q16))) * Slot.nu (Quote.s (quote z (q4 q16)))) (hlog (2 / Slot.ell (Quote.s (quote z (q4 q16))))) :); have q19 := (@legal_auto _ _ _
     (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q22 := (fun (q20 : NSA.Obj.El q2.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (quote z (q4 q20)))) (Slot.nu (Quote.s (quote z (q4 q20)))) :);
     have q24 := (fun (q23 : NSA.Obj.El q2.obj) => Slot.t._proof_1 (Quote.s (quote z (q4 q23))) :); have q26 := (fun (q25 : NSA.Obj.El q2.obj) => Quote.s._proof_1 (quote z (q4 q25)) :); have q27 := (Transfer.Prog.plot_push _ (fun ρ =>
     QuoteData) q19 (Plot.app (legal_quote z q2) q5) :); have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => Stamp) _ _ (fun i => Quote.s (quote z (q4 i))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q27) :);
     have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (Quote.s (quote z (q4 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q28) :); have q32 := (fun (q30 : NSA.Obj.El q2.obj) =>
     @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (quote z (q4 q30)))) ((Slot.a (Quote.s (quote z (q4 q30))))⁻¹ - (Slot.b (Quote.s (quote z (q4 q30))))⁻¹) :); have q35 := (fun (q33 : NSA.Obj.El q2.obj) =>
     @instSubHy._proof_1 ℝ Real.instSub ((Slot.a (Quote.s (quote z (q4 q33))))⁻¹) ((Slot.b (Quote.s (quote z (q4 q33))))⁻¹) :); have q38 := (fun (q36 : NSA.Obj.El q2.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (Quote.s (quote z
     (q4 q36)))) :); have q41 := (fun (q39 : NSA.Obj.El q2.obj) => HB.a._proof_1 (Slot.I (Quote.s (quote z (q4 q39)))) :); have q43 := (fun (q42 : NSA.Obj.El q2.obj) => Slot.I._proof_1 (Quote.s (quote z (q4 q42))) :);
     have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (Quote.s (quote z (q4 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q28) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
     Slot.a (Quote.s (quote z (q4 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q44) :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q45) :); have q49 := (fun
     (q47 : NSA.Obj.El q2.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.b (Quote.s (quote z (q4 q47)))) :); have q52 := (fun (q50 : NSA.Obj.El q2.obj) => HB.b._proof_1 (Slot.I (Quote.s (quote z (q4 q50)))) :);
     have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (Quote.s (quote z (q4 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 q44) :); have q54 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q46
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q53) :); have q55 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q54) :); have q56 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.nu
     (Quote.s (quote z (q4 i)))) q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q55) :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q56) :); have q60 := (fun (q58 : NSA.Obj.El q2.obj) =>
     hlog._proof_1 (2 / Slot.ell (Quote.s (quote z (q4 q58)))) :); have q63 := (fun (q61 : NSA.Obj.El q2.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 (Slot.ell (Quote.s (quote z (q4 q61)))) :);
     have q64 := (@legal_auto _ _ _ q14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q9 Transfer.Prog.empty 2) q2 :); have q67 := (fun (q65 : NSA.Obj.El q2.obj) => HB.ell._proof_1 (Slot.I (Quote.s (quote z (q4 q65)))) :);
     have q68 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (Quote.s (quote z (q4 i)))) q64 (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q44) :); have q69 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q19
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q68) :); have q70 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hlog (2 / Slot.ell (Quote.s (quote z (q4 i))))) q57 (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q69) :);
     have q71 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.self (Quote.s (quote z (q4 i)))) q15 (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q70) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' q7 q2)
     (fun i => Params.target q10 (quote z (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q71) :); have q295 : (∀ (q73 : NSA.Obj.El q2.obj), Scale.Mod q7 (Params.target q10 (quote z (q4 q73)))) := (fun (q73 : NSA.Obj.El q2.obj) =>
     let q75 := (Params.target q10 (quote z (q4 q73)) :); let q101 := (Tropic.Op.sub q78 q100 q75 :); let q108 := (Tropic.Op.sub q78 q75 q96 :);
     let q113 : (Tropic.Basis q78) := { base := 23, env := Tropic.fork q78 9 (Tropic.fork q78 4 q94 (Tropic.fork q78 6 (Tropic.fork q78 5 q95 fun h => q75) (Tropic.fork q78 7 q98 (Tropic.fork q78 8 q99 fun h => q101))))
                                          (Tropic.fork q78 14 q106 (Tropic.fork q78 16 (Tropic.fork q78 15 q107 fun h => q108) q112)) }; have q117 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q78 q113 1 q93 23 rfl rfl)
     (Tropic.Mag.rightMark _ _ _ _ q116) :); have q122 := (Tropic.Mag.weak _ _ _ q121 _ _ (Tropic.spot_intro q78 q113 2 q92 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 1 q93 23 rfl rfl) (Tropic.Step.cost_lb q78 q92)
     (Tropic.Step.cmp_z _ _ _ _ q120) (Tropic.Mag.twoMark q78 q115) :); have q124 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) :); have q125 := (Tropic.Mag.ofUnit _ _ q87 _ (Tropic.Mag.negUnit _ _ _ q124) :);
     have q133 := (fun (q123 : Tropic.Cmp q78 q121 q91 q84) => have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 0 q91 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) q123 q128
     (Tropic.Mag.twoMark q78 q87) :); have q130 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q78 q113 0 q91 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q125 _ q129) (@Tropic.checked q78 q113 _ 23 rfl rfl) :);
     have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 5 q88 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q89) q130 :);
     have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 5 q88 23 rfl rfl) q89 q85 _ q131 (@Tropic.checked q78 q113 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :) :);
     have q134 := (Tropic.Mag.weak _ _ _ q121 _ _ (Tropic.spot_intro q78 q113 0 q91 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 3 q90 23 rfl rfl) (Tropic.Step.cost_ub _ _ q133) q128 (Tropic.Mag.twoMark q78 q115) :);
     have q137 := (Tropic.Lin.ofGood _ _ false q90 true _ _ (Tropic.spot_intro q78 q113 14 q105 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q78 q92 q90) rfl) :); have q141 := (Tropic.Lin.ofZero _ _ false q92 _ (@Tropic.Lin.rzNeg q78 q113 _
     (@Tropic.Lin.radd q78 q113 q105 _ (Tropic.spot_intro q78 q113 14 q105 23 rfl rfl) q90 _ (Tropic.spot_intro q78 q113 3 q90 23 rfl rfl) q92 _ (Tropic.spot_intro q78 q113 2 q92 23 rfl rfl) (@Tropic.Op.subRow q78 q92 q90))) :);
     have q144 := (Tropic.Lin.ofGood _ _ _ q92 _ _ _ (Tropic.spot_intro q78 q113 14 q105 23 rfl rfl) q143 :); have q147 := (fun (q140 : ¬Tropic.Cmp q78 q121 q92 q90) => have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q78 q113 3 q90 23 rfl rfl) q140 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q142 (Tropic.Pack.spot (Nat.pow 23 14)) q144 :); (Tropic.Lin.finish q78 q113 false q92 false
     (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q78 q113 2 q92 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q145) 0 (@Tropic.checked q78 q113 _ 23 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q120) :) :); have q148 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) (Tropic.Step.cmp_z _ _ _ _ q120) :); have q150 := (fun (q135 : ¬Tropic.Cmp q78 q121 q90 q92) =>
     have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q78 q113 2 q92 23 rfl rfl) q135 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q136 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 14))) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q78 q113 _ q90 _ (@Tropic.Lin.radd q78 q113 q105 _ (@Tropic.spot_intro q78 q113 14 q105 23 rfl rfl) q90 _
     (Tropic.spot_intro q78 q113 3 q90 23 rfl rfl) q92 _ (Tropic.spot_intro q78 q113 2 q92 23 rfl rfl) (@Tropic.Op.subRow q78 q92 q90))) _ q138 :); (Tropic.Lin.finish q78 q113 false q90 false (Tropic.Pack.spot (Nat.pow 23 3))
     (Tropic.spot_intro q78 q113 3 q90 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q139 0 (@Tropic.checked q78 q113 _ 23 rfl rfl) q148 :) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q78 q113 3 q90 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 2 q92 23 rfl rfl) (Classical.byContradiction q150) q148 (Tropic.Mag.twoMark q78 q115) :); have q152 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q117 _ q122) _ (Tropic.Mag.plus _ _ _ _ q134 _ q151) :); have q153 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q78 _ 0 _ 23 rfl rfl) _ q152 (@Tropic.checked q78 q113 _ 23 rfl rfl) :);
     have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 5 q88 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q89) q153 :);
     have q155 := (Tropic.checked q78 q113 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 5))))) 23 rfl rfl :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 5 q88 23 rfl rfl) q89 q85 _ q154 q155 :);
     have q158 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q78 q113 7 q97 23 rfl rfl) q157 :); have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q124) _ q158 :); have q166 := (Tropic.Mag.weak _ _ _ q121 _ _
     (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 7 q97 23 rfl rfl) (Tropic.Step.cost_lb q78 q96) q165 (Tropic.Mag.twoMark q78 q115) :); have q168 := (Tropic.Lin.ofZero _ _ false q75 _
     (@Tropic.Lin.rzNeg q78 q113 _ (@Tropic.Lin.radd q78 q113 q101 _ (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q100 _ (@Tropic.spot_intro q78 q113 15 q100 23 rfl rfl)
     (@Tropic.Op.subRow q78 q100 q75))) :); have q170 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q92 _ q124) 2 :); have q171 := (Tropic.Mag.plus _ _ _ _ q170 _ (@Tropic.Mag.ofUnit q78 q113 q92 _ (@Tropic.Mag.negUnit q78 q113 _
     (@Tropic.Mag.ofInv q78 q113 q96 _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q100 _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) rfl q165))) :); have q174 := (Tropic.Mag.strong _ _ q92 _ _ _
     (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q173 q85 :); have q186 := (Tropic.Lin.ofZero _ _ true q101 _ (@Tropic.Lin.rzPlus q78 q113 _ (@Tropic.Lin.radd q78 q113 q101 _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q100 _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) (@Tropic.Op.subRow q78 q100 q75)) _ (@Tropic.Lin.radd q78 q113 q108 _
     (@Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q96 _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) (@Tropic.Op.subRow q78 q75 q96))) :);
     have q192 := (Tropic.Lin.ofGood _ _ _ q101 _ _ _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) (Classical.byContradiction q191) :); have q193 := (@Iff.mp _ (Tropic.Good q78 true true q108) (Tropic.Op.leSub q78 q75 q96)
     (@And.right _ _ (@MeshLaw.target q10 (@mesh z) _ (@client z _))) :); have q194 := (Tropic.Lin.ofGood _ _ _ q101 _ _ _ (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q193 :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 15)) q192 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q194 :); have q197 := (@Iff.mp _ (Tropic.Good q78 true true q101) (Tropic.Op.leSub q78 q100 q75) (@And.left _ _ (@MeshLaw.target q10 (@mesh z) _
     (@client z _))) :); have q206 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q78 q113 11 q103 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q116) :); have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q124) _ q206 :);
     have q209 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q78 q113 13 q104 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) (Tropic.Op.subRow q78 q96 q102) :);
     have q210 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q78 q113 17 q110 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 18 q109 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) (Tropic.Op.subRow q78 q102 q109) :);
     have q211 := (Tropic.Lin.rzPlus _ _ _ q210 _ (@Tropic.Lin.rzNeg q78 q113 _ (@Tropic.Lin.radd q78 q113 q111 _ (@Tropic.spot_intro q78 q113 19 q111 23 rfl rfl) q109 _ (Tropic.spot_intro q78 q113 18 q109 23 rfl rfl) q87 _
     (Tropic.spot_intro q78 q113 12 q87 23 rfl rfl) (@Tropic.Op.subRow q78 q87 q109))) :); have q212 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q78 q113 _ (@Tropic.Lin.radd q78 q113 q101 _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q100 _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) (@Tropic.Op.subRow q78 q100 q75)) _ (@Tropic.Lin.radd q78 q113 q108 _
     (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q96 _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) (@Tropic.Op.subRow q78 q75 q96))) _ (Tropic.Lin.rzPlus _ _ _ q209 _ q211) :);
     have q213 := (Tropic.Lin.ofGood _ _ _ q104 _ _ _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) (Classical.byContradiction q191) :); have q214 := (Tropic.Lin.ofGood _ _ _ q104 _ _ _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q197 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) q213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q214 :); have q216 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q104 _ q212) _ q215 :); have q217 := (Tropic.Lin.ofGood _ _ _ q104 _ _ _ (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q193 :); have q220 := (Tropic.Lin.ofGood _ _ _ q104 _ _ _
     (Tropic.spot_intro q78 q113 17 q110 23 rfl rfl) (Tropic.Step.of_zero _ _ true q219) :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q217 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 17))) q220 :); have q224 := (Tropic.Lin.ofGood _ _ _ q104 _ _ _ (Tropic.spot_intro q78 q113 19 q111 23 rfl rfl) (Tropic.Step.of_zero _ _ false q223) :); have q229 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q78 q113 _
     (@Tropic.Lin.radd q78 q113 q108 _ (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q96 _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) (@Tropic.Op.subRow q78 q75 q96))) _
     (@Tropic.Lin.rzNeg q78 q113 _ q209) :); have q230 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q78 q113 _ (@Tropic.Lin.radd q78 q113 q101 _ (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q75 _
     (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q100 _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) (@Tropic.Op.subRow q78 q100 q75))) _ q229 :); have q232 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q96 _ q124) 2 :);
     have q242 := (Tropic.checked q78 q113 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 4)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
     (Nat.pow 23 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))) 23 rfl rfl :); have q248 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q78 q113 7 q97 23 rfl rfl) (Tropic.Mag.rootMark q78 q96) :); have q249 := (Tropic.Mag.ofUnit _ _ q96 _ q124 :); have q255 := (Tropic.Mag.weak _ _ _ q121 _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) _ _
     (Tropic.spot_intro q78 q113 7 q97 23 rfl rfl) (Tropic.Step.cost_lb q78 q96) q165 (Tropic.Mag.twoMark q78 q96) :); have q257 := (Tropic.Lin.ofZero _ _ true q108 _ (@Tropic.Lin.rzPlus q78 q113 _ (@Tropic.Lin.radd q78 q113 q101 _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q100 _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) (@Tropic.Op.subRow q78 q100 q75)) _ (@Tropic.Lin.radd q78 q113 q108 _
     (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q96 _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q75 _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) (@Tropic.Op.subRow q78 q75 q96))) :);
     have q260 := (Tropic.Lin.ofGood _ _ _ q108 _ _ _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) (Classical.byContradiction q191) :); have q261 := (Tropic.Lin.ofGood _ _ _ q108 _ _ _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q197 :); have q262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) q260 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q261 :); have q274 := (fun
     (q254 : Tropic.Cmp q78 q121 q102 q108) => have q265 := (fun (q263 : Tropic.Good q78 true false q108) => Tropic.Step.cmp_link _ _ _ _ q254 (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Step.sign_zero _ _ q263 q193) :); have q267 := (fun
     (q256 : ¬Tropic.Cmp q78 q121 q108 q96) => have q258 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q256 :); have q259 := (Tropic.Lin.plus _ _ _ _ _ q257 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 8))) q258 :); (Tropic.Lin.finish q78 q113 true q108 false (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
     (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q259 _ q262) 0 (@Tropic.checked q78 q113 _ 23 rfl rfl) q265 :) :); have q268 := (Tropic.Step.cmp_link _ _ _ _ q254 (Tropic.Step.cmp_z _ _ _ _ q238) :); have q269 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) (Classical.byContradiction q267) q268 (Tropic.Mag.twoMark q78 q96) :); have q270 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q254 (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Mag.twoMark q78 q96) :); have q271 := (Tropic.Mag.plus _ _ _ _ q255 _
     (Tropic.Mag.plus _ _ _ _ q269 _ q270) :); have q272 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q249 _ q248) _ q271 :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _
     (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) q238 q85 _ q272 (@Tropic.checked q78 q113 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q273 :) :); have q275 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q78 q113 16 q108 23 rfl rfl) q274 :); have q291 := (Tropic.checked q78 q113 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 10)))))))) 23 rfl rfl :); have q294 := (fun (q74 : ¬Scale.Mod q7 q75) => have q178 := (fun (q169 : Tropic.Cmp q78 q121 q75 q100) => have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) _ _
     (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) q169 (Tropic.Step.cmp_z q78 q92 q75 q84 q74) (Tropic.Mag.twoMark q78 q92) :); have q176 := (Tropic.Mag.plus _ _ _ _ q171 _ (Tropic.Mag.plus _ _ _ _ q174 _ q175) :);
     have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q74 q85 _ q176 (@Tropic.checked q78 q113 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q177 :) :);
     have q179 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) q178 :); have q183 := (fun (q167 : ¬Tropic.Cmp q78 q121 q75 q101) => have q180 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q167 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q179 (Tropic.Pack.spot (Nat.pow 23 9)) q180 :);
     (Tropic.Lin.finish q78 q113 false q75 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.spot (Nat.pow 23 9))))
     (Tropic.Lin.plus _ _ _ _ _ q168 _ q181) 0 (@Tropic.checked q78 q113 _ 23 rfl rfl) (Tropic.Step.cmp_z q78 q92 q75 q84 q74) :) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) _ _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) (Classical.byContradiction q183) (Tropic.Step.cmp_z q78 q92 q75 q84 q74) (Tropic.Mag.twoMark q78 q115) :); have q199 := (fun (q196 : Tropic.Good q78 true false q101) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) (Tropic.Step.cmp_z q78 q92 q75 q84 q74) (Tropic.Step.sign_zero _ _ q196 q197) :); have q201 := (fun (q185 : ¬Tropic.Cmp q78 q121 q101 q96) =>
     have q187 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q185 :); have q188 := (Tropic.Lin.plus _ _ _ _ _ q186 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q187 :);
     (Tropic.Lin.finish q78 q113 true q101 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))
     (Tropic.Lin.plus _ _ _ _ _ q188 _ q195) 0 (@Tropic.checked q78 q113 _ 23 rfl rfl) q199 :) :); have q202 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) (Tropic.Step.cmp_z q78 q92 q75 q84 q74) :);
     have q203 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) (Classical.byContradiction q201) q202 (Tropic.Mag.twoMark q78 q115) :);
     have q204 := (Tropic.Mag.plus _ _ _ _ q166 _ (Tropic.Mag.plus _ _ _ _ q184 _ q203) :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _
     (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q74 q85 _ (Tropic.Mag.plus _ _ _ _ q159 _ q204) (@Tropic.checked q78 q113 _ 23 rfl rfl) :); have q233 := (Tropic.Mag.strong _ _ q96 _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _
     (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) q74 q85 :); have q234 := (Tropic.Mag.plus _ _ _ _ q233 _ (@Tropic.Mag.ofUnit q78 q113 q96 _ (@Tropic.Mag.negUnit q78 q113 _ (@Tropic.Mag.ofInv q78 q113 q96 _
     (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q100 _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) rfl q165))) :); have q235 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 6 q75 23 rfl rfl) _ _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) (Classical.byContradiction q183) (Tropic.Step.cmp_z q78 q92 q75 q84 q74) (Tropic.Mag.twoMark q78 q96) :); have q236 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) (Classical.byContradiction q201) q202 (Tropic.Mag.twoMark q78 q96) :); have q244 := (fun (q231 : Tropic.Cmp q78 q121 q102 q100) =>
     have q239 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) q231 (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Mag.twoMark q78 q96) :);
     have q240 := (Tropic.Mag.plus _ _ _ _ q235 _ (Tropic.Mag.plus _ _ _ _ q236 _ q239) :); have q241 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q232 _ q234) _ q240 :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) q238 q85 _ q241 q242 :); (Tropic.Mag.finish _ _ q243 :) :); have q245 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q78 q113 15 q100 23 rfl rfl) q244 :); have q246 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q102 _ q230) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q245 :); have q252 := (fun
     (q247 : Tropic.Cmp q78 q121 q102 q101) => have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q249 _ q248) _ (@Tropic.Mag.plus q78 q113 q96 _ (@Tropic.Mag.weak q78 q113 q96 q121 q96 _
     (Tropic.spot_intro q78 q113 8 q96 23 rfl rfl) q97 _ (Tropic.spot_intro q78 q113 7 q97 23 rfl rfl) (Tropic.Step.cost_lb q78 q96) q165 (Tropic.Mag.twoMark q78 q96)) _ (@Tropic.Mag.plus q78 q113 q96 _ q236 _
     (@Tropic.Mag.weak q78 q113 q96 q121 q102 _ (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) q101 _ (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q247 (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Mag.twoMark q78 q96)))) :);
     have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) q238 q85 _ q250 (@Tropic.checked q78 q113 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q251 :) :); have q253 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q78 q113 9 q101 23 rfl rfl) q252 :); have q280 := (fun (q228 : ¬Tropic.Cmp q78 q121 q102 q104) =>
     have q276 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q78 q113 13 q104 23 rfl rfl) q228 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q275 (Tropic.Pack.spot (Nat.pow 23 13)) q276 :);
     have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q253 _ q277 :); (Tropic.Lin.finish q78 q113 true q102 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q246 _ q278) 0 (@Tropic.checked q78 q113 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q78 q80 q102) (@And.left _ _
     (Slack_growth 0))) :) :); have q284 := (fun (q227 : Tropic.Good q78 true false q104) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q280) (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Step.sign_zero _ _ q227 q282) :);
     have q286 := (fun (q208 : ¬Tropic.Promo q78 true q104 q87) => have q222 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q78 q113 12 q87 23 rfl rfl) q208 :); have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 12))) q222 (Tropic.Pack.spot (Nat.pow 23 19)) q224 :); have q226 := (Tropic.Lin.plus _ _ _ _ _ q216 _ (Tropic.Lin.plus _ _ _ _ _ q221 _ q225) :); (Tropic.Lin.finish q78 q113 true q104 false
     (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q78 q113 13 q104 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
     (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.spot
     (Nat.pow 23 19))))) q226 0 (@Tropic.checked q78 q113 _ 23 rfl rfl) q284 :) :); have q287 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q286) :); have q288 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q280)
     (Tropic.Step.cmp_z _ _ _ _ q238) :); have q289 := (Tropic.Mag.weak _ _ _ q121 _ _ (Tropic.spot_intro q78 q113 12 q87 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 11 q103 23 rfl rfl) (Tropic.Step.cost_lb q78 q87)
     (Tropic.Step.cmp_link _ q121 _ _ q287 q288) (Tropic.Mag.twoMark q78 q115) :); have q290 := (Tropic.Mag.plus _ _ _ _ q289 _ (@Tropic.Mag.plus q78 q113 q115 _ (@Tropic.Mag.weak q78 q113 q115 q121 q104 _
     (Tropic.spot_intro q78 q113 13 q104 23 rfl rfl) q87 _ (Tropic.spot_intro q78 q113 12 q87 23 rfl rfl) q287 q288 (Tropic.Mag.twoMark q78 q115)) _ (@Tropic.Mag.weak q78 q113 q115 q121 q102 _
     (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) q104 _ (Tropic.spot_intro q78 q113 13 q104 23 rfl rfl) (Classical.byContradiction q280) (Tropic.Step.cmp_z _ _ _ _ q238) (Tropic.Mag.twoMark q78 q115))) :);
     have q292 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q78 q113 4 q84 23 rfl rfl) _ _ (Tropic.spot_intro q78 q113 10 q102 23 rfl rfl) q238 q85 _ (Tropic.Mag.plus _ _ _ _ q207 _ q290) q291 :);
     have q293 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q156 q205) q292 :); (Tropic.Mag.finish _ _ q293 :) :); (Classical.byContradiction q294 :) :); (@Plot.app _ _ _ _ _ _ _ _ q72 q295 (@plot_proof q2 _ q295) :) :);
     (@plot_fun q1 (fun i => NSA.Obj.El (Tests z)) (fun i x => Scale.R q7) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (Tests z)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn q7)
        (fun i j => Scale.res' q7 (Params.target q10 (quote z j)) (q443 j)) q297 :))

lemma valid (p : z.Dressed) : z.ask.Valid z.pool where
  bareV := z.bareV _
  dim_mod := by change compileScale.Mod (z.H.V 1).dim.val; rw [dimV]; (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                       let q4 := Tropic.Step.one q3
                                                                       let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                       have q6 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 300000000) (Q 400000000) q4) (@Iff.refl _) (Q_gap q6)
                                                                       have q8 := Tropic.Step.cmp_link q3 (Scale.v (H z).h) (Q 400000000) q4 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                       have q10 := fun (q1 : @Not (@Scale.Mod compileScale (@Scale.R.val ((H z).G) 1))) => have q9 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q8 _ (Tropic.Mag.zero q3 q5 (Scale.v compileScale))
                                                                         (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q9 :)
                                                                       exact Classical.byContradiction q10)
  dim_visible := by change ¬ compileScale.Tiny (z.H.V 1).dim.val; rw [dimV]; (set_option backward.isDefEq.respectTransparency false in
                                                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                              let q4 := Tropic.Step.one q3
                                                                              let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                              have q9 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 300000000) (Q 400000000) q4) (@Iff.refl _) (Q_gap q9)
                                                                              have q11 := Tropic.Step.cmp_link q3 (Scale.v (H z).h) (Q 400000000) q4 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                              have q13 := fun (q1 : @Not (@Not (@Scale.Tiny compileScale (@Scale.R.val ((H z).G) 1)))) => have q7 := (fun (q6 : @Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _
                                                                                (Scale.v compileScale) 1 (@Scale.R.val ((H z).G) 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :); have q8 := (@Iff.mp _ (¬Tropic.Cmp q3
                                                                                (Scale.v compileScale) q4 q4) (@Iff.refl _) (Classical.byContradiction q7) :); have q12 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q8 q11 _ (Tropic.Mag.zero q3 q5 (Scale.v compileScale))
                                                                                (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q12 :)
                                                                              exact Classical.byContradiction q13)
  guards_small := z.guards_small
  columns_small := z.columns_small
  tests_small := z.tests_small
  exists_test := z.sheet.nonempty
  legal_guard := z.legal_guard
  legal_src := z.legal_src
  legal_tube := z.legal_tube
  legal_rate := z.legal_rate
  legal_target := z.legal_target
  target_pos j := (z.target_ok j).1
  target_mod j := (z.target_ok j).2.1
  target_visible j := (z.target_ok j).2.2.1
  rate_mod j := (z.target_ok j).2.2.2.1
  epi j := z.upper.tube_surj (z.upstairs (z.client j)) _
  bare_src j := z.bareLoad _
  price_top := z.top_bound
  price_mono j _ _ a b g := z.price_mono a b g j
  plain_V := p.plain_V
  plain_den := p.plain_den
  plain_guard := p.plain_guard
  plain_tube := p.plain_tube

end Roost
end OAI.NumberTheory.EllipticRank.Desk
