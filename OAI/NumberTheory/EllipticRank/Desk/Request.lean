-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Desk.Order
public import OAI.NumberTheory.EllipticRank.Rebase.Gain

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

theorem legal_quote : Legal z.quote := by unfold quote; exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const (sheet z).ask J) ‹Plot x›

/-- Request with one flux test per quote. Tube from a saturated cart; rate and target chosen
so price gain controls rebasing price. -/
abbrev ask : Request z.high where
  V := z.H.V 1
  guards := z.Guards
  guardMap := z.guard
  K := z.K
  small := z.highK
  tests := z.Tests
  src j := z.H.Load (z.quote j)
  tube j := z.duct (z.quote j) (z.order j)
  rate j := z.H.G.res (z.quote j).floor
  target j := z.H.G.res (z.M.target (z.quote j))

lemma bareV (x) : Bare (m := z.high) (z.H.V x) :=
  ⟨z.H.ht_v x, z.H.ht_den⟩

lemma bareLoad (c) : Bare (m := z.high) (z.H.Load c) :=
  (((z.bareV _).pow _).prod (z.bareV _)).prod (z.bareV _)

lemma dimV : (z.H.V 1).dim = 1 := by
  rw [z.H.dim_V_mass z.one, Scale.res_one, show z.H.unit = 1 from rfl, mul_one]

lemma dimTotal : z.total.dim = z.H.G.res (Ej 12) := by
  rw [Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V (H z).toSheets 1) J) (fun _ : Chorus => z.H.V 1), Scale.sum_const, z.dimV, mul_one, card_chorus]

lemma price (j : z.Tests) (Y : z.total.Sub) :
    z.ask.price j Y =
      z.toll (z.quote j) (z.order j) ⊥ - z.toll (z.quote j) (z.order j) Y - z.ask.rate j * Y.dim :=
  rfl

set_option maxHeartbeats 4000000 in
private theorem numerics (G : Scale) (ge : compileScale ≤ G) (f a b : ℝˢ)
    (h : b ≤ f + a / 10000)
    (fl : 0 ≤ f ∧ f ≤ Slack 580000000)
    (target : (Slack 580000000)⁻¹ ≤ a ∧ a ≤ Slack 580000000)
    (cb : |b| ≤ 2 * Slack 580000000) :
    0 < G.res a ∧ compileScale.Mod (G.res a).val ∧ ¬compileScale.Tiny (G.res a).val ∧
    payScale.Mod (G.res f).val ∧ G.res b ≤ G.res f + G.res a / 1000 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.res G a
   let q3 := Scale.R.val q2
   let q4 := Scale.R.val (Scale.res G f)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
   let q6 := Scale.res G f + q2 / 1000
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   let q12 := a - q3
   have q15 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q16 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 5) (Ej 14) q10) (@Iff.refl _) q15
   let q17 := Scale.v payScale
   have q18 := Tropic.Step.cmp_link q9 q17 (Ej 14) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
   have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   let q20 := Ej 0
   have q21 := @Iff.mp _ (¬Tropic.Cmp q9 q20 (Ej 5) q10) (@Iff.refl _) q19
   let q22 := Scale.v compileScale
   let q23 := Slack 580000000
   have q24 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q20 q22) (Scale.v G)) q23)
   have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
   let q26 := Tropic.Step.cost q9 q22
   let q27 := Slack 0
   have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
   let q29 := Tropic.Op.inv q9 10000
   have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q31 := q23⁻¹
   let q32 := Q 510000000
   let q33 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q3 (@Scale.R.val G 1000)
   let q34 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3
   let q35 := f - q4
   let q36 := q4 + Scale.R.val (q2 / 1000)
   let q37 := Scale.R.val (Scale.res G b)
   let q38 := b - q37
   let q39 := Tropic.Op.sub q9 q37 q36
   let q40 : (Tropic.Basis q9) := { base := 240007, env := Tropic.fork q9 20 (Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q26) fun h => q10) (Tropic.fork q9 2 (fun h => q22) (Tropic.fork q9 3 (fun h =>
                                      a) fun h => Tropic.Step.cost q9 q23))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => q23) fun h => q27) (Tropic.fork q9 7 (fun h => Tropic.Step.cost q9 q20) (Tropic.fork q9 8 (fun h => q20) fun h =>
                                      Ej 5)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q29) fun h => 2) (Tropic.fork q9 12 (fun h => Tropic.Op.sub q9 2 q22) (Tropic.fork q9 13 (fun h => q12) fun h => q31)))
                                      (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h => q3) (Tropic.fork q9 16 (fun h => Tropic.Op.sub q9 q31 a) fun h => Tropic.Op.sub q9 q27 q32)) (Tropic.fork q9 18 (fun h => q32) (Tropic.fork q9 19
                                      (fun h => Tropic.Op.sub q9 q20 q32) fun h => q33))))) (Tropic.fork q9 31 (Tropic.fork q9 25 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => Tropic.Step.zero q9) (Tropic.fork q9 23
     (fun h => q35) (Tropic.fork q9 24 (fun h => q4) fun h => f))) (Tropic.fork q9 28 (Tropic.fork q9 26 (fun h => Tropic.Op.sub q9 f q23) (Tropic.fork q9 27 (fun h => q36) fun h => q38)) (Tropic.fork q9 29 (fun h => q37) (Tropic.fork q9 30
     (fun h => b) fun h => q39)))) (Tropic.fork q9 36 (Tropic.fork q9 33 (Tropic.fork q9 32 (fun h => a / 10000) fun h => f + a / 10000) (Tropic.fork q9 34 (fun h => Tropic.Op.sub q9 b (f + a / 10000)) (Tropic.fork q9 35 (fun h =>
     Tropic.Step.cost q9 (Ej 5)) fun h => Ej 14))) (Tropic.fork q9 39 (Tropic.fork q9 37 (fun h => Tropic.Op.sub q9 a q23) (Tropic.fork q9 38 (fun h => Tropic.Op.neg q9 b) fun h => Tropic.Op.sub q9 |b| (Tropic.Op.neg q9 b)))
     (Tropic.fork q9 40 (fun h => |b|) (Tropic.fork q9 41 (fun h => 2 * q23) fun h => Tropic.Op.sub q9 |b| (2 * q23)))))) }
   have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rightMark _ _ _ _ q25)
   have q42 := Tropic.checked q9 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 9))))) 240007 rfl rfl
   have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) q21 q18 _ q41 q42
   have q46 := Tropic.spot_intro q9 q40 7 (Tropic.Step.cost q9 q20) 240007 rfl rfl
   have q47 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q23 q20) (Scale.v G))
   have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q47)
   have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (@Tropic.Mag.ofOne q9 q40 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q46 q48)
   have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 17 _ 240007 rfl rfl) q32 _ (@Tropic.spot_intro q9 q40 18 q32 240007 rfl rfl) q27 _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl)
     (@Tropic.Op.subRow q9 q27 q32)) _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 19 _ 240007 rfl rfl) q32 _ (@Tropic.spot_intro q9 q40 18 q32 240007 rfl rfl) q20 _
     (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) (@Tropic.Op.subRow q9 q20 q32)))
   have q52 := And.right (And.right (And.right (Slack_growth 0)))
   have q53 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q27 q32)) (Tropic.Op.eqSub q9 q27 q32) q52
   have q54 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q9 q40 17 _ 240007 rfl rfl) (Tropic.Step.of_zero _ _ true q53)
   have q55 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 17))) q54
   have q57 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q20 q32)) (Tropic.Op.eqSub q9 q20 q32) (And.left (And.right (Ej_trigger 0)))
   have q58 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q9 q40 19 _ 240007 rfl rfl) (Tropic.Step.of_zero _ _ false q57)
   have q61 := fun (q50 : ¬Tropic.Promo q9 true q27 q20) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) q50 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 8))) q56 (Tropic.Pack.spot (Nat.pow 240007 19)) q58 :); (Tropic.Lin.finish q9 q40 true q27 true (Tropic.Pack.spot (Nat.pow 240007 6)) (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 17)) (Tropic.Pack.spot (Nat.pow 240007 18))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 240007 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 19)) (Tropic.Pack.spot
                                                                                (Nat.pow 240007 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 17)))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 8))) (Tropic.Pack.spot (Nat.pow 240007 19)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q59) 0
                                                                                (@Tropic.checked q9 q40 _ 240007 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q27) (@And.left _ _ (Slack_growth 0))) :)
   have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
   have q63 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
   have q64 := @Iff.mp _ (¬Tropic.Cmp q9 q23 q27 q10) (@Iff.refl _) (Slack_gap q63)
   let q65 := Tropic.Step.two q9
   have q66 := Tropic.Step.cmp_link _ q65 _ _ q62 (Tropic.Step.cmp_z _ _ _ _ q64)
   have q67 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q23 q20) (Scale.v G))
   have q68 := Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q20) q66 q67
   have q69 := Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.weak q9 q40 _ q65 q27 _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q20 _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q64) q67)
   have q70 := Tropic.checked q9 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 240007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 8)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 240007 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 6))))))) 240007 rfl rfl
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q64 q18 _ (Tropic.Mag.plus _ _ _ _ q49 _ q69) q70
   have q73 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl)
   have q74 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q73)
   have q77 := fun (q75 : Tropic.Good q9 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q75)
   have q82 := fun (q72 : Tropic.Cmp q9 q65 q26 q10) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q72 q77 (Tropic.Mag.twoMark q9 q20) :);
     have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q74 _ q78) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q21) q79 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) q21 q18 _ q80 q42 :); (Tropic.Mag.finish _ _ q81 :)
   have q83 := Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q77 q67
   have q85 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 10000)
   have q86 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q40 10 q29 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ q85
   have q87 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q86) 2
   have q88 := Tropic.Lin.rzPlus _ _ _ q87 _ (@Tropic.Lin.rzPlus q9 q40 _ (@Tropic.Lin.rscale q9 q40 _ _ (@Tropic.spot_intro q9 q40 11 _ 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) 1 2 (@Tropic.Op.castRow q9 2)) _
     (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 12 _ 240007 rfl rfl) q22 _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) _ _ (@Tropic.spot_intro q9 q40 11 _ 240007 rfl rfl) (@Tropic.Op.subRow q9 _ q22)))
   have q90 := Tropic.spot_intro q9 q40 12 (Tropic.Op.sub q9 2 q22) 240007 rfl rfl
   have q91 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 q22)) (Tropic.Op.leSub q9 2 q22) (Scale.two_le (EjS 5))
   have q95 := fun (q84 : ¬Tropic.Promo q9 true q29 q22) => have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) q84 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 2))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 12))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q90 q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q88) _ q92 :);
     (Tropic.Lin.finish q9 q40 true q29 true (Tropic.Pack.spot (Nat.pow 240007 10)) (Tropic.spot_intro q9 q40 10 q29 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 10)) 10000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 240007 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 12)) (Tropic.Pack.spot (Nat.pow 240007 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 12))))) q93 19999
        (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q85) :)
   have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
   have q99 := fun (q97 : Tropic.Good q9 false false q29) => Tropic.Op.scalePos _ _ _ _ q85 (Tropic.Step.of_zero _ _ true q97)
   have q100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) ge (Tropic.Step.cmp_link _ q65 _ _ q96 q99) (@Tropic.Mag.rightMark q9 _ _ _ q47)
   have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (@Tropic.Mag.negUnit q9 q40 _ (@Tropic.Mag.ofOne q9 q40 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q83 _ q100)
   have q102 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ q101 (@Tropic.checked q9 q40 _ 240007 rfl rfl)
   have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q21) q102
   have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) q21 q18 _ q103 q42
   have q109 := fun (q105 : Tropic.Good q9 false false q23) => have q106 := (Iff.mpr (Tropic.Step.inv_good q9 q23 q31 rfl false false) q105 :); have q107 := (Iff.mp (Tropic.Step.inv_good q9 q23 q31 rfl true true)
     (Tropic.Step.of_zero q9 q31 true q106) :); (@Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q23) (@And.left _ _ (@Slack_growth _)) q107 :)
   have q110 := Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) _ _ (@Tropic.spot_intro q9 q40 4 _ 240007 rfl rfl) (Tropic.Step.cost_lb q9 q23) q109 q67
   have q113 := Tropic.spot_intro q9 q40 26 (Tropic.Op.sub q9 f q23) 240007 rfl rfl
   have q114 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 f q23)) (Tropic.Op.leSub q9 f q23) (And.right fl)
   have q126 := fun (q45 : ¬Tropic.Cmp q9 (Scale.v G) f q10) => have q119 := (fun (q117 : Tropic.Good q9 true true f) => Tropic.Step.cmp_z _ _ _ _ q45 (Tropic.Step.sign_zero q9 f (And.left fl) q117) :); have q121 := (fun
     (q111 : ¬Tropic.Cmp q9 q65 f q23) => have q112 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q111 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 5))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))) (Tropic.Lin.ofGood _ _ _ f _ _ _ q113 q114) :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ f _ (@Tropic.Lin.radd q9 q40 _ _
     (@Tropic.spot_intro q9 q40 26 _ 240007 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q23))) _ q115 :); (Tropic.Lin.finish q9 q40 true f true
     (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 26)) (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))))) q116 0
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) q119 :) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q121)
     (Tropic.Step.cmp_z _ _ _ _ q45) q67 :); have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q23 _ (@Tropic.spot_intro q9 q40 4 _ 240007 rfl rfl)
     (@Tropic.Mag.leftMark q9 _ q23 q20 (Tropic.Mag.leftMark _ _ _ _ q47)))) _ (Tropic.Mag.plus _ _ _ _ q110 _ q122) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q45 q18 _ q123 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q125 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q104) q124 :); (Tropic.Mag.finish _ _ q125 :)
   have q127 := Tropic.Op.impApp _ _ (@Scale.res_approx G f) (Classical.byContradiction q126)
   have q128 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q35) (@Iff.refl _) q127
   have q130 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q4)))
   have q132 := Tropic.spot_intro q9 q40 35 (Tropic.Step.cost q9 (Ej 5)) 240007 rfl rfl
   have q133 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q20 (Ej 5)) q17) q23)
   have q134 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q133)
   have q135 := Tropic.Mag.marked _ _ _ _ _ q132 (Tropic.Mag.rightMark _ _ _ _ q134)
   have q136 := Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.weak q9 q40 _ q65 _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) _ _ q132 (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.twoMark q9 _))
   have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ q136
   have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) q21 q18 _ q137 (@Tropic.checked q9 q40 _ 240007 rfl rfl)
   have q139 := Tropic.spot_intro q9 q40 36 (Ej 14) 240007 rfl rfl
   have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ q139 q16 q18 _ (@Tropic.Mag.weak q9 q40 _ q17 _ _ q139 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (@And.right _ _ (@EjS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rightMark q9 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q133))) (@Tropic.checked q9 q40 _ 240007 rfl rfl)
   have q147 := Tropic.spot_intro q9 q40 16 (Tropic.Op.sub q9 q31 a) 240007 rfl rfl
   have q148 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q31 a)) (Tropic.Op.leSub q9 q31 a) (And.left target)
   have q153 := fun (q151 : Tropic.Good q9 true true q31) => @Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q23) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
     (Tropic.Step.inv_good q9 q23 q31 rfl true true) q151)
   have q155 := fun (q145 : ¬Tropic.Promo q9 true q31 a) => have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q145 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 3))) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 16))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q147 q148) :); have q150 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ q31 _
     (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 16 _ 240007 rfl rfl) a _ (@Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q31 _ (Tropic.spot_intro q9 q40 14 q31 240007 rfl rfl) (@Tropic.Op.subRow q9 q31 a))) _ q149 :);
     (Tropic.Lin.finish q9 q40 true q31 true (Tropic.Pack.spot (Nat.pow 240007 14)) (Tropic.spot_intro q9 q40 14 q31 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 16))
        (Tropic.Pack.spot (Nat.pow 240007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 240007 16))))) q150 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q153 :)
   have q156 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155)
   have q159 := fun (q157 : Tropic.Good q9 false false q31) => @Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q23) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
     (Tropic.Step.inv_good q9 q23 q31 rfl true true) (@Tropic.Step.of_zero q9 q31 _ q157))
   have q161 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q40 4 _ 240007 rfl rfl) (@Tropic.Mag.rightMark q9 _ q22 q23 (@Tropic.Mag.leftMark q9 _ _ q20 (@Tropic.Mag.rootMark q9 _)))
   have q162 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (@Tropic.Mag.ofInv q9 q40 q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q31 _ (Tropic.spot_intro q9 q40 14 q31 240007 rfl rfl) rfl q109)) _ q161
   have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (Tropic.Mag.negUnit _ _ _ q73)) _ q162
   have q164 := Tropic.spot_intro q9 q40 4 (Tropic.Step.cost q9 q23) 240007 rfl rfl
   have q165 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q22 q23) q20)
   have q166 := Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) _ _ q164 (Tropic.Step.cost_lb q9 q23) q109 q165
   have q170 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 q22 q23) q20) _ q73
   have q171 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q22 q23) q20)
   have q172 := Tropic.Mag.marked _ _ _ _ _ q46 (Tropic.Mag.rightMark _ _ _ _ q171)
   have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q172) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q20 _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) _ _ q46
     (Tropic.Step.cost_lb q9 q20) q66 q165) _ (@Tropic.Mag.weak q9 q40 _ q65 q27 _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q20 _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q64) q165))
   have q174 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q64 q18 _ q173 q70
   have q175 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) q21 q18 _ (@Tropic.Mag.weak q9 q40 _ q22 _ _ (Tropic.spot_intro q9 q40 9
     (Ej 5) 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.leftMark q9 _ q22 q23 (@Tropic.Mag.leftMark q9 _ _ q20 q171))) q42
   have q182 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q36 _
     (@Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q39 _ (@Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q36 _ (@Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) q37 _
     (@Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (@Tropic.Op.subRow q9 q37 q36)))
   have q185 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (And.left fl)
   have q193 := Tropic.Op.flipMul q9 q3 (Tropic.Op.inv q9 1000) q33 (Tropic.Op.divRow q9 q3 1000)
   have q194 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 1000)
   have q195 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q193 q194)
   have q204 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q3))
   have q215 := Tropic.Lin.ofZero _ _ true q34 _ (@Tropic.Lin.rzPlus q9 q40 _ (@Tropic.Lin.radd q9 q40 q34 _ (Tropic.spot_intro q9 q40 21 q34 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _
     (@Tropic.spot_intro q9 q40 22 _ 240007 rfl rfl) (@Tropic.Op.subRow q9 _ q3)) _ q195)
   have q216 := Tropic.spot_intro q9 q40 22 (Tropic.Step.zero q9) 240007 rfl rfl
   have q217 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
   have q222 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q34 _ (Tropic.spot_intro q9 q40 21 q34 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _ q216
     (@Tropic.Op.subRow q9 _ q3))) _ (@Tropic.Lin.rzNeg q9 q40 _ q195)
   have q223 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
   have q241 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q40 _ (@Tropic.Lin.radd q9 q40 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q36 _
     (@Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) rfl) 1000) _ (@Tropic.Lin.rzTimes q9 q40 _ (@Tropic.Lin.radd q9 q40 q39 _ (@Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q36 _ (@Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) q37 _
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (@Tropic.Op.subRow q9 q37 q36)) 1000)
   have q242 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ q195) _ q241
   have q248 := Tropic.spot_intro q9 q40 38 (Tropic.Op.neg q9 b) 240007 rfl rfl
   have q249 := Tropic.Lin.radd _ _ _ _ q248 _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) _ _ q216 (Tropic.Op.negRow q9 b)
   have q250 := Tropic.Lin.rzPlus _ _ _ q249 _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 39 _ 240007 rfl rfl) _ _ q248 _ _ (@Tropic.spot_intro q9 q40 40 _ 240007 rfl rfl)
     (@Tropic.Op.subRow q9 _ _)))
   have q251 := Tropic.spot_intro q9 q40 41 (2 * q23) 240007 rfl rfl
   have q252 := Tropic.Op.scaleMul q9 2 q23 (2 * q23) 1 2 rfl (Tropic.Op.castRow q9 2)
   have q253 := Tropic.Lin.rscale _ _ _ _ q251 _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) _ _ q252
   have q254 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q253) _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 42 _ 240007 rfl rfl) _ _ q251 _ _ (@Tropic.spot_intro q9 q40 40 _ 240007 rfl rfl) (@Tropic.Op.subRow q9 _ _))
   have q255 := Tropic.Lin.ofZero _ _ true b _ (Tropic.Lin.rzPlus _ _ _ q250 _ q254)
   have q256 := Tropic.Lin.plus _ _ _ _ _ q255 (Tropic.Pack.spot (Nat.pow 240007 22)) (Tropic.Lin.ofGood _ _ _ b _ _ _ q216 q217)
   have q259 := Tropic.Lin.ofGood _ _ true b false _ _ (@Tropic.spot_intro q9 q40 39 _ 240007 rfl rfl) (Tropic.Op.maxY q9 b (Tropic.Op.neg q9 b))
   have q260 := Tropic.spot_intro q9 q40 42 (Tropic.Op.sub q9 |b| (2 * q23)) 240007 rfl rfl
   have q261 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 |b| (2 * q23))) (Tropic.Op.leSub q9 (|b|) (2 * q23)) cb
   have q262 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 240007 39)) q259 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 42))) (Tropic.Lin.ofGood _ _ _ b _ _ _ q260 q261)
   have q275 := Tropic.Lin.ofZero _ _ true q37 _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q38 _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) b _
     (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (@Tropic.Op.subRow q9 b q37)))
   have q284 := Tropic.spot_intro q9 q40 32 (a / 10000) 240007 rfl rfl
   have q285 := Tropic.Op.flipMul q9 a q29 (a / 10000) (Tropic.Op.divRow q9 a 10000)
   have q286 := Tropic.Lin.rscale _ _ _ _ q284 _ _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q285 q85)
   have q287 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q286) _ (@Tropic.Lin.rzTimes q9 q40 _ (@Tropic.Lin.radd q9 q40 f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ q284 _ _
     (@Tropic.spot_intro q9 q40 33 _ 240007 rfl rfl) rfl) 10000)
   have q288 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q38 _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) b _
     (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (@Tropic.Op.subRow q9 b q37))) 10000
   have q289 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q40 _ (@Tropic.Lin.radd q9 q40 q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q4)) 10000) _ q288
   have q290 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 34 _ 240007 rfl rfl) _ _ (@Tropic.spot_intro q9 q40 33 _ 240007 rfl rfl) b _
     (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (@Tropic.Op.subRow q9 b _)) 10000) _ q289
   have q291 := Tropic.Lin.ofZero _ _ true q37 _ (Tropic.Lin.rzPlus _ _ _ q287 _ q290)
   have q315 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q36 _
     (@Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) rfl)) 10000
   have q316 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q39 _ (@Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q36 _ (@Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) q37 _
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (@Tropic.Op.subRow q9 q37 q36))) 10000
   have q317 := Tropic.Lin.rzPlus _ _ _ q316 _ (Tropic.Lin.rzNeg _ _ _ q286)
   have q318 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q195 _ q315) _ q317
   have q319 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q40 _ (@Tropic.Lin.radd q9 q40 f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ q284 _ _ (@Tropic.spot_intro q9 q40 33 _ 240007 rfl rfl) rfl) 10000) _
     (@Tropic.Lin.rzTimes q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 34 _ 240007 rfl rfl) _ _ (@Tropic.spot_intro q9 q40 33 _ 240007 rfl rfl) b _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl)
     (@Tropic.Op.subRow q9 b _)) 10000)
   have q320 := Tropic.Lin.rzPlus _ _ _ q319 _ (@Tropic.Lin.rzPlus q9 q40 _ (@Tropic.Lin.radd q9 q40 q12 _ (@Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) a _
     (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) (@Tropic.Op.subRow q9 a q3)) _ q289)
   have q321 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q318 _ q320)
   have q324 := Tropic.spot_intro q9 q40 34 (Tropic.Op.sub q9 b (f + a / 10000)) 240007 rfl rfl
   have q325 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 b (f + a / 10000))) (Tropic.Op.leSub q9 b (f + a / 10000)) h
   have q326 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q324 q325) 10000
   have q330 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (Tropic.Mag.negUnit _ _ _ q73)) _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q26 _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) q22 _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q77 (Tropic.Mag.twoMark q9 (Scale.v G))) _
     (@Tropic.Mag.weak q9 q40 _ _ q22 _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) ge (Tropic.Step.cmp_link _ q65 _ _ q96 q99) (Tropic.Mag.rootMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q40 _ 240007 rfl rfl)
   let q374 := Scale.R.val q6
   have q379 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q20 (Ej 5)) q17) q23)
   have q380 := Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) _ _ q164 (Tropic.Step.cost_lb q9 q23) q109 q379
   have q385 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q20 _ q46 (@Tropic.Mag.leftMark q9 _ q20 _ q134))) _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q20 _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q20) q66 q379) _ (@Tropic.Mag.weak q9 q40 _ q65 q27 _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q20 _
     (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q64) q379))
   have q386 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q64 q18 _ q385 q70
   have q403 := Tropic.spot_intro q9 q40 37 (Tropic.Op.sub q9 a q23) 240007 rfl rfl
   have q404 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 a q23)) (Tropic.Op.leSub q9 a q23) (And.right target)
   have q407 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q155)
   have q409 := fun (q401 : ¬Tropic.Cmp q9 q65 a q23) => have q402 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q401 :); have q405 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 5))) q402 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 37))) (Tropic.Lin.ofGood _ _ _ a _ _ _ q403 q404) :); have q406 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ a _ (@Tropic.Lin.radd q9 q40 _ _
     (@Tropic.spot_intro q9 q40 37 _ 240007 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) (@Tropic.Op.subRow q9 a q23))) _ q405 :);
     (Tropic.Lin.finish q9 q40 true a true (Tropic.Pack.spot (Nat.pow 240007 3)) (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 37)) (Tropic.Pack.spot
        (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 37))))) q406 0
        (@Tropic.checked q9 q40 _ 240007 rfl rfl) q407 :)
   have q410 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q409) (Tropic.Step.cmp_link _ q65 _ _ q156 q159) q165
   have q419 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) (@Tropic.Lin.ofGood q9 q40 _ q37 _ _ _ q324 q325) 10000
   have q470 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 q26 _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) q22 _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q77
     (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q40 _ _ q22 _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (@And.left _ _ (EjS_cmp 5)) (Tropic.Step.cmp_link _ q65 _ _ q96 q99)
     (@Tropic.Mag.rightMark q9 _ q17 _ (@Tropic.Mag.rootMark q9 _)))
   have q471 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (Tropic.Mag.negUnit _ _ _ q73)) _ q470
   have q472 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ q471 (@Tropic.checked q9 q40 _ 240007 rfl rfl)
   have q487 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Ej 5) q17)
   have q488 := Tropic.Mag.weak _ _ _ _ _ _ q139 _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (And.right (EjS_cmp 14)) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rightMark _ _ _ _ q487)
   have q489 := Tropic.checked q9 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 36))))) 240007 rfl rfl
   have q490 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ q139 q16 q18 _ q488 q489
   have q491 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (Tropic.Mag.negUnit _ _ _ q73)) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q26 _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) q22 _
     (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q77 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q40 _ _ q22 _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) q10 _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (@And.left _ _ (EjS_cmp 5)) (Tropic.Step.cmp_link _ q65 _ _ q96 q99) (@Tropic.Mag.leftMark q9 _ _ q17 q487)))
   have q492 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ q491 (@Tropic.checked q9 q40 _ 240007 rfl rfl)
   have q497 := Tropic.checked q9 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 240007 15)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 15)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 20))) 1000))) 240007 rfl rfl
   have q500 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Ej 5) q17)
   let q577 := Tropic.Mag.join q9 q17 (Ej 5)
   have q591 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q577)
   have q592 := Tropic.Mag.weak _ _ _ _ _ _ q139 _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (And.right (EjS_cmp 14)) (Tropic.Step.cmp_z _ _ _ _ q16) q591
   have q593 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ q139 q16 q18 _ q592 q489
   have q854 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ q195) _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) a _
     (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) (@Tropic.Op.subRow q9 a q3)))
   have q873 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q23 _ q164 (@Tropic.Mag.rightMark q9 _ _ q23 q24))) _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) _ _ q164 (Tropic.Step.cost_lb q9 q23) q109 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q40 _ q65 a _
     (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q409) (Tropic.Step.cmp_link _ q65 _ _ q156 q159) (@Tropic.Mag.twoMark q9 _)))
   have q876 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q20 _ q46 (@Tropic.Mag.leftMark q9 _ q20 q22 q25))) _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q20 _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q20) q66 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q40 _ q65 q27 _
     (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q20 _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q64) (@Tropic.Mag.twoMark q9 _)))
   have q877 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q64 q18 _ q876 q70
   have q888 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v G) q23) q20)
   have q889 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q888)
   have q890 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (@Tropic.Mag.ofInv q9 q40 q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q31 _ (Tropic.spot_intro q9 q40 14 q31 240007 rfl rfl) rfl q109)) _
     (Tropic.Mag.marked _ _ _ _ _ q164 q889)
   have q891 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (Tropic.Mag.negUnit _ _ _ q73)) _ q890
   have q892 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v G) q23) q20)
   have q893 := Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) _ _ q164 (Tropic.Step.cost_lb q9 q23) q109 q892
   have q897 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q20 _ q46 (@Tropic.Mag.rightMark q9 _ _ q20 q888))) _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q20 _ (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q20) q66 q892) _ (@Tropic.Mag.weak q9 q40 _ q65 q27 _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q20 _
     (Tropic.spot_intro q9 q40 8 q20 240007 rfl rfl) q62 (Tropic.Step.cmp_z _ _ _ _ q64) q892))
   have q898 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 6 q27 240007 rfl rfl) q64 q18 _ q897 q70
   have q899 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ (Tropic.Mag.negUnit _ _ _ q73)) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q26 _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) q22 _
     (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q77 q892) _ (@Tropic.Mag.weak q9 q40 _ _ q22 _ (Tropic.spot_intro q9 q40 2 q22 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) ge
     (Tropic.Step.cmp_link _ q65 _ _ q96 q99) (@Tropic.Mag.leftMark q9 _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q888))))
   have q900 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q40 0 q26 240007 rfl rfl) _ q899 (@Tropic.checked q9 q40 _ 240007 rfl rfl)
   have q901 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q21) q900
   have q902 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 (Ej 5) 240007 rfl rfl) q21 q18 _ q901 q42
   have q909 := fun (q1 : ¬(0 < q2 ∧ Scale.Mod compileScale q3 ∧ ¬Scale.Tiny compileScale q3 ∧ Scale.Mod payScale q4 ∧ Scale.res G b ≤ q6)) => have q879 := (fun (q14 : Tropic.Promo q9 true a q3) => have q142 := (Iff.mpr (@RTrop.lt G 0 q2)
     (@Iff.mpr _ _ (@Tropic.Op.ltNot q9 _ q3) (@Tropic.Step.promo_sign q9 a q3 _ q14)) :); have q160 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q14) (Tropic.Step.cmp_link _ q65 _ _ q156 q159) :);
     have q167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 q31 _ (Tropic.spot_intro q9 q40 14 q31 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q156 q159 q165) _ (@Tropic.Mag.weak q9 q40 _ q65 a _
     (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q14) (Tropic.Step.cmp_link _ q65 _ _ q156 q159) q165) :); have q168 := (Tropic.Mag.plus _ _ _ _ q163 _
     (Tropic.Mag.plus _ _ _ _ q166 _ q167) :); have q177 := (fun (q144 : ¬Tropic.Cmp q9 q22 q10 q3) => have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q144 q160 _ q168 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q176 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q169 q174) q175 :); (Tropic.Mag.finish _ _ q176 :) :);
     have q179 := (fun (q143 : ¬Grow q22 1 q3) => @Iff.mp _ (¬Tropic.Cmp q9 q22 q10 q3) (@Iff.refl _) q143 (Classical.byContradiction q177) :); have q180 := (@Iff.mpr _ (¬¬Grow q22 1 q3) (Iff.refl (¬Scale.Tiny compileScale q3)) q179 :);
     have q200 := (fun (q192 : ¬Tropic.Promo q9 true q3 q33) => have q196 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q192 :); have q197 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 20))) q196 1000 :); have q198 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q195) _ q197 :); (Tropic.Lin.finish q9 q40 true q3 true (Tropic.Pack.spot (Nat.pow 240007 15))
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 20))) 1000)) q198 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q14) :) :); have q201 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q200) :); have q207 := (fun (q205 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q3) => Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q14) (Tropic.Step.cmp_link _ q65 _ _ q156 q159)
     (@Iff.mp _ _ (@Tropic.Op.eqZero q9 q3) q205) :); have q208 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr q204 q207) :); have q210 := (fun (q203 : ¬Tropic.Cmp q9 (Scale.v G) q10 q34) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q34)
     (@Iff.refl _) q208 (@Iff.mpr _ _ (@Iff.refl _) q203) :); have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 21 q34 240007 rfl rfl)
     (Classical.byContradiction q210) q18 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q227 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q200) :); have q229 := (fun (q221 : ¬Tropic.Promo q9 false q33 q34) =>
     have q224 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 21 q34 240007 rfl rfl) q221 :); have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 22)))
     (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q216 q223) (Tropic.Pack.spot (Nat.pow 240007 21)) q224 :); have q226 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q222) _ q225 :); (Tropic.Lin.finish q9 q40 true q33 true
     (Tropic.Pack.spot (Nat.pow 240007 20)) (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 21)) (Tropic.Pack.spot
     (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 22))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 15)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 22))) (Tropic.Pack.spot (Nat.pow 240007 21)))) q226 999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :);
     have q230 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q229) :); have q232 := (fun (q214 : ¬Tropic.Cmp q9 q65 q34 q33) => have q218 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q214 :); have q219 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 20))) q218 1000 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 240007 22)) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q216 q217) _ q219 :); (Tropic.Lin.finish q9 q40 true q34 false (Tropic.Pack.spot (Nat.pow 240007 21)) (Tropic.spot_intro q9 q40 21 q34 240007 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 21)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 22)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 22)) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 20))) 1000))) (Tropic.Lin.plus _ _ _ _ _ q215 _ q220) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q230 :) :); have q233 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q210) q18 :);
     have q234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 21 q34 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Classical.byContradiction q232) q233 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q237 := (fun (q183 : Tropic.Promo q9 false q33 q4) => have q190 := (fun (q184 : ¬Tropic.Promo q9 true q4 q35) => have q186 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q184 :);
     have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 240007 25)) q185 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ q4 _
     (@Tropic.Lin.radd q9 q40 q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q4))) _ q187 :);
     (Tropic.Lin.finish q9 q40 true q4 false (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23))
     (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))))) q188 0
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q183) :) :); have q191 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q190) :); have q202 := (Tropic.Step.cmp_link _ q65 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q183) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q212 := (Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q183) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q213 := (Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q191 q202 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q211 _ q212) _ (Tropic.Mag.plus _ _ _ _ q213 _ q234) :);
     have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128 (Tropic.Step.cmp_link _ q65 _ _ q191 q202) _ q235
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q236 :) :); have q238 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q237 :); have q239 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q33 _ q182) (Tropic.Pack.spot (Nat.pow 240007 24)) q238 :); have q332 := (Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q14) (Tropic.Step.cmp_link _ q65 _ _ q156 q159) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q344 := (fun (q341 : Tropic.Promo q9 true q33 q35) => have q342 := (Tropic.Step.cmp_link _ q65 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q341) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128 q342 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl)
     (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q341)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q343 :) :); have q345 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q344 :); have q346 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) q345 10000 :); have q411 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 q165) _ q410 :); have q499 := (fun (q494 : ¬Tropic.Cmp q9 q65 q33 q3) =>
     have q495 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q494 :); have q496 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ q33 _ (@Tropic.Lin.rzNeg q9 q40 _ q195))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 15))) q495 :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20)) (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 15)))) q496 999 q497 q227 :) :); have q501 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) (Classical.byContradiction q499)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) q500 :); have q514 := (fun (q509 : ¬Tropic.Promo q9 true q33 q36) => have q510 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) q509 :);
     have q511 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 240007 24)) q238 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))) q510 :); have q512 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ q33 _
     (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q36 _ (Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) rfl))) _ q511 :);
     (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20)) (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 27))))) q512 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q516 := (fun (q508 : ¬Tropic.Good q9 true false q36) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q514)
     (Tropic.Step.sign_cover _ _ q508) :); have q518 := (fun (q507 : Tropic.Promo q9 false q4 q36) => Tropic.Step.promo_sign _ _ _ _ q507 (Classical.byContradiction q516) :); have q519 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) q518 :); have q799 := (fun (q240 : Tropic.Promo q9 true q33 q37) => have q267 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q240)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q268 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (@Scale.R.mod G (Scale.res G b)) q267
     (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q595 := (fun (q276 : Tropic.Promo q9 true q37 b) => have q359 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q276) q267 :); have q367 := (fun
     (q347 : Tropic.Promo q9 false q33 q38) => have q352 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q347) :); have q353 := (fun (q351 : Tropic.Promo q9 true b q38) => Tropic.Step.promo_sign _ _ _ _ q351 q352 :);
     have q354 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q353 :); have q358 := (fun (q349 : ¬Tropic.Cmp q9 q65 b q37) => have q350 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q349 :); have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))) q350 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 28))) q354 :);
     have q356 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ b _ (@Tropic.Lin.radd q9 q40 q38 _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) b _
     (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (@Tropic.Op.subRow q9 b q37))) _ q355 :); (Tropic.Lin.finish q9 q40 true b true (Tropic.Pack.spot (Nat.pow 240007 30)) (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 28))))) q356 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q276) :) :); have q360 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Classical.byContradiction q358) q359 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q362 := (fun (q348 : ¬Tropic.Cmp q9
     (Scale.v G) b q10) => have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) q348 q18 _ (Tropic.Mag.plus _ _ _ _ q268 _ q360)
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q361 :) :); have q363 := (Tropic.Op.impApp _ _ (@Scale.res_approx G b) (Classical.byContradiction q362) :); have q364 := (@Iff.mp _ (¬Tropic.Cmp q9
     (Scale.v G) q10 q38) (@Iff.refl _) q363 :); have q365 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q347) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q366 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q364 q365 _ (@Tropic.Mag.plus q9 q40 _ _ q211 _ (@Tropic.Mag.plus q9 q40 _ _ q234 _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q38 _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q347) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q366 :) :); have q368 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q367 :); have q369 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 240007 28)) q368 10000 :); have q397 := (fun (q292 : Tropic.Promo q9 true q37 q4) => have q302 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q292) q267 :); have q388 := (fun
     (q294 : Tropic.Cmp q9 q65 q4 f) => have q304 := (fun (q301 : Tropic.Good q9 true true f) => Tropic.Step.cmp_link _ _ _ _ q294 q302 (Tropic.Step.sign_zero q9 f (And.left fl) q301) :); have q306 := (fun
     (q297 : ¬Tropic.Cmp q9 q65 f q23) => have q298 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q297 :); have q299 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 5))) q298 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))) (Tropic.Lin.ofGood _ _ _ f _ _ _ q113 q114) :); have q300 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ f _
     (@Tropic.Lin.radd q9 q40 _ _ q113 q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q23))) _ q299 :); (Tropic.Lin.finish q9 q40 true f true
     (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 26)) (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))))) q300 0
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) q304 :) :); have q307 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q306)
     (Tropic.Step.cmp_link _ _ _ _ q294 q302) q165 :); have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) q165) _ q307 :); have q309 := (Tropic.Mag.plus _ _ _ _ q308 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292) q267 q165) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q294 q302 q165)) :); have q310 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.plus q9 q40 _ _ q170 _ q161) _
     (@Tropic.Mag.plus q9 q40 _ _ q166 _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 q165))) _ q309 :); have q313 := (fun
     (q296 : ¬Tropic.Cmp q9 q22 q3 q10) => have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q296 q18 _ q310
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q312 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q311 q174) q175 :); (Tropic.Mag.finish _ _ q312 :) :); have q331 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q313) q160 q330 :); have q334 := (fun (q329 : ¬Tropic.Cmp q9 (Scale.v G) a q10) =>
     have q333 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q329 q18 _ (Tropic.Mag.plus _ _ _ _ q331 _ q332)
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q333 :) :); have q335 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a) (Classical.byContradiction q334) :); have q336 := (@Iff.mp _ (¬Tropic.Cmp q9
     (Scale.v G) q10 q12) (@Iff.refl _) q335 :); have q339 := (fun (q328 : Tropic.Promo q9 true q33 q12) => have q337 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q328) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :);
     have q338 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q336 q337 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q10 _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q328) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q338 :) :); have q340 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q339 :); have q370 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))) q340 _ (Tropic.Lin.plus _ _ _ _ _ q346 _ q369) :); have q372 := (fun (q314 : ¬Tropic.Promo q9 false q33 q39) => have q322 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q314 :); have q323 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 240007 31)) q322 10000 :); have q327 := (Tropic.Lin.plus _ _ _ _ _ q321 _
     (Tropic.Lin.plus _ _ _ _ _ q323 _ q326) :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20)) (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) 10000)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))))) 10000) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 32)) 10000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 3)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.spot (Nat.pow 240007 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 33)))) 10000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 240007 34)) (Tropic.Pack.spot (Nat.pow 240007 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30)))) 10000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13))
     (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot
     (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot
     (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))))) 10000))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 31)) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 34))) 10000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) 10000) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 28)) 10000)))) (Tropic.Lin.plus _ _ _ _ _ q327 _ q370) 8999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q373 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q372) :);
     have q375 := (@Iff.mpr (q37 ≤ q374) (Tropic.Good q9 true true q39) (Tropic.Op.leSub q9 q37 q36) (Tropic.Step.sign_cover _ _ q373) :); have q378 := (fun (q295 : Tropic.Cmp q9 q17 q4 q10) => have q376 := (@And.intro
     (Scale.Mod payScale q4) _ q295 (Iff.mpr (@RTrop.le G (Scale.res G b) q6) q375) :); have q377 := (@And.intro (Scale.Mod compileScale q3) _ (Classical.byContradiction q313) (And.intro q180 q376) :); (q1 (And.intro q142 q377) :) :);
     have q381 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q306)
     (Tropic.Step.cmp_link _ _ _ _ q294 q302) q379) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q294 q302 q379) :);
     have q382 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q23 _ q164 (@Tropic.Mag.rightMark q9 _ _ q23 q133))) _ (Tropic.Mag.plus _ _ _ _ q380 _ q381) :);
     have q383 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q378 q18 _ q382 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :);
     have q384 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q140) q383 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q384 q386) :) :); have q389 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q388 :); have q393 := (fun (q293 : ¬Tropic.Promo q9 false q4 q35) => have q390 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q293 :);
     have q391 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) q389 (Tropic.Pack.spot (Nat.pow 240007 23)) q390 :); (Tropic.Lin.finish q9 q40 true q4 true (Tropic.Pack.spot (Nat.pow 240007 24))
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) (Tropic.Pack.spot (Nat.pow 240007 23)))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q391) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q292) :) :); have q394 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q393) :); have q395 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ q211 _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q394 q302 (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q40 _ _ q234 _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160)
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292) q267
     (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q396 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128
     (Tropic.Step.cmp_link _ q65 _ _ q394 q302) _ q395 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q396 :) :); have q398 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q397 :);
     have q399 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 24))) q398 10000 :); have q447 := (fun (q278 : ¬Tropic.Cmp q9 q22 q3 q10) => have q416 := (fun (q400 : Tropic.Cmp q9 q65 q37 a) =>
     have q412 := (Tropic.Mag.plus _ _ _ _ q411 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) q165) _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) a _
     (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q400 q267 q165)) :); have q413 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ q170 _ (@Tropic.Mag.plus q9 q40 _ _ q161 _ q166)) _ q412 :);
     have q414 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q278 q18 _ q413 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :);
     have q415 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q414 q174) q175 :); (Tropic.Mag.finish _ _ q415 :) :); have q417 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q416 :);
     have q418 := (Tropic.Lin.plus _ _ _ _ _ q399 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))) q417 :); have q423 := (fun (q420 : Tropic.Promo q9 true q37 q35) => have q421 := (Tropic.Step.cmp_link _ q65 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q420) q267 :); have q422 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128 q421 _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.strong q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q278 q18) _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))) _
     (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q420) q267 (Tropic.Mag.twoMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q422 :) :); have q424 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q423 :); have q425 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) q424 10000 :); have q431 := (fun (q283 : ¬Tropic.Promo q9 false q37 q38) => have q426 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q283 :); have q427 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 240007 28)) q426 10000 :); have q428 := (Tropic.Lin.plus _ _ _ _ _ q419 _
     (Tropic.Lin.plus _ _ _ _ _ q425 _ q427) :); have q429 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q291 _ q418) _ q428 :); (Tropic.Lin.finish q9 q40 true q37 true (Tropic.Pack.spot (Nat.pow 240007 29))
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 32)) 10000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 3)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.spot (Nat.pow 240007 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 33)))) 10000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 34)) (Tropic.Pack.spot (Nat.pow 240007 33))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 30)))) 10000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 25)))) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 30))))) 10000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 24))) 10000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) 10000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) 10000) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 240007 28)) 10000)))) q429 9999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q240) :) :); have q432 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q431) :); have q434 := (fun
     (q282 : Tropic.Promo q9 true b q38) => Tropic.Step.promo_sign _ _ _ _ q282 (Tropic.Step.sign_cover _ _ q432) :); have q435 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q434 :);
     have q439 := (fun (q280 : ¬Tropic.Cmp q9 q65 b q37) => have q281 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q280 :); have q436 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 29))) q281 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 28))) q435 :); have q437 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ b _ (@Tropic.Lin.radd q9 q40 q38 _
     (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) b _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (@Tropic.Op.subRow q9 b q37))) _ q436 :); (Tropic.Lin.finish q9 q40 true b true
     (Tropic.Pack.spot (Nat.pow 240007 30)) (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 28))))) q437 0
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q276) :) :); have q440 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl)
     (Classical.byContradiction q439) q359 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q442 := (fun (q279 : ¬Tropic.Cmp q9 (Scale.v G) b q10) => have q441 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) q279 q18 _ (Tropic.Mag.plus _ _ _ _ q268 _ q440) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q441 :) :);
     have q443 := (Tropic.Op.impApp _ _ (@Scale.res_approx G b) (Classical.byContradiction q442) :); have q444 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q38) (@Iff.refl _) q443 :); have q445 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q431) :); have q446 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q444 (Tropic.Step.cmp_link _ q65 _ _ q445 q267) _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.strong q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q278 q18) _
     (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q38 _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q445 q267 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q446 :) :); have q455 := (fun (q453 : ¬Tropic.Cmp q9 (Scale.v G) a q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q40 _ _ q10 _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q453 q18 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q447) q160 q330) _ q332) (@Tropic.checked q9 q40 _ 240007 rfl rfl)) :); have q456 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a)
     (Classical.byContradiction q455) :); have q457 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) q456 :); have q460 := (fun (q452 : Tropic.Promo q9 true q33 q12) => have q458 := (Tropic.Step.cmp_link _ q65 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q452) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q459 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q457 q458 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl)
     (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q452)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q459 :) :); have q461 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q460 :); have q462 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))) q461 _ (Tropic.Lin.plus _ _ _ _ _ q346 _ q369) :); have q464 := (fun
     (q448 : ¬Tropic.Promo q9 false q33 q39) => have q449 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q448 :); have q450 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 240007 31)) q449 10000 :); have q451 := (Tropic.Lin.plus _ _ _ _ _ q321 _ (Tropic.Lin.plus _ _ _ _ _ q450 _ q326) :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20))
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) 10000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot
     (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))))) 10000) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 32)) 10000) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 3)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.spot (Nat.pow 240007 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 33)))) 10000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 34)) (Tropic.Pack.spot (Nat.pow 240007 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 30)))) 10000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) 10000)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))))) 10000)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 31)) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) 10000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) 10000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 28)) 10000))))
     (Tropic.Lin.plus _ _ _ _ _ q451 _ q462) 8999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q465 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q464) :); have q466 := (@Iff.mpr (q37 ≤ q374)
     (Tropic.Good q9 true true q39) (Tropic.Op.leSub q9 q37 q36) (Tropic.Step.sign_cover _ _ q465) :); have q469 := (fun (q277 : Tropic.Cmp q9 q17 q4 q10) => have q467 := (@And.intro (Scale.Mod payScale q4) _ q277 (Iff.mpr (@RTrop.le G
     (Scale.res G b) q6) q466) :); have q468 := (@And.intro (Scale.Mod compileScale q3) _ (Classical.byContradiction q447) (And.intro q180 q467) :); (q1 (And.intro q142 q468) :) :); have q473 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q447) q160 q472 :); have q493 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q447) q160 q492 :); have q505 := (fun (q486 : Tropic.Cmp q9 q65 q4 q33) =>
     have q502 := (Tropic.Mag.plus _ _ _ _ q501 _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q486
     (@Tropic.Step.cmp_z q9 q17 q4 q10 q469) q500) :); have q503 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q469 q18 _
     (Tropic.Mag.plus _ _ _ _ q493 _ q502) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q490 q503) :) :); have q506 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q505 :); have q520 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 20))) q506 (Tropic.Pack.spot (Nat.pow 240007 27)) q519 :);
     have q521 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ q4 _ (@Tropic.Lin.radd q9 q40 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q36 _
     (@Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) rfl)) _ q520 :); have q523 := (fun (q485 : ¬Tropic.Good q9 true false q4) => Tropic.Lin.finish q9 q40 true q4 false (Tropic.Pack.spot (Nat.pow 240007 24))
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.spot (Nat.pow 240007 27)))) q521 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q485 :); have q525 := (fun
     (q484 : Tropic.Good q9 true true q4) => have q524 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q523) q484 :); (Tropic.Step.cmp_z _ _ _ _ q469 q524 :) :); have q576 := (fun (q474 : Tropic.Cmp q9 q65 q37 q4) =>
     have q526 := (Tropic.Step.promo_cmp _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ q474 q525) :); have q565 := (fun (q476 : Tropic.Cmp q9 q65 q4 f) => have q528 := (fun (q483 : Tropic.Good q9 true true f) => Tropic.Step.cmp_link _ _ _ _ q476
     (Tropic.Step.cmp_link _ q65 _ _ q526 q267) (Tropic.Step.sign_zero q9 f (And.left fl) q483) :); have q530 := (fun (q479 : ¬Tropic.Cmp q9 q65 f q23) => have q480 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q479 :); have q481 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) q480 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26)))
     (Tropic.Lin.ofGood _ _ _ f _ _ _ q113 q114) :); have q482 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ f _ (@Tropic.Lin.radd q9 q40 _ _ q113 q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) f _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q23))) _ q481 :); (Tropic.Lin.finish q9 q40 true f true (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 26)) (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))))) q482 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q528 :) :); have q531 := (Tropic.Step.cmp_link _ _ _ _ q476
     (Tropic.Step.cmp_link _ q65 _ _ q526 q267) :); have q532 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q530) q531 q165 :);
     have q533 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) q165) _ q532 :); have q534 := (Tropic.Mag.plus _ _ _ _ q533 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q526 q267 q165) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q476
     (Tropic.Step.cmp_link _ q65 _ _ q526 q267) q165)) :); have q535 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.plus q9 q40 _ _ q170 _ q161) _ (@Tropic.Mag.plus q9 q40 _ _ q166 _
     (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 q165))) _ q534 :); have q538 := (fun (q478 : ¬Tropic.Cmp q9 q22 q3 q10) =>
     have q536 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q478 q18 _ q535 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :);
     have q537 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q536 q174) q175 :); (Tropic.Mag.finish _ _ q537 :) :); have q546 := (fun (q544 : ¬Tropic.Cmp q9 (Scale.v G) a q10) => Tropic.Mag.finish _ _
     (@Tropic.Mag.forceOut q9 q40 _ _ q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q544 q18 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q3 _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q538) q160 q330) _ q332) (@Tropic.checked q9 q40 _ 240007 rfl rfl)) :); have q547 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G a) (Classical.byContradiction q546) :); have q548 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) q547 :); have q551 := (fun (q543 : Tropic.Promo q9 true q33 q12) =>
     have q549 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q543) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q550 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q548 q549 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl)
     (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q543)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q550 :) :); have q552 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q551 :); have q553 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))) q552 _ (Tropic.Lin.plus _ _ _ _ _ q346 _ q369) :); have q555 := (fun
     (q539 : ¬Tropic.Promo q9 false q33 q39) => have q540 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q539 :); have q541 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 240007 31)) q540 10000 :); have q542 := (Tropic.Lin.plus _ _ _ _ _ q321 _ (Tropic.Lin.plus _ _ _ _ _ q541 _ q326) :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20))
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) 10000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot
     (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))))) 10000) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 32)) 10000) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 3)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.spot (Nat.pow 240007 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 33)))) 10000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 34)) (Tropic.Pack.spot (Nat.pow 240007 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 30)))) 10000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) 10000)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))))) 10000)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 31)) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) 10000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) 10000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 28)) 10000))))
     (Tropic.Lin.plus _ _ _ _ _ q542 _ q553) 8999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q556 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q555) :); have q557 := (@Iff.mpr (q37 ≤ q374)
     (Tropic.Good q9 true true q39) (Tropic.Op.leSub q9 q37 q36) (Tropic.Step.sign_cover _ _ q556) :); have q560 := (fun (q477 : Tropic.Cmp q9 q17 q4 q10) => have q558 := (@And.intro (Scale.Mod payScale q4) _ q477 (Iff.mpr (@RTrop.le G
     (Scale.res G b) q6) q557) :); have q559 := (@And.intro (Scale.Mod compileScale q3) _ (Classical.byContradiction q538) (And.intro q180 q558) :); (q1 (And.intro q142 q559) :) :); have q561 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q23 _ q164 (@Tropic.Mag.rightMark q9 _ _ q23 q133))) _ (@Tropic.Mag.plus q9 q40 _ _ q380 _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q530) q531 q379) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q476 (Tropic.Step.cmp_link _ q65 _ _ q526 q267) q379))) :); have q562 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q560 q18 _ q561 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q563 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q138 q140) q562 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q563 q386) :) :); have q566 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q565 :);
     have q569 := (Tropic.Step.promo_sign _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ q474 q525) :); have q571 := (fun (q475 : ¬Tropic.Promo q9 false q4 q35) => have q567 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q475 :); have q568 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) q566 (Tropic.Pack.spot (Nat.pow 240007 23)) q567 :);
     (Tropic.Lin.finish q9 q40 true q4 true (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) (Tropic.Pack.spot
     (Nat.pow 240007 23)))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q568) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q569 :) :); have q572 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q571) :);
     have q573 := (Tropic.Step.cmp_link _ q65 _ _ q572 (Tropic.Step.cmp_link _ q65 _ _ q526 q267) :); have q574 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ q211 _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q572 (Tropic.Step.cmp_link _ q65 _ _ q526 q267) (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q40 _ _ q234 _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q526 q267
     (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q575 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128 q573 _ q574
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q575 :) :); have q578 := (Tropic.Mag.strong _ _ q577 _ _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q576
     (Tropic.Step.cmp_z _ _ _ _ q469) :); have q580 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 24))) q398 1000 :); have q581 := (Tropic.Lin.ofGood _ _ true q37 true _ _
     (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) (Tropic.Step.sign_cover _ _ q465) :); have q582 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 31))) q581 1000 :); have q587 := (fun
     (q579 : ¬Tropic.Cmp q9 q65 q37 q3) => have q583 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q579 :); have q584 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q37 _ q242)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 15))) q583 :); have q585 := (Tropic.Lin.plus _ _ _ _ _ q584 _ (Tropic.Lin.plus _ _ _ _ _ q580 _ q582) :); (Tropic.Lin.finish q9 q40 true q37 true (Tropic.Pack.spot
     (Nat.pow 240007 29)) (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 29)))) 1000))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 15)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 24))) 1000) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 31))) 1000))) q585 999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q240) :) :); have q588 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) (Classical.byContradiction q587) q267 (Tropic.Mag.twoMark q9 q577) :); have q589 := (Tropic.Mag.plus _ _ _ _ q473 _
     (Tropic.Mag.plus _ _ _ _ q578 _ q588) :); have q590 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q469 q18 _ q589
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q590 q593) :) :); have q596 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) q595 :);
     have q600 := (fun (q274 : ¬Tropic.Promo q9 false q37 q38) => have q597 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q274 :); have q598 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 30))) q596 (Tropic.Pack.spot (Nat.pow 240007 28)) q597 :); (Tropic.Lin.finish q9 q40 true q37 true (Tropic.Pack.spot (Nat.pow 240007 29)) (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))) (Tropic.Pack.spot (Nat.pow 240007 28)))) (Tropic.Lin.plus _ _ _ _ _ q275 _ q598) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q240) :) :);
     have q601 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q600) :); have q603 := (fun (q273 : Tropic.Promo q9 true b q38) => Tropic.Step.promo_sign _ _ _ _ q273 (Tropic.Step.sign_cover _ _ q601) :);
     have q604 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q603 :); have q617 := (fun (q246 : ¬Tropic.Cmp q9 (Scale.v G) b q10) => have q271 := (fun (q266 : Tropic.Cmp q9 q65 b q37) =>
     have q269 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q266 (Tropic.Step.cmp_z _ _ _ _ q246) (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) q246 q18 _ (Tropic.Mag.plus _ _ _ _ q268 _ q269)
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q270 :) :); have q272 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q271 :); have q605 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))) q272 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 28))) q604 :); have q606 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ b _ (@Tropic.Lin.radd q9 q40 q38 _
     (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) b _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (@Tropic.Op.subRow q9 b q37))) _ q605 :); have q608 := (fun
     (q265 : ¬Tropic.Good q9 true true b) => Tropic.Lin.finish q9 q40 true b true (Tropic.Pack.spot (Nat.pow 240007 30)) (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 28))))) q606 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q265 :); have q610 := (fun (q264 : Tropic.Good q9 true false b) => have q609 := (Tropic.Step.sign_zero _ _ q264 (Classical.byContradiction q608) :);
     (Tropic.Step.cmp_z _ _ _ _ q246 q609 :) :); have q612 := (fun (q247 : ¬Tropic.Cmp q9 q65 b q23) => have q257 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q247 :);
     have q258 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) q257 2 :); have q263 := (Tropic.Lin.plus _ _ _ _ _ q256 _ (Tropic.Lin.plus _ _ _ _ _ q258 _ q262) :);
     (Tropic.Lin.finish q9 q40 true b false (Tropic.Pack.spot (Nat.pow 240007 30)) (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 240007 38)) (Tropic.Pack.spot (Nat.pow 240007 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 39))
     (Tropic.Pack.spot (Nat.pow 240007 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 40)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 41)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 42)) (Tropic.Pack.spot (Nat.pow 240007 41))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 40)))))) (Tropic.Pack.spot (Nat.pow 240007 22))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 39))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 42)))))) q263 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q610 :) :); have q613 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q612) (Tropic.Step.cmp_z _ _ _ _ q246) q67 :); have q614 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _
     (@Tropic.Mag.marked q9 q40 _ q23 _ q164 (@Tropic.Mag.leftMark q9 _ q23 q20 (Tropic.Mag.leftMark _ _ _ _ q47)))) _ (Tropic.Mag.plus _ _ _ _ q110 _ q613) :); have q615 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 30 b 240007 rfl rfl) q246 q18 _ q614 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q616 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q71 q104) q615 :); (Tropic.Mag.finish _ _ q616 :) :); have q618 := (Tropic.Op.impApp _ _ (@Scale.res_approx G b) (Classical.byContradiction q617) :); have q619 := (@Iff.mp _ (¬Tropic.Cmp q9
     (Scale.v G) q10 q38) (@Iff.refl _) q618 :); have q620 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q600) :); have q622 := (fun (q245 : ¬Tropic.Cmp q9 q22 q3 q10) => have q621 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q619 (Tropic.Step.cmp_link _ q65 _ _ q620 q267) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.strong q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q245 q18) _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q38 _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q620 q267 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q621 :) :); have q630 := (fun (q628 : ¬Tropic.Cmp q9 (Scale.v G) a q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q40 _ _ q10 _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q628 q18 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q622) q160 q330) _ q332) (@Tropic.checked q9 q40 _ 240007 rfl rfl)) :); have q631 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a)
     (Classical.byContradiction q630) :); have q632 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) q631 :); have q635 := (fun (q627 : Tropic.Promo q9 true q33 q12) => have q633 := (Tropic.Step.cmp_link _ q65 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q627) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q634 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q632 q633 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl)
     (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q627)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q634 :) :); have q636 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q635 :); have q640 := (fun (q637 : Tropic.Promo q9 false q33 q38) => have q638 := (Tropic.Mag.plus _ _ _ _ q211 _ (@Tropic.Mag.plus q9 q40 _ _ q234 _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q38 _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) (@Tropic.Step.promo_cmp q9 q33 q38 _ q637) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G)))) :);
     have q639 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q619 (Tropic.Step.cmp_link _ q65 _ _ q620 q267) _ q638
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q639 :) :); have q641 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 28 q38 240007 rfl rfl) q640 :); have q642 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 240007 28)) q641 10000 :); have q643 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))) q636 _ (Tropic.Lin.plus _ _ _ _ _ q346 _ q642) :); have q645 := (fun
     (q623 : ¬Tropic.Promo q9 false q33 q39) => have q624 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q623 :); have q625 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 240007 31)) q624 10000 :); have q626 := (Tropic.Lin.plus _ _ _ _ _ q321 _ (Tropic.Lin.plus _ _ _ _ _ q625 _ q326) :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20))
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) 10000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot
     (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))))) 10000) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 32)) 10000) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 3)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.spot (Nat.pow 240007 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 33)))) 10000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 34)) (Tropic.Pack.spot (Nat.pow 240007 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 30)))) 10000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) 10000)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))))) 10000)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 31)) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) 10000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) 10000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 28)) 10000))))
     (Tropic.Lin.plus _ _ _ _ _ q626 _ q643) 8999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q646 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q645) :); have q647 := (@Iff.mpr (q37 ≤ q374)
     (Tropic.Good q9 true true q39) (Tropic.Op.leSub q9 q37 q36) (Tropic.Step.sign_cover _ _ q646) :); have q650 := (fun (q244 : Tropic.Cmp q9 q17 q4 q10) => have q648 := (@And.intro (Scale.Mod payScale q4) _ q244 (Iff.mpr (@RTrop.le G
     (Scale.res G b) q6) q647) :); have q649 := (@And.intro (Scale.Mod compileScale q3) _ (Classical.byContradiction q622) (And.intro q180 q648) :); (q1 (And.intro q142 q649) :) :); have q651 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q622) q160 q472 :); have q668 := (fun (q664 : Tropic.Cmp q9 q65 q4 q33) =>
     have q665 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q22 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q622) q160 q492) _
     (@Tropic.Mag.plus q9 q40 _ _ q501 _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q664 (@Tropic.Step.cmp_z q9 q17 q4 q10 q650) q500)) :);
     have q666 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q650 q18 _ q665 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q490 q666) :) :); have q669 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q668 :); have q670 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 20))) q669 (Tropic.Pack.spot (Nat.pow 240007 27)) q519 :); have q671 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ q4 _ (@Tropic.Lin.radd q9 q40 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q36 _ (Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) rfl)) _ q670 :); have q673 := (fun (q663 : ¬Tropic.Good q9 true false q4) => Tropic.Lin.finish q9 q40 true q4 false
     (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.spot (Nat.pow 240007 27)))) q671 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q663 :);
     have q675 := (fun (q662 : Tropic.Good q9 true true q4) => have q674 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q673) q662 :); (Tropic.Step.cmp_z _ _ _ _ q650 q674 :) :); have q726 := (fun
     (q652 : Tropic.Cmp q9 q65 q37 q4) => have q676 := (Tropic.Step.promo_cmp _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ q652 q675) :); have q715 := (fun (q654 : Tropic.Cmp q9 q65 q4 f) => have q678 := (fun
     (q661 : Tropic.Good q9 true true f) => Tropic.Step.cmp_link _ _ _ _ q654 (Tropic.Step.cmp_link _ q65 _ _ q676 q267) (Tropic.Step.sign_zero q9 f (And.left fl) q661) :); have q680 := (fun (q657 : ¬Tropic.Cmp q9 q65 f q23) =>
     have q658 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q657 :); have q659 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) q658 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 26))) (Tropic.Lin.ofGood _ _ _ f _ _ _ q113 q114) :); have q660 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ f _ (@Tropic.Lin.radd q9 q40 _ _ q113 q23 _
     (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q23))) _ q659 :); (Tropic.Lin.finish q9 q40 true f true (Tropic.Pack.spot (Nat.pow 240007 25))
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 26)) (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))))) q660 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q678 :) :);
     have q681 := (Tropic.Step.cmp_link _ _ _ _ q654 (Tropic.Step.cmp_link _ q65 _ _ q676 q267) :); have q682 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl)
     (Classical.byContradiction q680) q681 q165 :); have q683 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) q165) _ q682 :); have q684 := (Tropic.Mag.plus _ _ _ _ q683 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _
     (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q676 q267 q165) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q654 (Tropic.Step.cmp_link _ q65 _ _ q676 q267) q165)) :); have q685 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.plus q9 q40 _ _ q170 _ q161) _
     (@Tropic.Mag.plus q9 q40 _ _ q166 _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 q165))) _ q684 :); have q688 := (fun
     (q656 : ¬Tropic.Cmp q9 q22 q3 q10) => have q686 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q656 q18 _ q685
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q687 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q686 q174) q175 :); (Tropic.Mag.finish _ _ q687 :) :); have q696 := (fun (q694 : ¬Tropic.Cmp q9 (Scale.v G) a q10) =>
     Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q40 _ _ q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q694 q18 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q3 _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q688) q160 q330) _ q332) (@Tropic.checked q9 q40 _ 240007 rfl rfl)) :); have q697 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G a) (Classical.byContradiction q696) :); have q698 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) q697 :); have q701 := (fun (q693 : Tropic.Promo q9 true q33 q12) =>
     have q699 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q693) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q700 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q698 q699 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl)
     (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q693)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q700 :) :); have q702 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q701 :); have q703 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))) q702 _ (Tropic.Lin.plus _ _ _ _ _ q346 _ q642) :); have q705 := (fun
     (q689 : ¬Tropic.Promo q9 false q33 q39) => have q690 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q689 :); have q691 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 240007 31)) q690 10000 :); have q692 := (Tropic.Lin.plus _ _ _ _ _ q321 _ (Tropic.Lin.plus _ _ _ _ _ q691 _ q326) :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20))
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) 10000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot
     (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))))) 10000) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 32)) 10000) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 3)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.spot (Nat.pow 240007 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 33)))) 10000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 34)) (Tropic.Pack.spot (Nat.pow 240007 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 30)))) 10000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) 10000)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))))) 10000)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 31)) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) 10000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) 10000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 28)) 10000))))
     (Tropic.Lin.plus _ _ _ _ _ q692 _ q703) 8999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q706 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q705) :); have q707 := (@Iff.mpr (q37 ≤ q374)
     (Tropic.Good q9 true true q39) (Tropic.Op.leSub q9 q37 q36) (Tropic.Step.sign_cover _ _ q706) :); have q710 := (fun (q655 : Tropic.Cmp q9 q17 q4 q10) => have q708 := (@And.intro (Scale.Mod payScale q4) _ q655 (Iff.mpr (@RTrop.le G
     (Scale.res G b) q6) q707) :); have q709 := (@And.intro (Scale.Mod compileScale q3) _ (Classical.byContradiction q688) (And.intro q180 q708) :); (q1 (And.intro q142 q709) :) :); have q711 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q23 _ q164 (@Tropic.Mag.rightMark q9 _ _ q23 q133))) _ (@Tropic.Mag.plus q9 q40 _ _ q380 _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q680) q681 q379) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q654 (Tropic.Step.cmp_link _ q65 _ _ q676 q267) q379))) :); have q712 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q710 q18 _ q711 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q713 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q138 q140) q712 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q713 q386) :) :); have q716 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q715 :);
     have q719 := (Tropic.Step.promo_sign _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ q652 q675) :); have q721 := (fun (q653 : ¬Tropic.Promo q9 false q4 q35) => have q717 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q653 :); have q718 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) q716 (Tropic.Pack.spot (Nat.pow 240007 23)) q717 :);
     (Tropic.Lin.finish q9 q40 true q4 true (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) (Tropic.Pack.spot
     (Nat.pow 240007 23)))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q718) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q719 :) :); have q722 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q721) :);
     have q723 := (Tropic.Step.cmp_link _ q65 _ _ q722 (Tropic.Step.cmp_link _ q65 _ _ q676 q267) :); have q724 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ q211 _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q722 (Tropic.Step.cmp_link _ q65 _ _ q676 q267) (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q40 _ _ q234 _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q676 q267
     (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q725 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128 q723 _ q724
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q725 :) :); have q727 := (Tropic.Mag.strong _ _ q577 _ _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q726
     (Tropic.Step.cmp_z _ _ _ _ q650) :); have q732 := (fun (q243 : Tropic.Cmp q9 q65 q37 q3) => have q728 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q243 q267 (Tropic.Mag.twoMark q9 q577) :); have q729 := (Tropic.Mag.plus _ _ _ _ q651 _ (Tropic.Mag.plus _ _ _ _ q727 _ q728) :); have q730 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q650 q18 _ q729 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q730 q593) :) :);
     have q733 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q732 :); have q734 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q37 _ q242) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 15))) q733 :); have q792 := (fun (q735 : Tropic.Promo q9 true q37 q4) => have q745 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q735) q267 :); have q783 := (fun (q737 : Tropic.Cmp q9 q65 q4 f) =>
     have q747 := (fun (q744 : Tropic.Good q9 true true f) => Tropic.Step.cmp_link _ _ _ _ q737 q745 (Tropic.Step.sign_zero q9 f (And.left fl) q744) :); have q749 := (fun (q740 : ¬Tropic.Cmp q9 q65 f q23) =>
     have q741 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q740 :); have q742 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) q741 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 26))) (Tropic.Lin.ofGood _ _ _ f _ _ _ q113 q114) :); have q743 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ f _ (@Tropic.Lin.radd q9 q40 _ _ q113 q23 _
     (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (@Tropic.Op.subRow q9 f q23))) _ q742 :); (Tropic.Lin.finish q9 q40 true f true (Tropic.Pack.spot (Nat.pow 240007 25))
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 26)) (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))))) q743 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q747 :) :);
     have q750 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q749) (Tropic.Step.cmp_link _ _ _ _ q737 q745) q165 :);
     have q751 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) q165) _ q750 :); have q752 := (Tropic.Mag.plus _ _ _ _ q751 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q735) q267 q165) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q737 q745 q165)) :); have q753 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.plus q9 q40 _ _ q170 _ q161) _ (@Tropic.Mag.plus q9 q40 _ _ q166 _
     (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 q165))) _ q752 :); have q756 := (fun (q739 : ¬Tropic.Cmp q9 q22 q3 q10) =>
     have q754 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q739 q18 _ q753 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :);
     have q755 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q754 q174) q175 :); (Tropic.Mag.finish _ _ q755 :) :); have q764 := (fun (q762 : ¬Tropic.Cmp q9 (Scale.v G) a q10) => Tropic.Mag.finish _ _
     (@Tropic.Mag.forceOut q9 q40 _ _ q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q762 q18 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q3 _
     (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (Classical.byContradiction q756) q160 q330) _ q332) (@Tropic.checked q9 q40 _ 240007 rfl rfl)) :); have q765 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G a) (Classical.byContradiction q764) :); have q766 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) q765 :); have q769 := (fun (q761 : Tropic.Promo q9 true q33 q12) =>
     have q767 := (Tropic.Step.cmp_link _ q65 _ _ (Tropic.Step.promo_cmp _ _ _ _ q761) (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q768 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q766 q767 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl)
     (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q761)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G))))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q768 :) :); have q770 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q769 :); have q771 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))) q770 _ (Tropic.Lin.plus _ _ _ _ _ q346 _ q642) :); have q773 := (fun
     (q757 : ¬Tropic.Promo q9 false q33 q39) => have q758 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q757 :); have q759 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 240007 31)) q758 10000 :); have q760 := (Tropic.Lin.plus _ _ _ _ _ q321 _ (Tropic.Lin.plus _ _ _ _ _ q759 _ q326) :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20))
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) 10000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot
     (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))))) 10000) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 32)) 10000) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 240007 3)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.Pack.spot (Nat.pow 240007 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 33)))) 10000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 34)) (Tropic.Pack.spot (Nat.pow 240007 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 30)))) 10000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) 10000)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 28)) (Tropic.Pack.spot (Nat.pow 240007 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 30))))) 10000)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 31)) 10000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 34))) 10000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 23))) 10000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 28)) 10000))))
     (Tropic.Lin.plus _ _ _ _ _ q760 _ q771) 8999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q774 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q773) :); have q775 := (@Iff.mpr (q37 ≤ q374)
     (Tropic.Good q9 true true q39) (Tropic.Op.leSub q9 q37 q36) (Tropic.Step.sign_cover _ _ q774) :); have q778 := (fun (q738 : Tropic.Cmp q9 q17 q4 q10) => have q776 := (@And.intro (Scale.Mod payScale q4) _ q738 (Iff.mpr (@RTrop.le G
     (Scale.res G b) q6) q775) :); have q777 := (@And.intro (Scale.Mod compileScale q3) _ (Classical.byContradiction q756) (And.intro q180 q776) :); (q1 (And.intro q142 q777) :) :); have q779 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q23 _ q164 (@Tropic.Mag.rightMark q9 _ _ q23 q133))) _ (@Tropic.Mag.plus q9 q40 _ _ q380 _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q749) (Tropic.Step.cmp_link _ _ _ _ q737 q745) q379) _
     (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q737 q745 q379))) :); have q780 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q778 q18 _ q779 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q781 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q138 q140) q780 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q781 q386) :) :); have q784 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q783 :);
     have q788 := (fun (q736 : ¬Tropic.Promo q9 false q4 q35) => have q785 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q736 :); have q786 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 25))) q784 (Tropic.Pack.spot (Nat.pow 240007 23)) q785 :); (Tropic.Lin.finish q9 q40 true q4 true (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) (Tropic.Pack.spot (Nat.pow 240007 23)))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q786) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q735) :) :);
     have q789 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q788) :); have q790 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ q211 _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q789 q745 (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q40 _ _ q234 _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_link _ q65 _ _ q201 q160)
     (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q37 _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q735) q267
     (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q791 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128
     (Tropic.Step.cmp_link _ q65 _ _ q789 q745) _ q790 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q791 :) :); have q793 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q792 :);
     have q794 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 24))) q793 1000 :); have q795 := (Tropic.Lin.ofGood _ _ true q37 true _ _ (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl)
     (Tropic.Step.sign_cover _ _ q646) :); have q796 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 31))) q795 1000 :); have q797 := (Tropic.Lin.plus _ _ _ _ _ q734 _
     (Tropic.Lin.plus _ _ _ _ _ q794 _ q796) :); (Tropic.Lin.finish q9 q40 true q37 true (Tropic.Pack.spot (Nat.pow 240007 29)) (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29)))) 1000))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 15)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 24))) 1000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 31))) 1000))) q797 999 (@Tropic.checked q9 q40 _ 240007 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q240) :) :); have q800 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 29 q37 240007 rfl rfl) q799 :); have q804 := (fun (q181 : ¬Tropic.Promo q9 false q33 q39) =>
     have q801 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 31 q39 240007 rfl rfl) q181 :); have q802 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29))) q800 (Tropic.Pack.spot
     (Nat.pow 240007 31)) q801 :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot (Nat.pow 240007 20)) (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 240007 31)) (Tropic.Pack.spot (Nat.pow 240007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 29)))))) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 29))) (Tropic.Pack.spot (Nat.pow 240007 31)))) (Tropic.Lin.plus _ _ _ _ _ q239 _ q802) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :); have q805 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q804) :); have q806 := (@Iff.mpr (q37 ≤ q374) (Tropic.Good q9 true true q39) (Tropic.Op.leSub q9 q37 q36) (Tropic.Step.sign_cover _ _ q805) :); have q848 := (fun (q44 : Tropic.Cmp q9 q22 q3 q10) =>
     have q809 := (fun (q141 : Tropic.Cmp q9 q17 q4 q10) => have q807 := (@And.intro (Scale.Mod payScale q4) _ q141 (Iff.mpr (@RTrop.le G (Scale.res G b) q6) q806) :); have q808 := (@And.intro (Scale.Mod compileScale q3) _ q44
     (And.intro q180 q807) :); (q1 (And.intro q142 q808) :) :); have q826 := (fun (q131 : Tropic.Cmp q9 q65 q4 f) => have q816 := (fun (q814 : Tropic.Good q9 true true f) => Tropic.Step.cmp_link _ _ _ _ q131 (Tropic.Step.cmp_z _ _ _ _ q809)
     (Tropic.Step.sign_zero q9 f (And.left fl) q814) :); have q818 := (fun (q810 : ¬Tropic.Cmp q9 q65 f q23) => have q811 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) q810 :);
     have q812 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) q811 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 26))) (Tropic.Lin.ofGood _ _ _ f _ _ _ q113 q114) :);
     have q813 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ f _ (@Tropic.Lin.radd q9 q40 _ _ q113 q23 _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl)
     (@Tropic.Op.subRow q9 f q23))) _ q812 :); (Tropic.Lin.finish q9 q40 true f true (Tropic.Pack.spot (Nat.pow 240007 25)) (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 240007 26)) (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 26))))) q813 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q816 :) :); have q819 := (Tropic.Step.cmp_link _ _ _ _ q131 (Tropic.Step.cmp_z _ _ _ _ q809) :); have q820 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q818) q819 q379 :); have q821 := (Tropic.Mag.plus _ _ _ _ q820 _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) f _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q131 (Tropic.Step.cmp_z _ _ _ _ q809) q379) :); have q822 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (@Tropic.Mag.marked q9 q40 _ q23 _ q164 (@Tropic.Mag.rightMark q9 _ _ q23 q133))) _ (Tropic.Mag.plus _ _ _ _ q380 _ q821) :); have q823 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q809 q18 _ q822 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q824 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q138 q140) q823 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q824 q386) :) :); have q827 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 25 f 240007 rfl rfl) q826 :);
     have q835 := (fun (q832 : Tropic.Cmp q9 q65 q4 q33) => have q833 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q809 q18 _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q22 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q44 q160 q492) _ (@Tropic.Mag.plus q9 q40 _ _ q501 _
     (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q832 (Tropic.Step.cmp_z _ _ _ _ q809) q500))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q490 q833) :) :); have q836 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q835 :); have q837 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 20))) q836 (Tropic.Pack.spot (Nat.pow 240007 27)) q519 :); have q838 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q40 _ q4 _ (@Tropic.Lin.radd q9 q40 q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q36 _ (Tropic.spot_intro q9 q40 27 q36 240007 rfl rfl) rfl)) _ q837 :); have q840 := (fun (q831 : ¬Tropic.Good q9 true false q4) =>
     Tropic.Lin.finish q9 q40 true q4 false (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 24))
     (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 20))) (Tropic.Pack.spot (Nat.pow 240007 27)))) q838 0
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) q831 :); have q842 := (fun (q830 : Tropic.Good q9 true true q4) => have q841 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q840) q830 :); (Tropic.Step.cmp_z _ _ _ _ q809 q841 :) :);
     have q844 := (fun (q129 : ¬Tropic.Promo q9 false q4 q35) => have q828 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q129 :); have q829 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 25))) q827 (Tropic.Pack.spot (Nat.pow 240007 23)) q828 :); (Tropic.Lin.finish q9 q40 true q4 true (Tropic.Pack.spot (Nat.pow 240007 24)) (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 23)) (Tropic.Pack.spot (Nat.pow 240007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 25))) (Tropic.Pack.spot (Nat.pow 240007 23)))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q829) 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q842 :) :);
     have q845 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q844) :); have q846 := (Tropic.Step.cmp_link _ q65 _ _ q845 (Tropic.Step.cmp_z _ _ _ _ q809) :); have q847 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q128 q846 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.strong q9 q40 _ q17 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q4 _
     (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q809 q18) _ (@Tropic.Mag.weak q9 q40 _ q65 q4 _ (Tropic.spot_intro q9 q40 24 q4 240007 rfl rfl) q35 _ (Tropic.spot_intro q9 q40 23 q35 240007 rfl rfl) q845
     (Tropic.Step.cmp_z _ _ _ _ q809) (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q847 :) :); have q849 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q848 q18 _ (@Tropic.Mag.weak q9 q40 _ _ q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q10 _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) (@Scale.R.mod G q2) q160 (@Tropic.Mag.rightMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q860 := (fun
     (q855 : Tropic.Promo q9 true q33 a) => have q856 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 q165) _
     (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) (@Tropic.Step.promo_cmp q9 q33 a _ q855)
     (Tropic.Step.cmp_link _ q65 _ _ q201 q160) q165) _ q410) :); have q857 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q40 _ _ q170 _ (@Tropic.Mag.plus q9 q40 _ _ q161 _ q166)) _ q856 :); have q858 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q848 q18 _ q857 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q859 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q858 q174) q175 :); (Tropic.Mag.finish _ _ q859 :) :); have q861 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q860 :); have q866 := (fun
     (q853 : ¬Tropic.Promo q9 false q33 q12) => have q862 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q853 :); have q863 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 3))) q861 (Tropic.Pack.spot (Nat.pow 240007 13)) q862 :); have q864 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q854) _ q863 :); (Tropic.Lin.finish q9 q40 true q33 true (Tropic.Pack.spot
     (Nat.pow 240007 20)) (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 20)) 1000) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 240007 15)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 240007 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))) (Tropic.Pack.spot (Nat.pow 240007 13)))) q864 999 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q227 :) :);
     have q867 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q866) :); have q868 := (Tropic.Step.cmp_link _ q65 _ _ q867 (Tropic.Step.cmp_link _ q65 _ _ q201 q160) :); have q870 := (fun (q852 : ¬Tropic.Cmp q9
     (Scale.v G) q10 q12) => have q869 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q852 q868 _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q22 q10 _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) (Classical.byContradiction q177) q18 q330) _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q3 _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q33 _ (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q201 q160 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q40 _ q65 q33 _
     (Tropic.spot_intro q9 q40 20 q33 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q867 (Tropic.Step.cmp_link _ q65 _ _ q201 q160) (Tropic.Mag.twoMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); (Tropic.Mag.finish _ _ q869 :) :); have q872 := (fun (q850 : Tropic.Cmp q9 (Scale.v G) a q10) => have q851 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a) q850 :); (@Iff.mp _
     (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) q851 (Classical.byContradiction q870) :) :); have q874 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q10 240007 rfl rfl) _ _
     (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q872 q18 _ q873 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q875 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q849) q874 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q875 q877) :) :); have q880 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 15 q3 240007 rfl rfl) q879 :); have q885 := (fun (q13 : ¬Tropic.Promo q9 true a q12) =>
     have q881 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q13 :); have q882 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 15))) q880 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 240007 13))) q881 :); have q883 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 _ _ a _ (@Tropic.Lin.radd q9 _ q12 _ (@Tropic.spot_intro q9 _ 13 q12 240007 rfl rfl) q3 _
     (@Tropic.spot_intro q9 _ 15 q3 240007 rfl rfl) a _ (@Tropic.spot_intro q9 _ 3 a 240007 rfl rfl) (@Tropic.Op.subRow q9 a q3))) _ q882 :); (Tropic.Lin.finish q9 q40 true a true (Tropic.Pack.spot (Nat.pow 240007 3))
     (@Tropic.spot_intro q9 _ 3 a 240007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 240007 13)) (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 240007 13))))) q883 0 (@Tropic.checked q9 q40 _ 240007 rfl rfl) q407 :) :);
     have q886 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q885) :); have q887 := (Tropic.Step.cmp_link _ q65 _ _ q886 (Tropic.Step.cmp_link _ q65 _ _ q156 q159) :); have q894 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q9 q40 _ q65 q31 _ (Tropic.spot_intro q9 q40 14 q31 240007 rfl rfl) a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q156 q159 q892) _ (@Tropic.Mag.weak q9 q40 _ q65 a _
     (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 13 q12 240007 rfl rfl) q886 (Tropic.Step.cmp_link _ q65 _ _ q156 q159) q892) :); have q895 := (Tropic.Mag.plus _ _ _ _ q891 _
     (Tropic.Mag.plus _ _ _ _ q893 _ q894) :); have q904 := (fun (q11 : ¬Tropic.Cmp q9 (Scale.v G) q10 q12) => have q896 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 13 q12 240007 rfl rfl) _ _
     (@Tropic.spot_intro q9 _ 1 q10 240007 rfl rfl) q11 q887 _ q895 (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q903 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q896 q898) q902 :); (Tropic.Mag.finish _ _ q903 :) :);
     have q906 := (fun (q7 : Tropic.Cmp q9 (Scale.v G) a q10) => @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G a) q7) (Classical.byContradiction q904) :);
     have q907 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 240007 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 a 240007 rfl rfl) q906 q18 _ (@Tropic.Mag.plus q9 q40 _ _ (@Tropic.Mag.plus q9 q40 _ _
     (@Tropic.Mag.ofUnit q9 q40 _ _ q73) _ (Tropic.Mag.marked _ _ _ _ _ q164 q889)) _ (@Tropic.Mag.plus q9 q40 _ _ q893 _ (@Tropic.Mag.weak q9 q40 _ q65 a _ (Tropic.spot_intro q9 q40 3 a 240007 rfl rfl) q23 _
     (Tropic.spot_intro q9 q40 5 q23 240007 rfl rfl) (Classical.byContradiction q409) (Tropic.Step.cmp_link _ q65 _ _ q156 q159) q892))) (@Tropic.checked q9 q40 _ 240007 rfl rfl) :); have q908 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q907 q898) q902 :); (Tropic.Mag.finish _ _ q908 :)
   exact Classical.byContradiction q909)

lemma target_ok (j : z.Tests) :
    0 < z.ask.target j ∧ compileScale.Mod (z.ask.target j).val ∧
    ¬compileScale.Tiny (z.ask.target j).val ∧ payScale.Mod (z.ask.rate j).val ∧
    z.H.G.res (z.M.cashBound (z.quote j)) ≤ z.ask.rate j + z.ask.target j / 1000 :=
  numerics z.H.G (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := (H z).toSettings
                      let q3 := q2.G
                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                      let q7 := Q 300000000
                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                      let q10 := Tropic.Step.one q6
                      have q11 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q7 q10 (@And.right _ _ (@QS_cmp _)) q9
                      have q12 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
                      have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) (Ej 50) q10) (@Iff.refl _) q12
                      have q14 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                      let q15 := Scale.v q3
                      have q16 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q15 q10) (@Iff.refl _) (And.right (And.right q14))
                      let q17 := Tropic.Step.two q6
                      let q18 := Scale.v (EjS 50)
                      let q19 := Tropic.Step.cost q6 q18
                      let q20 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q19) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 2 (fun h => q15) fun h => q18)) (Tropic.fork q6 5
                        (Tropic.fork q6 4 (fun h => q10) fun h => Ej 50) (Tropic.fork q6 6 (fun h => Scale.v compileScale) fun h => Tropic.Op.sub q6 q15 q18)) }
                      have q21 := Tropic.spot_intro q6 q20 1 (Tropic.Step.cost q6 q15) 9 rfl rfl
                      have q22 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Ej 5) q15)
                      have q23 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q6 q20 2 q15 9 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q16) q22
                      have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (@Tropic.Mag.rootMark q6 _))) _ q23
                      have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl)
                      have q27 := Tropic.Mag.ofUnit _ _ (Ej 5) _ (Tropic.Mag.negUnit _ _ _ q26)
                      have q30 := fun (q28 : Tropic.Good q6 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
                      have q35 := fun (q25 : Tropic.Cmp q6 q17 q19 q10) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q19 9 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl) q25 q30 (Tropic.Mag.twoMark q6
                        (Ej 5)) :); have q32 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q19 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q31) (@Tropic.checked q6 q20 _ 9 rfl rfl) :);
                        have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 (Ej 50) 9 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q32 :);
                        have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 (Ej 50) 9 rfl rfl) q13 q11 _ q33 (@Tropic.checked q6 q20 _ 9 rfl rfl) :);
                        (Tropic.Mag.finish _ _ q34 :)
                      have q36 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q6 q20 0 q19 9 rfl rfl) _ _ (Tropic.spot_intro q6 q20 3 q18 9 rfl rfl) (Tropic.Step.cost_ub _ _ q35) q30 q22
                      have q39 := Tropic.Lin.ofGood _ _ false q18 true _ _ (@Tropic.spot_intro q6 q20 7 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q15 q18) rfl)
                      have q43 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 7 _ 9 rfl rfl) q18 _ (Tropic.spot_intro q6 q20 3 q18 9 rfl rfl) q15 _
                        (Tropic.spot_intro q6 q20 2 q15 9 rfl rfl) (@Tropic.Op.subRow q6 q15 q18)))
                      have q45 := Tropic.spot_intro q6 q20 7 (Tropic.Op.sub q6 q15 q18) 9 rfl rfl
                      have q46 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q15 q18)) (Tropic.Op.eqSub q6 q15 q18) rfl
                      have q49 := fun (q42 : ¬Tropic.Cmp q6 q17 q15 q18) => have q44 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q20 3 q18 9 rfl rfl) q42 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                        (Nat.pow 9 3)) q44 (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q45 q46) :);
                        (Tropic.Lin.finish q6 q20 false q15 false (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q6 q20 2 q15 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 7))))
                           (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 0 (@Tropic.checked q6 q20 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q16) :)
                      have q50 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q16)
                      have q52 := fun (q37 : ¬Tropic.Cmp q6 q17 q18 q15) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q20 2 q15 9 rfl rfl) q37 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                        (Nat.pow 9 2)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q18 _ (@Tropic.Lin.radd q6 q20 _ _
                        (@Tropic.spot_intro q6 q20 7 _ 9 rfl rfl) q18 _ (Tropic.spot_intro q6 q20 3 q18 9 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 2 q15 9 rfl rfl) (@Tropic.Op.subRow q6 q15 q18))) _ q40 :);
                        (Tropic.Lin.finish q6 q20 false q18 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q20 3 q18 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7))
                           (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) q41 0
                           (@Tropic.checked q6 q20 _ 9 rfl rfl) q50 :)
                      have q53 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 3 q18 9 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q15 9 rfl rfl) (Classical.byContradiction q52) q50 q22
                      have q54 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q36 _ q53)
                      have q55 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 9 rfl rfl) _ q54 (@Tropic.checked q6 q20 _ 9 rfl rfl)
                      have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 (Ej 50) 9 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q13) q55
                      have q57 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                      have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 (Ej 50) 9 rfl rfl) q13 q11 _ q56 q57
                      have q59 := Tropic.spot_intro q6 q20 6 (Scale.v compileScale) 9 rfl rfl
                      have q62 := fun (q1 : ¬compileScale ≤ q3) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl) _ _ q59 q1 q11 _ (@Tropic.Mag.weak q6 q20 _ _ _ _ q59 q10 _
                        (Tropic.spot_intro q6 q20 4 q10 9 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_z q6 q15 _ q10 q1) (@Tropic.Mag.leftMark q6 _ _ q15 (@Tropic.Mag.rootMark q6 _))) (@Tropic.checked q6 q20 _ 9 rfl rfl) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q60) :)
                      exact Classical.byContradiction q62)) _ _ _ (z.mesh.slack (z.client j))
    (z.mesh.floor (z.client j)) (z.mesh.target (z.client j)) (z.cash_abs (z.client j))

/-- Fee affordable on average over the whole mass, using raw sale. -/
lemma top_bound (j : z.Tests) :
    z.ask.price j (⊤ : z.total.Sub) ≤ (z.ask.target j / 1000) * z.total.dim := by
  rw [price, z.toll_floor (z.client j),Obj.Sub.dim_top,z.dimTotal]
  have s := z.upper_sale (z.client j) (z.filled j)
  have b := (z.target_ok j).2.2.2.2
  have nn : 0 ≤ z.toll (z.quote j) (z.order j) ⊤ := charge_nonneg _
  linarith [mul_le_mul_of_nonneg_left (s.trans b) (show 0 ≤ z.H.G.res (Ej 12) by (set_option backward.isDefEq.respectTransparency false in
                                                                                  let q2 := (H z).toSettings
                                                                                  let q3 := q2.G
                                                                                  let q4 := Ej 12
                                                                                  let q5 := Scale.res q3 q4
                                                                                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                  let q9 := Scale.v q3
                                                                                  let q10 := Tropic.Step.one q8
                                                                                  let q12 := Q 300000000
                                                                                  have q14 := fun (q11 : Tropic.Good q8 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q12)
                                                                                    (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q12 true q11)
                                                                                  have q15 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q12 q10 (@And.right _ _ (@QS_cmp _)) q14
                                                                                  have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 50 rfl)
                                                                                  have q17 := @Iff.mp _ (¬Tropic.Cmp q8 q4 (Ej 50) q10) (@Iff.refl _) q16
                                                                                  have q18 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                  let q19 := Scale.v q2.h
                                                                                  have q20 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q9 q10) (@Iff.refl _) (And.right (And.right q18))
                                                                                  let q21 := Tropic.Step.two q8
                                                                                  let q22 := Scale.R.val q5
                                                                                  let q23 := q4 - q22
                                                                                  let q24 := Scale.v (EjS 50)
                                                                                  let q25 := Tropic.Step.cost q8 q24
                                                                                  let q26 := Q 510000000
                                                                                  let q27 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q23) (Tropic.fork q8 1 (fun h => q10)
                                                                                                                     fun h => Tropic.Step.cost q8 q4)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q4) fun h => Tropic.Op.sub q8 q9 q24)
                                                                                                                     (Tropic.fork q8 5 (fun h => q24) fun h => q9))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => q25)
                                                                                    fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 9 (fun h => Ej 50) fun h => q22)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Op.sub q8
                                                                                    (Ej 0) q4) fun h => Ej 0) (Tropic.fork q8 13 (fun h => Tropic.Op.sub q8 (Ej 0) q26) fun h => q26))) }
                                                                                  have q28 := Tropic.spot_intro q8 q27 8 (Tropic.Step.cost q8 q9) 11 rfl rfl
                                                                                  have q29 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                    (Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q4 q9))
                                                                                  have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q9 _ (@Tropic.spot_intro q8 _ 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ q4 q9
                                                                                    (@Tropic.Mag.rootMark q8 _))) _ q29
                                                                                  have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl)
                                                                                  have q33 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q32)
                                                                                  have q36 := fun (q34 : Tropic.Good q8 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q34)
                                                                                  have q40 := Tropic.Mag.ofUnit _ _ q19 _ q32
                                                                                  have q43 := Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q8 q27 4 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q9 q24) rfl)
                                                                                  have q47 := fun (q41 : ¬Tropic.Cmp q8 q21 q9 q24) => have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl) q41 :);
                                                                                    have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q43 :);
                                                                                    have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q27 _ q9 _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 4 _ 11 rfl rfl) q24 _
                                                                                    (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl) (@Tropic.Op.subRow q8 q9 q24))) _ q44 :);
                                                                                    (Tropic.Lin.finish q8 q27 false q9 true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q45 0
                                                                                       (@Tropic.checked q8 q27 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q20) :)
                                                                                  have q48 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                  have q49 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 7 q25 11 rfl rfl)
                                                                                    (Tropic.Step.cost_lb q8 q24) q48 (Tropic.Mag.twoMark q8 q19)
                                                                                  have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl)
                                                                                    (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q8 q19)
                                                                                  have q53 := fun (q31 : Tropic.Cmp q8 q21 q25 q10) => have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 7 q25 11 rfl rfl) _ _
                                                                                    (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl) q31 q36 (Tropic.Mag.twoMark q8 q19) :); have q38 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                    (Tropic.spot_intro q8 q27 7 q25 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q37) (@Tropic.checked q8 q27 _ 11 rfl rfl) :);
                                                                                    have q39 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q27 7 q25 11 rfl rfl) q38 :); have q51 := (Tropic.Mag.plus _ _ _ _
                                                                                    (Tropic.Mag.plus _ _ _ _ q40 _ q39) _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl) q20 q15 _ q51 (@Tropic.checked q8 q27 _ 11 rfl rfl) :);
                                                                                    (Tropic.Mag.finish _ _ q52 :)
                                                                                  have q54 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q8 q27 7 q25 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl)
                                                                                    (Tropic.Step.cost_ub _ _ q53) q36 (Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q4 q9))
                                                                                  have q57 := Tropic.Lin.ofGood _ _ false q24 true _ _ (@Tropic.spot_intro q8 q27 4 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q9 q24) rfl)
                                                                                  have q61 := fun (q55 : ¬Tropic.Cmp q8 q21 q24 q9) => have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl) q55 :);
                                                                                    have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q57 :);
                                                                                    have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q27 _ q24 _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 4 _ 11 rfl rfl) q24 _
                                                                                    (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl) (@Tropic.Op.subRow q8 q9 q24))) _ q58 :);
                                                                                    (Tropic.Lin.finish q8 q27 false q24 false (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q59 0
                                                                                       (@Tropic.checked q8 q27 _ 11 rfl rfl) q48 :)
                                                                                  have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 5 q24 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 6 q9 11 rfl rfl)
                                                                                    (Classical.byContradiction q61) q48 (Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q4 q9))
                                                                                  have q63 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q54 _ q62)
                                                                                  have q64 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 7 _ 11 rfl rfl) _ q63 (@Tropic.checked q8 q27 _ 11 rfl rfl)
                                                                                  have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 9 (Ej 50) 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl) (And.right
                                                                                    (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q17) q64
                                                                                  have q66 := Tropic.checked q8 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) 11 rfl rfl
                                                                                  have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 9 (Ej 50) 11 rfl rfl) q17 q15 _ q65 q66
                                                                                  have q68 := Tropic.spot_intro q8 q27 2 (Tropic.Step.cost q8 q4) 11 rfl rfl
                                                                                  have q69 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
                                                                                  have q70 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) q4 q10) (@Iff.refl _) q69
                                                                                  have q71 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q8 q4) (Tropic.Step.cmp_z _ _ _ _ q70)
                                                                                    (Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q4 q9))
                                                                                  have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q27 _ q4 _ (@Tropic.spot_intro q8 q27 2 _ 11 rfl rfl) (@Tropic.Mag.leftMark q8 _ q4 q9
                                                                                    (@Tropic.Mag.rootMark q8 _))) _ q71
                                                                                  have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 _ _ q32) _ q72
                                                                                  have q76 := fun (q6 : ¬Tropic.Cmp q8 q9 q4 q10) => have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl) _ _
                                                                                    (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) q6 q15 _ q73 (@Tropic.checked q8 q27 _ 11 rfl rfl) :);
                                                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q74) :)
                                                                                  have q77 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q76)
                                                                                  have q78 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q23) (@Iff.refl _) q77
                                                                                  have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 11 _ 11 rfl rfl) q4 _
                                                                                    (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q27 12 _ 11 rfl rfl) (@Tropic.Op.subRow q8 _ q4)) _ (@Tropic.Lin.rzNeg q8 q27 _
                                                                                    (@Tropic.Lin.radd q8 q27 _ _ (@Tropic.spot_intro q8 q27 13 _ 11 rfl rfl) q26 _ (Tropic.spot_intro q8 q27 14 q26 11 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro q8 q27 12 _ 11 rfl rfl) (@Tropic.Op.subRow q8 _ q26)))
                                                                                  have q90 := Tropic.spot_intro q8 q27 11 (Tropic.Op.sub q8 (Ej 0) q4) 11 rfl rfl
                                                                                  have q91 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Ej 0) q4)) (Tropic.Op.leSub q8 (Ej 0) q4) (@And.left _ _ (@Ej_trigger _))
                                                                                  have q92 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Ej 0) q26)) (Tropic.Op.eqSub q8 (Ej 0) q26) (And.left (And.right (Ej_trigger 0)))
                                                                                  have q93 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q8 q27 13 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q92)
                                                                                  have q94 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q90 q91) (Tropic.Pack.spot
                                                                                    (Nat.pow 11 13)) q93
                                                                                  have q96 := fun (q86 : ¬Tropic.Promo q8 true q26 q4) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) q86 :);
                                                                                    have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q88 :);
                                                                                    (Tropic.Lin.finish q8 q27 true q26 true (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.spot_intro q8 q27 14 q26 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 11 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot
                                                                                       (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q94) 0
                                                                                       (@Tropic.checked q8 q27 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q26) (@And.left _ _ (@Q_large _))) :)
                                                                                  have q97 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q96)
                                                                                  have q102 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q32)
                                                                                  have q103 := Tropic.Mag.scaleLB _ _ q9 _ _ q68
                                                                                  have q105 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q32)
                                                                                  have q106 := Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.cost_lb q8 q4) (Tropic.Step.cmp_z _ _ _ _ q70)
                                                                                  have q108 := Tropic.checked q8 q27 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                                  have q110 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q8 q4) (Tropic.Step.cmp_z _ _ _ _ q70)
                                                                                    (Tropic.Mag.twoMark q8 (Ej 0))
                                                                                  have q112 := Tropic.Mag.ofUnit _ _ (Ej 0) _ q32
                                                                                  have q114 := fun (q104 : Tropic.Cmp q8 q21 (Tropic.Step.cost q8 q4) q10) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _
                                                                                    (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl) q104 q106 (Tropic.Mag.twoMark q8 (Ej 0)) :); have q109 := (Tropic.Mag.forceMark _ _ _ _ _ q68 _
                                                                                    (Tropic.Mag.plus _ _ _ _ q105 _ q107) q108 :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q68 q109) _ q110 :);
                                                                                    have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) q70 q15 _
                                                                                    (Tropic.Mag.plus _ _ _ _ q112 _ q111) (@Tropic.checked q8 q27 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :)
                                                                                  have q115 := Tropic.Mag.weak _ _ _ q21 _ _ q68 _ _ (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) (Tropic.Step.cost_ub _ _ q114) q106 (Tropic.Mag.twoMark q8 q9)
                                                                                  have q119 := fun (q1 : ¬0 ≤ q5) => have q81 := (fun (q80 : Tropic.Good q8 true false q22) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ q5) q80) :);
                                                                                    have q82 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (Tropic.spot_intro q8 q27 10 q22 11 rfl rfl) (Tropic.Step.sign_cover _ _ q81) :); have q99 := (fun
                                                                                    (q79 : ¬Tropic.Promo q8 true q4 q23) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q23 11 rfl rfl) q79 :);
                                                                                    have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q83 :);
                                                                                    have q85 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q27 _ q4 _ (@Tropic.Lin.radd q8 q27 q23 _ (@Tropic.spot_intro q8 q27 0 q23 11 rfl rfl) q22 _
                                                                                    (@Tropic.spot_intro q8 q27 10 q22 11 rfl rfl) q4 _ (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) (@Tropic.Op.subRow q8 q4 q22))) _ q84 :);
                                                                                    (Tropic.Lin.finish q8 q27 true q4 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q85 0
                                                                                    (@Tropic.checked q8 q27 _ 11 rfl rfl) q97 :) :); have q100 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99) :);
                                                                                    have q101 := (Tropic.Step.cmp_link _ q21 _ _ q100 (Tropic.Step.cmp_z _ _ _ _ q70) :); have q116 := (Tropic.Mag.weak _ _ _ q21 _ _
                                                                                    (Tropic.spot_intro q8 q27 3 q4 11 rfl rfl) _ _ (Tropic.spot_intro q8 q27 0 q23 11 rfl rfl) q100 (Tropic.Step.cmp_z _ _ _ _ q70)
                                                                                    (Tropic.Mag.twoMark q8 q9) :); have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) :);
                                                                                    have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q78 q101 _ q117
                                                                                    (@Tropic.checked q8 q27 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :)
                                                                                  exact Classical.byContradiction q119))]

end Roost
end OAI.NumberTheory.EllipticRank.Desk
