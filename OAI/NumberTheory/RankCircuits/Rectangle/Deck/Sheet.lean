-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Digits
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Tight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

/-- Double section as `Stage`. -/
@[reducible] def stage₂ (p : HPrime) (x : ℝˢ) : z.Stage :=
  ⟨z.red₂ p (z.v x),⊥,bot_le⟩

@[reducible] def stageFilm (p : HPrime) (x : ℝˢ) : z.Stage :=
  (z.stage₂ p x).sub (z.film x p)

/-- Middle section as `Stage`. -/
@[reducible] def stageY (p : HPrime) (x : ℝˢ) : z.Stage :=
  (z.stageFilm p x).quo ((z.film x p).obj.rollIm z.B)

theorem legal_stage₂ : Legal z.stage₂ := by unfold stage₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Stage.legal_mk J_1) (Plot.app (Plot.app (Plot.app
                                              (Chassis.legal_red₂ z.toChassis J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto (Chassis.w z.toChassis) J_1)) (Plot.app
                                              (Sheets.legal_v z.toSheets J_1) ‹Plot x_1›))) (legal_auto ⊥ J_1)) (plot_proof fun i => (fun [PrismAPI] z p x => bot_le) z (x (ieval r i)) (x_1 i))
theorem legal_stageFilm : Legal z.stageFilm := by unfold stageFilm; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Stage.legal_sub J_1) (Plot.app (Plot.app (legal_stage₂ z J_1) (Plot.app
                                                    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Sheets.legal_film z.toSheets J_1) ‹Plot x_1›) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
theorem legal_stageY : Legal z.stageY := by unfold stageY; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Stage.legal_quo J_1) (Plot.app (Plot.app (legal_stageFilm z J_1) (Plot.app
                                              (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app
  (Plot.app (Sheets.legal_V₂ z.toSheets J_1) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Sheets.legal_film z.toSheets J_1) ‹Plot x_1›) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (legal_auto (Params.B z.toParams) J_1))

lemma stage₂_num (hx : z.Strip x) : (z.stage₂ p x).num ≤ z.master p := by
  exact z.under hx

variable {j : ℕˢ}

lemma fits_stage₂ (hp : z.Has p) (hx : z.Strip x)
    (hi : j ≤ z.countMaster p) (fare : x ≤ₐ[z.G.v] z.fare p j) :
    Fits (z.stage₂ p x) (z.wall (p := p) j 8) z.earth where
  hp := hp
  low := z.sea_wall hi le_rfl
  le := z.wall_earth ..
  cover := le_sup_right
  num := by rw [z.hot_earth hp]; exact z.stage₂_num hx
  den := by
    rw [wall_8]; exact z.clears hp hx hi fare

lemma model_stage₂ (h : z.Digits p j x) :
    Model (z.stage₂ p x) (z.wall (p := p) j 8) z.earth := by
  have hx := h.strip
  apply (z.fits_stage₂ h.hp hx h.bound (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _
                                            let q2 := z.toSettings
                                            let q3 := Scale.v q2.G
                                            let q4 := fare z.toParams p (hnatCast j)
                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                            let q8 := Tropic.Step.two q7
                                            let q9 := x - q4
                                            let q10 := max q9 0
                                            let q11 := Tropic.Step.one q7
                                            let q12 := Tropic.Op.sub q7 q10 q9
                                            let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - x) fun h => q11) (Tropic.fork q7 2 (fun h => q10) fun h => q9))
                                                                               (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) fun h => x) (Tropic.fork q7 6 (fun h => q12)
                                              (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) fun h => Tropic.Step.zero q7))) }
                                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl)
                                              (Tropic.Op.subRow q7 q10 q9)
                                            have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 0 _ 13 rfl rfl) x _ (@Tropic.spot_intro q7 q13 5 x 13 rfl rfl) _ _
                                              (@Tropic.spot_intro q7 q13 4 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ x))
                                            have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q9 _ (@Tropic.spot_intro q7 _ 3 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 13 rfl rfl) x _
                                              (@Tropic.spot_intro q7 _ 5 x 13 rfl rfl) (@Tropic.Op.subRow q7 x _))) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                            have q20 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                            have q21 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                            have q24 := Tropic.spot_intro q7 q13 8 (Tropic.Step.zero q7) 13 rfl rfl
                                            have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q11 (q4 - x)) (@Iff.refl _) (@Digits.approx _ p j x h)
                                            have q43 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 13 2)))))) 13 rfl rfl
                                            have q45 := fun (q1 : ¬AlmostLE q3 x q4) => have q19 := (fun (q18 : ¬Tropic.Cmp q7 q3 q11 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q19) q21 :); have q30 := (fun (q23 : ¬Tropic.Good q7 false false q12) => have q25 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q23 :);
                                              have q26 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (@Tropic.spot_intro q7 q13 7 _ 13 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                                              (Tropic.Lin.ofGood _ _ false q10 true _ _ q24 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q13 _ q10 _
                                              (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 8 _ 13 rfl rfl) q10 _ (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl)
                                              (@Tropic.Op.subRow q7 q10 _))) _ q27 :); (Tropic.Lin.finish q7 q13 false q10 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q28 0 (@Tropic.checked q7 q13 _ 13 rfl rfl) q22 :) :); have q32 := (fun
                                              (q17 : Tropic.Cmp q7 q8 q10 q12) => Tropic.Step.cmp_link _ _ _ _ q17 q22 (Classical.byContradiction q30) :); have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                              (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) q32 :); have q38 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 (q4 - x)) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                              (@Tropic.spot_intro q7 q13 0 _ 13 rfl rfl) q5 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q33 (Tropic.Pack.spot (Nat.pow 13 0)) q34 :);
                                              have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q16) _ q35 :); (Tropic.Lin.finish q7 q13 false q10 true (Tropic.Pack.spot (Nat.pow 13 2))
                                              (@Tropic.spot_intro q7 _ 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                              (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 0)))) q36 0
                                              (@Tropic.checked q7 q13 _ 13 rfl rfl) q22 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q22 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q7 q13 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) (Classical.byContradiction q19) q21 (Tropic.Mag.rootMark q7 q3) :);
                                              have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q7 q13 q3 q8 q10 _ (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 (q4 - x) 13 rfl rfl)
                                              (Classical.byContradiction q38) q22 (@Tropic.Mag.twoMark q7 q3)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 (q4 - x) 13 rfl rfl) _ _
                                              (Tropic.spot_intro q7 q13 1 q11 13 rfl rfl) q40 q39 _ q42 q43 :); (Tropic.Mag.finish _ _ q44 :)
                                            exact Classical.byContradiction q45))).model
  change _ ≤ₐ[_] (((z.red₂ p (z.v x)).dim - (⊥ : z.H.Zone z.w).dim) / z.unit).val
  rw [Chassis.red₂,z.Q.dim_red_pos h.hp, z.dim_strip hx,
    Zone.dim_bot,sub_zero,show 2*z.B = z.G.res (2*z.bar) by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             let q2 := z.toSettings
                                                             let q3 := q2.G
                                                             have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q5 := Params.B z.toParams
                                                             let q6 := 2 * q5
                                                             let q7 := q2.bar
                                                             let q8 := 2 * q7
                                                             let q9 := Scale.res q3 q8
                                                             have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                             let q12 := Tropic.Step.one q11
                                                             have q13 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q7 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                             have q14 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q7 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                             let q15 := Scale.v q3
                                                             let q16 := q7 - Scale.R.val (Scale.res q3 q7)
                                                             let q17 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 2) (Scale.R.val q5)
                                                             let q18 := Scale.R.val q9
                                                             let q19 := Tropic.Op.sub q11 q17 q18
                                                             let q20 := q8 - q18
                                                             let q21 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q12) (Tropic.fork q11 1 (fun h => Scale.v q2.h) fun h =>
                                                                                                 Tropic.Step.cost q11 (Scale.v q2.h))) (Tropic.fork q11 3 (fun h => q15) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 q15) fun h => q7)))
                                                                                                 (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q16) (Tropic.fork q11 7 (fun h => q17) fun h => Scale.R.val q5)) (Tropic.fork q11 10
                                                               (Tropic.fork q11 9 (fun h => q19) fun h => q18) (Tropic.fork q11 11 (fun h => q8) fun h => q20))) }
                                                             have q22 := Tropic.spot_intro q11 q21 2 (Tropic.Step.cost q11 (Scale.v q2.h)) 23 rfl rfl
                                                             have q23 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v q2.r) (Scale.v q2.h)) q15)
                                                             have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
                                                             have q25 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.r) (Scale.v q2.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                             let q26 := Tropic.Step.two q11
                                                             have q27 := Tropic.spot_intro q11 q21 1 (Scale.v q2.h) 23 rfl rfl
                                                             have q28 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v q2.r) (Scale.v q2.h)) q15)
                                                             have q29 := Tropic.Mag.weak _ _ _ q26 _ _ q27 _ _ q22 (Tropic.Step.cost_lb q11 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q25) q28
                                                             have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q22 q24) _ q29
                                                             have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q12 23 rfl rfl))) _ q30
                                                             have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                               (@Settings.on_h q2))) q14 _ q31 (@Tropic.checked q11 q21 _ 23 rfl rfl)
                                                             have q33 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.h) q15 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                             have q34 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q11 q21 3 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 4 _ 23 rfl rfl) (Tropic.Step.cost_lb q11 q15)
                                                               (Tropic.Step.cmp_z _ _ _ _ q33) q28
                                                             have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q21 _ q15 _ (@Tropic.spot_intro q11 q21 4 _ 23 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q15 q23)) _ q34
                                                             have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q21 _ _ (@Tropic.Mag.ofOne q11 q21 _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl))) _ q35
                                                             have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (@Settings.on_h q2))) q14 _ q36 (@Tropic.checked q11 q21 _ 23 rfl rfl)
                                                             have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q11 q21 q17 _ (@Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) 1 2
                                                               (@Tropic.Op.scaleMul q11 _ _ q17 1 2 rfl (@Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.radd q11 q21 q16 _
                                                               (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 _)) 2)
                                                             have q48 := Tropic.Op.scaleMul q11 2 q7 q8 1 2 rfl (Tropic.Op.castRow q11 2)
                                                             have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) _ _ q48
                                                             have q50 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q49)
                                                             have q54 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q55 := @Iff.mp (0 < q7) (¬Tropic.Good q11 true true q7) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q7) q54
                                                             have q57 := fun (q53 : ¬Tropic.Promo q11 true q7 q8) => Tropic.Lin.finish q11 q21 true q7 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (@Tropic.Lin.plus q11 q21 _ q7 _ (@Tropic.Lin.ofZero q11 q21 _ q7 _ q49) _ (@Tropic.Lin.ofNotPromo q11 q21 q7 _ q8 _
                                                               (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) q53)) 1 (@Tropic.checked q11 q21 _ 23 rfl rfl) q55
                                                             have q58 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
                                                             have q60 := fun (q47 : ¬Tropic.Cmp q11 q26 q8 q7) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q47 :);
                                                               have q52 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q51 2 :);
                                                               (Tropic.Lin.finish q11 q21 true q8 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 5))) 2)) (Tropic.Lin.plus _ _ _ _ _ q50 _ q52) 0 (@Tropic.checked q11 q21 _ 23 rfl rfl) q58 :)
                                                             have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                                             have q62 := Tropic.Step.cmp_link _ q26 _ _ q61 (Tropic.Step.cmp_z _ _ _ _ q13)
                                                             have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (Classical.byContradiction q60) q62
                                                               (Tropic.Mag.twoMark q11 q15)
                                                             have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 q20 _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) q18 _
                                                               (@Tropic.spot_intro q11 q21 10 q18 23 rfl rfl) q8 _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) (@Tropic.Op.subRow q11 q8 q18)))
                                                             have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.radd q11 q21 q16 _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _
                                                               (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 _)) 2) _ q70
                                                             have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q21 _ (@Tropic.Lin.rscale q11 q21 q17 _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _
                                                               (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ _ q17 1 2 rfl (Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.radd q11 q21 q19 _
                                                               (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) q18 _ (@Tropic.spot_intro q11 q21 10 q18 23 rfl rfl) q17 _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl)
                                                               (@Tropic.Op.subRow q11 q17 q18))) _ q71
                                                             let q84 := Scale.R.val q6
                                                             have q118 := fun (q1 : ¬q6 = q9) => have q81 := (fun (q79 : Tropic.Good q11 false false q19) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) (@Iff.mpr _ _
                                                               (@Tropic.Op.eqSub q11 q17 q18) q79)) :); have q85 := (fun (q83 : q84 = q18) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) q83) :); have q86 := (Tropic.Op.impApp _ _
                                                               (@Scale.R.gap q3 q6 q9) (Iff.mpr (@Iff.refl _) q85) :); have q88 := (fun (q82 : ¬Tropic.Cmp q11 q15 q12 q19) => @Iff.mp _ (¬¬Grow q15 1 (q84 - q18)) (@Iff.refl _) q86
                                                               (@Iff.mpr _ _ (@Iff.refl _) q82) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl)
                                                               (Classical.byContradiction q88) q14 (Tropic.Mag.rootMark q11 q15) :); have q102 := (fun (q42 : Tropic.Promo q11 true q7 q17) => have q44 := (Tropic.Step.cmp_link _ q26 _ _
                                                               (Tropic.Step.promo_cmp _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q13) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) (@Scale.R.mod q3 q6) q44 (Tropic.Mag.rootMark q11 q15) :); have q46 := (Tropic.Mag.weak _ _ _ q26 _ _
                                                               (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                               (Tropic.Mag.twoMark q11 q15) :); have q64 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q46 _ q63) :); have q66 := (fun (q43 : ¬Tropic.Cmp q11 q15 q8 q12) =>
                                                               have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) q43 q14 _ q64
                                                               (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) (Classical.byContradiction q66) :);
                                                               have q68 := (@Iff.mp _ (¬Tropic.Cmp q11 q15 q12 q20) (@Iff.refl _) q67 :); have q76 := (fun (q74 : ¬Tropic.Cmp q11 q15 q7 q12) => Tropic.Mag.finish _ _
                                                               (@Tropic.Mag.forceOut q11 q21 q15 q15 q12 _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q74 q14 _
                                                               (@Tropic.Mag.plus q11 q21 q15 _ q45 _ q46) (@Tropic.checked q11 q21 _ 23 rfl rfl)) :); have q77 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7)
                                                               (Classical.byContradiction q76) :); have q78 := (@Iff.mp _ (¬Tropic.Cmp q11 q15 q12 q16) (@Iff.refl _) q77 :); have q92 := (fun (q73 : Tropic.Cmp q11 q26 q19 q16) =>
                                                               have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q73 q81 (Tropic.Mag.twoMark q11 q15) :);
                                                               have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q78
                                                               (Tropic.Step.cmp_link _ _ _ _ q73 q81) _ (Tropic.Mag.plus _ _ _ _ q89 _ q90) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :);
                                                               have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q92 :); have q94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 6))) q93 2 :); have q99 := (fun (q69 : ¬Tropic.Cmp q11 q26 q19 q20) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                               (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) q69 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot (Nat.pow 23 12)) q95 :);
                                                               have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q72) _ q96 :); (Tropic.Lin.finish q11 q21 false q19 false (Tropic.Pack.spot (Nat.pow 23 9))
                                                               (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1)
                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                                                               (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))))) (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2) (Tropic.Pack.spot (Nat.pow 23 12)))) q97 0 (@Tropic.checked q11 q21 _ 23 rfl rfl) q81 :) :);
                                                               have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q81 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q68 q100 _ (@Tropic.Mag.plus q11 q21 q15 _ q89 _
                                                               (@Tropic.Mag.weak q11 q21 q15 q26 q19 _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) q20 _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) (Classical.byContradiction q99) q81
                                                               (Tropic.Mag.twoMark q11 q15))) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) q102 :); have q109 := (fun (q40 : ¬Tropic.Promo q11 true q7 q16) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q40 :); have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q104 2 :);
                                                               have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q103 _ q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.ofZero _ _ true q7 _ q41) _ q106 :); (Tropic.Lin.finish q11 q21 true q7 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 23 8)) 2))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 6))) 2))) q107 1 (@Tropic.checked q11 q21 _ 23 rfl rfl) q55 :) :); have q110 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q109) :);
                                                               have q111 := (Tropic.Step.cmp_link _ q26 _ _ q110 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q113 := (fun (q39 : ¬Tropic.Cmp q11 q15 q12 q16) =>
                                                               have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q39 q111 _
                                                               (@Tropic.Mag.plus q11 q21 q15 _ (@Tropic.Mag.strong q11 q21 q15 _ q12 _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q13 q14) _
                                                               (@Tropic.Mag.weak q11 q21 q15 q26 q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q16 _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q110 (Tropic.Step.cmp_z _ _ _ _ q13)
                                                               (Tropic.Mag.twoMark q11 q15))) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :) :); have q115 := (fun (q38 : Tropic.Cmp q11 q15 q7 q12) => @Iff.mp _
                                                               (¬Tropic.Cmp q11 q15 q12 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) q38) (Classical.byContradiction q113) :);
                                                               have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q115 q14 _
                                                               (@Tropic.Mag.weak q11 q21 _ _ q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q12 _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                               (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23))) (@Tropic.checked q11 q21 _ 23 rfl rfl) :);
                                                               have q117 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q37) q116 :); (Tropic.Mag.finish _ _ q117 :)
                                                             exact Classical.byContradiction q118),
    mul_left_comm _ z.unit, mul_div_cancel_left₀ _ z.unit_pos.ne',
    ← Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 _
                         let q2 := z.toSettings
                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q4 := q2.bar
                         let q5 := 2 * q4
                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                         have q8 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q4 (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                         have q9 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q4 (Tropic.Step.one q7) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                         have q10 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 2 q4 7 rfl rfl
                         have q11 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 0 (Tropic.Step.one q7) 7 rfl rfl
                         have q12 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                         have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                         have q14 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8) q13
                         let q16 := Tropic.Step.two q7
                         have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 _ q5 _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) q4 _ q10 1 2 (@Tropic.Op.scaleMul q7 _ q4 q5 1 2 rfl (@Tropic.Op.castRow q7 2)))
                         have q22 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 1 q5 7 rfl rfl
                         have q24 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                         have q26 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                         have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                         have q29 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 3 (Scale.v q2.h) 7 rfl rfl
                         have q30 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 4 (Tropic.Step.cost q7 (Scale.v q2.h)) 7 rfl rfl
                         have q31 := Tropic.Mag.weak _ _ _ q16 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q28) q24
                         have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q12)) _ q31
                         have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q32
                         have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q9 _ q33 (@Tropic.checked q7 _ _ 7 rfl rfl)
                         have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                         have q36 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 5 (Scale.v q2.G) 7 rfl rfl
                         have q37 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                           Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 6 (Tropic.Step.cost q7 (Scale.v q2.G)) 7 rfl rfl
                         have q38 := Tropic.Mag.weak _ _ _ q16 _ _ q36 _ _ q37 (Tropic.Step.cost_lb q7 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q35) q24
                         have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ q38
                         have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q39
                         have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q9 _ q40 (@Tropic.checked q7 _ _ 7 rfl rfl)
                         have q43 := fun (q1 : ¬Scale.Mod q2.G q5) => have q21 := (fun (q15 : ¬Tropic.Cmp q7 q16 q5 q4) => have q18 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                           (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q15) 2 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q17) _ q18 :); (Tropic.Lin.finish _ _ _ _ true _
                           (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) _ q19 0 (@Tropic.checked q7 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q7 _ q5 _ q1) :) :); have q23 := (Tropic.Step.cmp_z q7 (Scale.v q2.G) q5 (Tropic.Step.one q7) q1 :);
                           have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q10 (Classical.byContradiction q21) q23 q24 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q22 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q14 _ q25) q26 :);
                           have q42 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q34) q41 :); (Tropic.Mag.finish _ _ q42 :)
                         exact Classical.byContradiction q43)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1 _
                                                                    let q2 := z.toSettings
                                                                    let q3 := q2.G
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := q2.bar
                                                                    let q7 := Tropic.Step.one q5
                                                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                    have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q6 q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                    have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 2 q6 7 rfl rfl
                                                                    have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 0 q7 7 rfl rfl
                                                                    have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3) (Scale.v q2.r)) (Scale.v q2.h))
                                                                    have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                                    have q14 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8) q13
                                                                    let q16 := Tropic.Step.two q5
                                                                    have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 7 (Tropic.Op.sub q5 x q6) 7 rfl rfl
                                                                    have q18 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 x q6)) (Tropic.Op.leSub q5 x q6) (@And.right _ _ hx)
                                                                    have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 1 x 7 rfl rfl
                                                                    have q27 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3) (Scale.v q2.r)) (Scale.v q2.h))
                                                                    have q29 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6) fun h =>
                                                                                                       Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6
                                                                      (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                    have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                    have q32 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 3 (Scale.v q2.h) 7 rfl rfl
                                                                    have q33 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 4 (Tropic.Step.cost q5 (Scale.v q2.h)) 7 rfl rfl
                                                                    have q34 := Tropic.Mag.weak _ _ _ q16 _ _ q32 _ _ q33 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q31) q27
                                                                    have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q12)) _ q34
                                                                    have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q11)) _ q35
                                                                    have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q9 _ q36
                                                                      (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                    have q38 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q3) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                    have q39 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 5 (Scale.v q3) 7 rfl rfl
                                                                    have q40 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6)
                                                                                                          fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3)
                                                                      (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => Tropic.Op.sub q5 x q6)) }) 6 (Tropic.Step.cost q5 (Scale.v q3)) 7 rfl rfl
                                                                    have q41 := Tropic.Mag.weak _ _ _ q16 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q5 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q38) q27
                                                                    have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _
                                                                      (Tropic.Mag.leftMark _ _ _ _ q12))) _ q41
                                                                    have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q11)) _ q42
                                                                    have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q9 _ q43
                                                                      (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                    have q46 := fun (q1 : ¬Scale.Mod q3 x) => have q23 := (fun (q21 : Tropic.Good q5 true true x) => have q22 := (Tropic.Step.sign_zero q5 x (@And.left _ _ hx) q21 :);
                                                                      (Tropic.Step.cmp_z q5 (Scale.v q3) x q7 q1 q22 :) :); have q25 := (fun (q15 : ¬Tropic.Cmp q5 q16 x q6) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7)))
                                                                      (Tropic.Lin.ofGood _ _ _ x _ _ _ q17 q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ x _ (@Tropic.Lin.radd q5 _ _ _
                                                                      (@Tropic.spot_intro q5 _ 7 _ 7 rfl rfl) q6 _ q10 x _ (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl) (@Tropic.Op.subRow q5 x q6))) _ q19 :); (Tropic.Lin.finish q5
                                                                      ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3))
                                                                      fun h => Tropic.Op.sub q5 x q6)) }) true x true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))))) q20 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q23 :) :);
                                                                      have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q10 (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 (Scale.v q3) x q7 q1) q27 :);
                                                                      have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q26 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q14 _ q28) q29 :); have q45 := (Tropic.Mag.joinOut _ _ _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q30 q37) q44 :); (Tropic.Mag.finish _ _ q45 :)
                                                                    exact Classical.byContradiction q46))]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := q3.G
   let q5 := Scale.v q4
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q7 := vol q2 (p := p) (wall q2 j (OfNat.ofNat (nat_lit 8))) (earth q2)
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q9 := q3.bar
   let q10 := 2 * q9
   let q11 := q10 * x
   let q12 := Scale.R.val (Scale.res q4 q11)
   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
   let q16 := Tropic.Step.one q15
   have q17 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v q3.u) q9 q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
   let q18 := Scale.v q3.r
   have q19 := Tropic.Step.cmp_link q15 q18 q9 q16 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
   let q20 := Tropic.Mag.join q15 (Tropic.Mag.join q15 q5 q18) (Scale.v q3.h)
   let q21 := q11 - q12
   let q22 := q7 - q12
   let q23 := max q22 0
   let q24 := Tropic.Op.sub q15 q23 (Tropic.Step.zero q15)
   let q25 := q7 - q11
   let q26 : (Tropic.Basis q15) := { base := 21, env := Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q21) fun h => q16) (Tropic.fork q15 2 (fun h => q23) fun h => q24)) (Tropic.fork q15 5
                                       (Tropic.fork q15 4 (fun h => q10) fun h => q9) (Tropic.fork q15 6 (fun h => Tropic.Op.sub q15 x q9) (Tropic.fork q15 7 (fun h => x) fun h => q22)))) (Tropic.fork q15 13 (Tropic.fork q15 10
     (Tropic.fork q15 9 (fun h => q12) fun h => q7) (Tropic.fork q15 11 (fun h => Tropic.Op.sub q15 q23 q22) (Tropic.fork q15 12 (fun h => Tropic.Step.zero q15) fun h => q25))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q11) fun h =>
     Scale.v q3.h) (Tropic.fork q15 16 (fun h => Tropic.Step.cost q15 (Scale.v q3.h)) (Tropic.fork q15 17 (fun h => q5) fun h => Tropic.Step.cost q15 q5)))) }
   have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl)
   have q28 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q27)
   let q30 := Tropic.Step.two q15
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 q22 _ (@Tropic.spot_intro q15 q26 8 q22 21 rfl rfl) q12 _ (@Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) q7 _
     (@Tropic.spot_intro q15 q26 10 q7 21 rfl rfl) (@Tropic.Op.subRow q15 q7 q12))) _ (@Tropic.Lin.radd q15 q26 _ _ (@Tropic.spot_intro q15 q26 11 _ 21 rfl rfl) q22 _ (@Tropic.spot_intro q15 q26 8 q22 21 rfl rfl) q23 _
     (@Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (@Tropic.Op.subRow q15 q23 q22))
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 10 q7 21 rfl rfl) (Tropic.Op.subRow q15 q7 q11)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 q24 _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) _ _ (@Tropic.spot_intro q15 q26 12 _ 21 rfl rfl) q23 _
     (@Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (@Tropic.Op.subRow q15 q23 _))) _ q32
   have q34 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
   have q35 := Tropic.spot_intro q15 q26 12 (Tropic.Step.zero q15) 21 rfl rfl
   have q36 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q15))
   have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q26 8 q22 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 10 q7 21 rfl rfl) (Tropic.Op.subRow q15 q7 q12)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 _ _ (@Tropic.spot_intro q15 q26 11 _ 21 rfl rfl) q22 _ (Tropic.spot_intro q15 q26 8 q22 21 rfl rfl) q23 _
     (@Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (@Tropic.Op.subRow q15 q23 q22))) _ (@Tropic.Lin.rzNeg q15 q26 _ q32)
   have q42 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
   have q50 := Tropic.Lin.ofZero _ _ false q23 _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 q24 _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) _ _ q35 q23 _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl)
     (@Tropic.Op.subRow q15 q23 _)))
   have q51 := Tropic.Lin.ofGood _ _ false q23 false _ _ q35 rfl
   have q75 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q15 q26 11 _ 21 rfl rfl) (Tropic.Op.maxX q15 q22 (Tropic.Step.zero q15))
   have q81 := Tropic.Op.scaleMul q15 2 q9 q10 1 2 rfl (Tropic.Op.castRow q15 2)
   have q82 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q15 q26 4 q10 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) _ _ q81
   have q85 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q86 := @Iff.mp (0 < q9) (¬Tropic.Good q15 true true q9) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q9) q85
   have q88 := fun (q80 : ¬Tropic.Promo q15 true q9 q10) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q26 4 q10 21 rfl rfl) q80 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q82)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q83 :); (Tropic.Lin.finish q15 q26 true q9 true (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.spot (Nat.pow 21 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 21 4)))) q84 1 (@Tropic.checked q15 q26 _ 21 rfl rfl) q86 :)
   have q90 := fun (q79 : ¬Tropic.Good q15 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q88) (Tropic.Step.sign_cover _ _ q79)
   have q91 := Tropic.Step.prod_sign q15 q10 x q11 rfl false false (Classical.byContradiction q90) (@And.left _ _ hx)
   have q112 := Tropic.Lin.ofGood _ _ _ q12 false _ _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) q91
   have q151 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 q20 _ _ (@Tropic.Mag.rootMark q15 q20))
   have q152 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17) q151
   have q154 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q88)
   have q158 := Tropic.checked q15 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 21 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) 1))) 21 rfl rfl
   have q160 := fun (q153 : ¬Tropic.Cmp q15 q30 q10 q9) => have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) q153 :); have q156 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5))) q155 2 :); have q157 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q26 _ q10 _ (@Tropic.Lin.rzNeg q15 q26 _ q82)) _ q156 :);
     (Tropic.Lin.finish q15 q26 true q10 true (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q15 q26 4 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) 2)) q157 0 q158 q154 :)
   have q161 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
   have q162 := Tropic.Step.cmp_link _ q30 _ _ q161 (Tropic.Step.cmp_z _ _ _ _ q17)
   have q163 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q26 4 q10 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) (Classical.byContradiction q160) q162 (Tropic.Mag.twoMark q15 q20)
   have q166 := Tropic.spot_intro q15 q26 6 (Tropic.Op.sub q15 x q9) 21 rfl rfl
   have q167 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 x q9)) (Tropic.Op.leSub q15 x q9) (@And.right _ _ hx)
   have q182 := @Iff.mp _ (¬Tropic.Cmp q15 q18 (Scale.v q3.h) q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
   have q183 := Tropic.Mag.weak _ _ _ q30 _ _ (@Tropic.spot_intro q15 q26 15 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q15 q26 16 _ 21 rfl rfl) (@Tropic.Step.cost_lb q15 _) (Tropic.Step.cmp_z _ _ _ _ q182) (Tropic.Mag.twoMark q15 q20)
   have q184 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 q26 q20 _ _ (@Tropic.spot_intro q15 q26 16 _ 21 rfl rfl) (@Tropic.Mag.rightMark q15 q20 _ _ (@Tropic.Mag.rootMark q15 q20))) _ q183
   have q185 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q27) _ q184
   have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) _ _ (@Tropic.spot_intro q15 q26 15 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q19 _ q185
     (@Tropic.checked q15 q26 _ 21 rfl rfl)
   have q187 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 q20 _ _ (@Tropic.Mag.rootMark q15 q20))
   have q188 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q26 18 _ 21 rfl rfl) q187
   have q189 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v q3.h) q5 q16) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q190 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q15 q26 17 q5 21 rfl rfl) _ _ (@Tropic.spot_intro q15 q26 18 _ 21 rfl rfl) (Tropic.Step.cost_lb q15 q5) (Tropic.Step.cmp_z _ _ _ _ q189) (Tropic.Mag.twoMark q15 q20)
   have q191 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q27) _ (Tropic.Mag.plus _ _ _ _ q188 _ q190)
   have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 17 q5 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q19 _ q191
     (@Tropic.checked q15 q26 _ 21 rfl rfl)
   have q198 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 q24 _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) _ _ q35 q23 _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (@Tropic.Op.subRow q15 q23 _))) _
     (@Tropic.Lin.rzPlus q15 q26 _ q32 _ (@Tropic.Lin.radd q15 q26 q21 _ (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) q12 _ (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) q11 _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl)
     (@Tropic.Op.subRow q15 q11 q12)))
   have q199 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q198)
   have q200 := Tropic.Lin.plus _ _ _ _ _ q199 (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q35 q36)
   have q209 := Tropic.checked q15 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))) 21 rfl rfl
   have q211 := fun (q1 : ¬AlmostLE q5 q7 q12) => have q55 := (fun (q54 : ¬Tropic.Cmp q15 q5 q16 q23) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q19 :);
     have q58 := (fun (q49 : Tropic.Good q15 false false q24) => have q52 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) q49 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) q51
     (Tropic.Pack.spot (Nat.pow 21 3)) q52 :); (Tropic.Lin.finish q15 q26 false q23 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 3))))
     (Tropic.Lin.plus _ _ _ _ _ q50 _ q53) 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q56 :) :); have q67 := (fun (q62 : ¬Tropic.Cmp q15 q30 q23 q24) => have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Lin.ofGood _ _ false q23 true _ _ q35 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q26 _ q23 _ (@Tropic.Lin.radd q15 q26 q24 _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) _ _ q35 q23 _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl)
     (@Tropic.Op.subRow q15 q23 _))) _ q64 :); (Tropic.Lin.finish q15 q26 false q23 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))))) q65 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q56 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl)
     (Classical.byContradiction q67) q56 (Tropic.Mag.twoMark q15 q5) :); have q120 := (fun (q37 : Tropic.Promo q15 false q24 q12) => have q44 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q37) :); have q45 := (fun
     (q43 : Tropic.Promo q15 true q11 q12) => Tropic.Step.promo_sign _ _ _ _ q43 q44 :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ q42
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q46 :); have q59 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q37) q58 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) (@Scale.R.mod q4 _) q59 (Tropic.Mag.rootMark q15 q5) :); have q69 := (Tropic.Mag.weak _ _ _ q30 _ _
     (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q37) q58 (Tropic.Mag.twoMark q15 q5) :); have q101 := (Tropic.Lin.ofGood _ _ true q11 true _ _
     (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) q44 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q101 :); have q108 := (fun (q38 : ¬Tropic.Cmp q15 q5 q11 q16) => have q72 := (fun
     (q48 : Tropic.Promo q15 true q11 q23) => have q61 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48)
     (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q15 q5) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) _ (Tropic.Mag.plus _ _ _ _ q68 _ q69) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) q38 q19 _ q70 (@Tropic.checked q15 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) q72 :); have q93 := (fun (q78 : Tropic.Good q15 true true q11) => Tropic.Step.cmp_z _ _ _ _ q38 (Tropic.Step.sign_zero _ _ q91 q78) :); have q95 := (fun
     (q39 : Tropic.Good q15 false false q25) => have q74 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) (Tropic.Step.of_zero q15 q25 false q39) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 21 11)) q75 (Tropic.Pack.spot (Nat.pow 21 13)) q74 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q73 _ q76 :); (Tropic.Lin.finish q15 q26 true q11 true (Tropic.Pack.spot
     (Nat.pow 21 14)) (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 13)))))
     (Tropic.Lin.plus _ _ _ _ _ q47 _ q77) 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q93 :) :); have q96 := (Tropic.Mag.strong _ _ q5 _ _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) _ _
     (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) q38 q19 :); have q104 := (fun (q97 : ¬Tropic.Promo q15 false q11 q25) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) q97 :);
     have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 11)) q75 (Tropic.Pack.spot (Nat.pow 21 13)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q73 _ q99 :);
     (Tropic.Lin.finish q15 q26 true q11 true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot
     (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot
     (Nat.pow 21 13))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q100) 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q93 :) :); have q105 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104) :);
     have q106 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) q105 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q15 q5) :);
     have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@wall_vol q2 p x j qi1 h)) q95 _
     (Tropic.Mag.plus _ _ _ _ q96 _ q106) (@Tropic.checked q15 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q11) (Classical.byContradiction q108) :);
     have q110 := (@Iff.mp _ (¬Tropic.Cmp q15 q5 q16 q21) (@Iff.refl _) q109 :); have q117 := (fun (q111 : ¬Tropic.Promo q15 true q12 q21) => have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) q111 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q15 q26 _ q12 _ (@Tropic.Lin.radd q15 q26 q21 _ (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) q12 _ (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) q11 _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl)
     (@Tropic.Op.subRow q15 q11 q12))) _ q114 :); (Tropic.Lin.finish q15 q26 true q12 false (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0))))) q115 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q37) :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) q110 (Tropic.Step.cmp_link _ q30 _ _ q118 q59) _ (@Tropic.Mag.plus q15 q26 q5 _ (@Tropic.Mag.plus q15 q26 q5 _
     (@Tropic.Mag.weak q15 q26 q5 q5 q16 _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) q23 _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (Classical.byContradiction q55) q19 (Tropic.Mag.rootMark q15 q5)) _ q68) _
     (@Tropic.Mag.plus q15 q26 q5 _ q69 _ (@Tropic.Mag.weak q15 q26 q5 q30 q12 _ (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) q21 _ (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) q118 q59 (Tropic.Mag.twoMark q15 q5))))
     (@Tropic.checked q15 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q26 9 q12 21 rfl rfl) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 21 12)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q35 q36) (Tropic.Pack.spot (Nat.pow 21 9)) q121 :); have q128 := (fun (q123 : ¬Tropic.Good q15 false false (Tropic.Op.sub q15 q23 q22)) => have q124 := (Tropic.Op.maxComp q15 q22
     (Tropic.Step.zero q15) q123 :); have q125 := (Tropic.Lin.ofGood _ _ false q23 false _ _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) q51
     (Tropic.Pack.spot (Nat.pow 21 3)) q125 :); (Tropic.Lin.finish q15 q26 false q23 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 3))))
     (Tropic.Lin.plus _ _ _ _ _ q50 _ q126) 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q56 :) :); have q129 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q128) :); have q130 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
     (@Tropic.spot_intro q15 q26 11 _ 21 rfl rfl) q129 :); have q135 := (fun (q132 : Tropic.Promo q15 true q24 q25) => have q133 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q132) q58 :);
     have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@wall_vol q2 p x j qi1 h)) q133 _ (@Tropic.Mag.plus q15 q26 q5 _
     (@Tropic.Mag.weak q15 q26 q5 q5 q16 _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) q23 _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (Classical.byContradiction q55) q19 (Tropic.Mag.rootMark q15 q5)) _ (@Tropic.Mag.plus q15 q26 q5 _
     (@Tropic.Mag.weak q15 q26 q5 q30 q24 _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) q25 _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q132) q58 (Tropic.Mag.twoMark q15 q5)) _ q68))
     (@Tropic.checked q15 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q26 13 q25 21 rfl rfl) q135 :); have q145 := (fun
     (q140 : Tropic.Good q15 true true q24) => have q141 := (Tropic.Step.sign_zero _ q24 (Tropic.Op.maxY q15 q22 (Tropic.Step.zero q15)) q140 :); have q142 := (Tropic.Lin.ofGood _ _ false q23 false _ _
     (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) q51 (Tropic.Pack.spot (Nat.pow 21 3)) q142 :); (Tropic.Lin.finish q15 q26 false q23 false (Tropic.Pack.spot
     (Nat.pow 21 2)) (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q143) 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q56 :) :); have q147 := (fun
     (q29 : ¬Tropic.Cmp q15 q30 q24 q11) => have q131 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) q29 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 14))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q130 _ q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q34 _ q122) _ q138 :); (Tropic.Lin.finish q15 q26 true q24 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
     (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))))) q139 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q145 :) :); have q148 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q58 :);
     have q149 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q26 4 q10 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 7 x 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 14 q11 21 rfl rfl) rfl q148 :);
     have q150 := (Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.ofUnit _ _ q20 _ q149) :); have q173 := (fun (q170 : Tropic.Good q15 true true x) => have q171 := (Tropic.Step.sign_zero q15 x (@And.left _ _ hx) q170 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q58 (Tropic.Step.prod_right q15 q10 x q11 rfl q171) :) :); have q175 := (fun (q164 : ¬Tropic.Cmp q15 q30 x q9) => have q165 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) q164 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))
     (Tropic.Lin.ofGood _ _ _ x _ _ _ q166 q167) :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q26 _ x _ (@Tropic.Lin.radd q15 q26 _ _ (@Tropic.spot_intro q15 q26 6 _ 21 rfl rfl) q9 _
     (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) x _ (Tropic.spot_intro q15 q26 7 x 21 rfl rfl) (@Tropic.Op.subRow q15 x q9))) _ q168 :); (Tropic.Lin.finish q15 q26 true x true (Tropic.Pack.spot (Nat.pow 21 7))
     (Tropic.spot_intro q15 q26 7 x 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) q169 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q173 :) :); have q178 := (fun
     (q176 : Tropic.Good q15 false false x) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q58 (Tropic.Step.prod_right q15 q10 x q11 rfl q176) :); have q179 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q15 q26 7 x 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 5 q9 21 rfl rfl) (Classical.byContradiction q175) q178 (Tropic.Mag.twoMark q15 q20) :); have q180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q152 2) _
     (Tropic.Mag.plus _ _ _ _ q163 _ q179) :); have q194 := (fun (q13 : ¬Tropic.Cmp q15 q5 q11 q16) => have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 1 q16 21 rfl rfl) _ _
     (@Tropic.spot_intro q15 _ 14 q11 21 rfl rfl) q13 q19 _ (Tropic.Mag.plus _ _ _ _ q150 _ q180) (@Tropic.checked q15 q26 _ 21 rfl rfl) :); have q193 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q186) q192 :);
     (Tropic.Mag.finish _ _ q193 :) :); have q195 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q11) (Classical.byContradiction q194) :); have q196 := (@Iff.mp _ (¬Tropic.Cmp q15 q5 q16 q21) (@Iff.refl _) q195 :); have q205 := (fun
     (q197 : ¬Tropic.Promo q15 true q24 q21) => have q201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) q197 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13))) q136 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q201 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q130 _ q202 :); (Tropic.Lin.finish q15 q26 true q24 true
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))))) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q200 _ q203) 0 (@Tropic.checked q15 q26 _ 21 rfl rfl) q145 :) :);
     have q206 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205) :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) _ _ (Tropic.spot_intro q15 q26 2 q23 21 rfl rfl)
     (Classical.byContradiction q55) q19 (Tropic.Mag.rootMark q15 q5) :); have q208 := (Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.plus q15 q26 q5 _ (@Tropic.Mag.weak q15 q26 q5 q30 q24 _ (Tropic.spot_intro q15 q26 3 q24 21 rfl rfl) q21 _
     (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) q206 q58 (Tropic.Mag.twoMark q15 q5)) _ q68) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q26 0 q21 21 rfl rfl) _ _
     (Tropic.spot_intro q15 q26 1 q16 21 rfl rfl) q196 (Tropic.Step.cmp_link _ q30 _ _ q206 q58) _ q208 q209 :); (Tropic.Mag.finish _ _ q210 :)
   exact Classical.byContradiction q211)

lemma master_fits₂ (hp : z.Has p) (hx : z.Strip x) :
    Fits (z.stage₂ p x) (z.wall (p := p) (z.countMaster p) 8) z.earth :=
  z.fits_stage₂ hp hx le_rfl (by unfold countMaster; (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 _
                                                      let q2 := z.toParams
                                                      let q3 := q2.toSettings
                                                      let q4 := Scale.v q3.G
                                                      let q5 := wideMaster q2
                                                      let q6 : (Hy ℤ) := hnatCast (step q2 p q5)
                                                      let q7 := fare q2 p q6
                                                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                      let q10 := q3.bar
                                                      let q11 := Tropic.Step.one q9
                                                      have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q10 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                                                      have q13 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q10 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                      let q14 := q10 ^ 2
                                                      let q15 := x - q7
                                                      let q16 := max q15 0
                                                      let q17 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => q14)) (Tropic.fork q9 3
                                                                                         (fun h => q15) (Tropic.fork q9 4 (fun h => hintCast q6 * HPrime.log p / hnatCast q3.n) fun h => x))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h =>
                                                        Tropic.Op.sub q9 q16 q15) (Tropic.fork q9 7 (fun h => q16) fun h => Tropic.Op.sub q9 q14 (hintCast q6 * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 9 (fun h =>
                                                        Tropic.Op.sub q9 x q10) (Tropic.fork q9 10 (fun h => Tropic.Op.sub q9 q16 (Tropic.Step.zero q9)) fun h => Tropic.Step.zero q9))) }
                                                      have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q17 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q14 19 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                                        (Tropic.Step.cmp_z _ _ _ _ q12)
                                                      have q19 := Tropic.Mag.ofUnit _ _ (Scale.v q3.u) _ (Tropic.Mag.negUnit _ _ _ q18)
                                                      let q21 := Tropic.Step.two q9
                                                      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q15 _ (@Tropic.spot_intro q9 q17 3 q15 19 rfl rfl) _ _
                                                        (@Tropic.spot_intro q9 q17 4 _ 19 rfl rfl) x _ (@Tropic.spot_intro q9 q17 5 x 19 rfl rfl) (@Tropic.Op.subRow q9 x _))) _ (@Tropic.Lin.radd q9 q17 _ _
                                                        (@Tropic.spot_intro q9 q17 6 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q9 q17 3 q15 19 rfl rfl) q16 _ (@Tropic.spot_intro q9 q17 7 q16 19 rfl rfl) (@Tropic.Op.subRow q9 q16 q15))
                                                      have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 8 _ 19 rfl rfl) _ _
                                                        (@Tropic.spot_intro q9 q17 4 _ 19 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 2 q14 19 rfl rfl) (@Tropic.Op.subRow q9 q14 _)) _ (@Tropic.Lin.radd q9 q17 _ _
                                                        (@Tropic.spot_intro q9 q17 9 _ 19 rfl rfl) q10 _ (Tropic.spot_intro q9 q17 1 q10 19 rfl rfl) x _ (@Tropic.spot_intro q9 q17 5 x 19 rfl rfl) (@Tropic.Op.subRow q9 x q10)))
                                                      have q25 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 10 _ 19 rfl rfl) _ _
                                                        (@Tropic.spot_intro q9 q17 11 _ 19 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 7 q16 19 rfl rfl) (@Tropic.Op.subRow q9 q16 _)))
                                                      have q26 := Tropic.spot_intro q9 q17 11 (Tropic.Step.zero q9) 19 rfl rfl
                                                      have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
                                                      have q28 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q26 (Tropic.Step.of_zero _ _ false q27)
                                                      have q29 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q9 q17 10 _ 19 rfl rfl) (Tropic.Op.maxY q9 q15 (Tropic.Step.zero q9))
                                                      have q30 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 11)) q28 (Tropic.Pack.spot (Nat.pow 19 10)) q29
                                                      have q32 := fun (q24 : ¬Tropic.Good q9 true false q16) => Tropic.Lin.finish q9 q17 true q16 false (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q17 7 q16 19 rfl rfl)
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q30) 0
                                                        (@Tropic.checked q9 q17 _ 19 rfl rfl) q24
                                                      have q33 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q17 7 q16 19 rfl rfl) (Classical.byContradiction q32)
                                                      have q36 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q26 (Tropic.Step.of_zero _ _ true q27)
                                                      have q57 := @Iff.mp (q5 ≤ q7) (Tropic.Good q9 true true (Tropic.Op.sub q9 q14 (hintCast q6 * HPrime.log p / hnatCast q3.n))) (@Tropic.Op.leSub q9 q14 _) (@And.left _ _ (@And.right _ _
                                                        (@fare_step_trigger q2 p q5)))
                                                      have q58 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q9 q17 8 _ 19 rfl rfl) q57
                                                      have q59 := Tropic.spot_intro q9 q17 9 (Tropic.Op.sub q9 x q10) 19 rfl rfl
                                                      have q60 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 x q10)) (Tropic.Op.leSub q9 x q10) (@And.right _ _ hx)
                                                      have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                                                        (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q59 q60)
                                                      have q65 := fun (q63 : Tropic.Good q9 true true q14) => Tropic.Step.cmp_z _ _ _ _ q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q10 q14 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14))
                                                        (@Tropic.Step.sign_zero q9 q14 (@Tropic.Step.pow_even q9 q10 q14 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)) q63))
                                                      have q70 := fun (q68 : Tropic.Good q9 false false q14) => Tropic.Step.cmp_z _ _ _ _ q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q10 q14 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)) q68)
                                                      have q74 := fun (q1 : ¬AlmostLE q4 x q7) => have q42 := (fun (q41 : ¬Tropic.Cmp q9 q4 q11 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q45 := (fun
                                                        (q40 : Tropic.Good q9 true true q16) => have q43 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q32) q40 :); (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q42) q13 q43 :) :); have q47 := (fun (q35 : ¬Tropic.Cmp q9 q21 q16 (Tropic.Op.sub q9 q16 (Tropic.Step.zero q9))) =>
                                                        have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q17 10 _ 19 rfl rfl) q35 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 19 11))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q16 _
                                                        (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 10 _ 19 rfl rfl) _ _ q26 q16 _ (Tropic.spot_intro q9 q17 7 q16 19 rfl rfl) (@Tropic.Op.subRow q9 q16 _))) _ q38 :);
                                                        (Tropic.Lin.finish q9 q17 true q16 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q17 7 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q39 0 (@Tropic.checked q9 q17 _ 19 rfl rfl) q45 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q42) q13 :); have q51 := (fun (q34 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q16 q15)) => have q49 := (Tropic.Op.maxComp q9 q15
                                                        (Tropic.Step.zero q9) q34 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q48 q49 :) :); have q52 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q51) :);
                                                        have q53 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q9 q17 6 _ 19 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q33
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q23) _ q54 :); have q67 := (fun
                                                        (q20 : ¬Tropic.Cmp q9 q21 q14 q10) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q17 1 q10 19 rfl rfl) q20 :); have q62 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q56 _ q61 :); (Tropic.Lin.finish q9 q17 true q14 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q9 q17 2 q14 19 rfl rfl)
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                        (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q55 _ q62) 0 (@Tropic.checked q9 q17 _ 19 rfl rfl) q65 :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 2 q14 19 rfl rfl) _ _
                                                        (Tropic.spot_intro q9 q17 1 q10 19 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q9 (Scale.v q3.u)) :); have q72 := (Tropic.Mag.plus _ _ _ _
                                                        (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q11 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q71) :);
                                                        have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (@Settings.on_u q3))) q13 _ q72 (@Tropic.checked q9 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :)
                                                      exact Classical.byContradiction q74))

end Boat
end OAI.NumberTheory.RankCircuits.Square
