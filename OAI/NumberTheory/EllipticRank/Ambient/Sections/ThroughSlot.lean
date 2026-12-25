-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.LinePress

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Production.Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)
variable {f g : Flyer z.toScenery} {k l : z.U}

open scoped Classical

/-- No entropy loss for exact radix placement with widths fitting as specified, by fold saving. -/
lemma through [DeskTheory.Laws z.theater.P]
    (px : f.Print (z.item k).sku z.tix) (py : g.Print (z.item l).sku z.tix)
    (pr : z.Curtained) {m : ℕ} (pos : 0 < m) {a : z.Path} {x y : ℝ}
    (xw : f.span a = x) (yw : g.span a = y)
    (xe : ∀ i, i ≠ a → f.span i = 0) (ye : ∀ i, i ≠ a → g.span i = 0)
    (xt : x ≤ z.dial.width) (sq : 10 ≤ z.n * z.fold)
    (head : x ≤ Real.log m / z.n) (tail : y + Real.log m / z.n ≤ z.dial.width + 1/z.n) :
    z.heardEnt (p.duo k l) (p.zip a a (m • 1)) = z.heardEnt (p.duo k l) LinearMap.id := by
  unfold Production.heardEnt
  apply congrArg (· / z.entryUnit)
  refine Eq.trans (Flow.Ctx.ent_inj _ ?_) (Flow.Ctx.ent_inj _ ?_).symm
  · have n := z.stage.n_pos
    change 0 < (z.n : ℝ) at n
    rw [le_div_iff₀' n] at head
    rw [Gate.Dial.width, ← add_div, le_div_iff₀' n, mul_add, mul_div_cancel₀ _ n.ne'] at tail
    rw [Gate.Dial.width, le_div_iff₀' n] at xt
    apply p.hear_recover px py pr _ _ pos (fun i h => ⟨xe i h,ye i h⟩)
    · rw [xw]
      linarith only [head,sq]
    rw [xw,yw, ← le_sub_iff_add_le]
    exact max_le (by linarith only [xt,sq]) (by linarith only [tail,sq])
  · exact z.call_injective _

end Production.Panel

namespace Run
variable (z : Run)

lemma empty_cube_width (x) (a) (ne : a ≠ z.here) :
    (z.cube x).width a = 0 := by
  rcases z.paths a with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [Advert.width_in,Playhouse.cube,Playhouse.card_x']
    exact fun e => ne (congrArg z.stepIn e)
  · by_cases e : j = 0
    · subst j
      rw [Advert.width_there,Playhouse.cube,Playhouse.card_y]
    · exact Advert.width_empty _ e

variable [z.toPlayhouse.OffBook]
lemma masterFits : 2 * z.master ≤ z.widthTape :=
  by (set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q3 := z.toPlayhouse
      let q4 := Playhouse.widthTape q3
      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
      have q7 := Tropic.Op.scaleMul q6 2 (Playhouse.bar q3 ^ 2 :) (2 * Playhouse.master q3) 1 2 rfl (Tropic.Op.castRow q6 2)
      let q8 : (Hy ℝ) := hnatCast StageSize.rolls
      let q9 := Tropic.Op.sub q6 q4 q8
      let q10 := Q 500000000
      let q11 := (Playhouse.high q3).bar
      let q12 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 2 * Playhouse.master q3) fun h => Playhouse.bar q3 ^ 2) (Tropic.fork q6 2 (fun h => Tropic.Op.sub q6
                                         (2 * Playhouse.master q3) q4) fun h => q4)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q8 / 2) fun h => q8) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 (q8 / 2) q4) fun h => q9)))
                                         (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.one q6) fun h => q10) (Tropic.fork q6 10 (fun h => q11) fun h => Tropic.Step.cost q6 (Scale.v StageSize.R)))
        (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v StageSize.R) fun h => Scale.v (Playhouse.high q3).h) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 q11 (Scale.v StageSize.R)) fun h => Tropic.Op.sub q6 q8 q10))) }
      have q13 := Tropic.spot_intro q6 q12 0 (2 * Playhouse.master q3) 25 rfl rfl
      have q14 := Tropic.spot_intro q6 q12 1 (Playhouse.bar q3 ^ 2 :) 25 rfl rfl
      have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q7)
      have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 2 _ 25 rfl rfl) q4 _ (@Tropic.spot_intro q6 q12 3 q4 25 rfl rfl) _ _ q13 (@Tropic.Op.subRow q6 _ q4)))
      have q17 := Tropic.Op.flipMul q6 q8 (Tropic.Op.inv q6 2) (q8 / 2) (Tropic.Op.divRow q6 q8 2)
      have q18 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
      have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q12 4 (q8 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 q8 25 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q17 q18)
      have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q4 25 rfl rfl) (Tropic.Op.subRow q6 q4 q8)
      have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 6 _ 25 rfl rfl) q4 _ (@Tropic.spot_intro q6 q12 3 q4 25 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4
        (q8 / 2) 25 rfl rfl) (@Tropic.Op.subRow q6 _ q4)) 2) _ q20
      have q22 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
      let q24 := Tropic.Step.two q6
      have q25 := Tropic.spot_intro q6 q12 8 (Tropic.Step.one q6) 25 rfl rfl
      have q26 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
      have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 50) (Tropic.Step.one q6)) (@Iff.refl _) q26
      have q28 := Tropic.Step.cmp_link q6 (Scale.v (EjS 50)) (Ej 50) (Tropic.Step.one q6) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27)
      have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Playhouse.high q3).u) q11 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
      have q30 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q12 10 q11 25 rfl rfl) _ _ q14 _ rfl (Tropic.Step.cmp_z _ _ _ _ q29)
      have q31 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Q 400000000) (Scale.v StageSize.R)) _ q30
      have q32 := Tropic.spot_intro q6 q12 11 (Tropic.Step.cost q6 (Scale.v StageSize.R)) 25 rfl rfl
      have q33 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 400000000) (Scale.v StageSize.R))
      have q34 := Tropic.Mag.marked _ _ _ _ _ q32 (Tropic.Mag.rightMark _ _ _ _ q33)
      have q35 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.times _ _ _ _ q34 2)
      have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 _ _ (@Tropic.Mag.ofOne q6 q12 _ q25)) _ q35
      have q37 := Tropic.spot_intro q6 q12 12 (Scale.v StageSize.R) 25 rfl rfl
      have q39 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q11 _) (@And.left _ _ (@Playhouse.facts q3)))
      have q40 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q12 14 _ 25 rfl rfl) q39
      have q43 := And.right (Settings.gaps ((Playhouse.high q3).toSettings))
      have q44 := @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (And.left (And.right q43))
      have q46 := fun (q38 : ¬Tropic.Promo q6 true q11 (Scale.v StageSize.R)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q38) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 25 14))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q11 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 14 _ 25 rfl rfl) _ _ q37 q11 _
        (Tropic.spot_intro q6 q12 10 q11 25 rfl rfl) (@Tropic.Op.subRow q6 q11 _))) _ q41 :); (Tropic.Lin.finish q6 q12 true q11 true (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q6 q12 10 q11 25 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 25 14))))) q42 0 (@Tropic.checked q6 q12 _ 25 rfl rfl) q44 :)
      have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
      have q48 := Tropic.Step.cmp_link _ q24 _ _ q47 (Tropic.Step.cmp_z _ _ _ _ q29)
      have q49 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Q 400000000) (Scale.v StageSize.R))
      have q50 := Tropic.Mag.weak _ _ _ q24 _ _ q37 _ _ q32 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q48 q49
      have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 2) _ (@Tropic.Mag.times q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ q24 q11 _ (Tropic.spot_intro q6 q12 10 q11 25 rfl rfl) _ _ q37 q47 (Tropic.Step.cmp_z _ _ _ _ q29) q49) 2)
      have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ q20) _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 15 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q12 9 q10 25 rfl rfl) q8 _
        (Tropic.spot_intro q6 q12 5 q8 25 rfl rfl) (@Tropic.Op.subRow q6 q8 q10)))
      have q54 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q53)
      have q56 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
      have q57 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q10 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q56)
      have q61 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))) 25 rfl rfl
      have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v StageSize.R) (Scale.v (Playhouse.high q3).h) (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
      have q64 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q12 13 _ 25 rfl rfl) _ _ q25 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.leftMark q6 _ _ _ q33)
      have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q6 q12 13 _ 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q28 _ q64 (@Tropic.checked q6 q12 _ 25 rfl rfl)
      have q67 := fun (q55 : (Tropic.Cmp q6 q24 q10 (Playhouse.bar q3 ^ 2) :)) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 9 q10 25 rfl rfl) _ _ q14 q55 (Tropic.Step.cmp_z _ _ _ _ q57) q49 :);
        have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ q24 q11 _ (Tropic.spot_intro q6 q12 10 q11 25 rfl rfl) _ _ q37 q47 (Tropic.Step.cmp_z _ _ _ _ q29) q49) 2) _ q58 :);
        have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 2) _ q59 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q12 9 q10 25 rfl rfl) q57 q28 _ (Tropic.Mag.plus _ _ _ _ q36 _ q60) q61 :);
        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q65) :)
      have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q67) 2
      have q74 := Tropic.spot_intro q6 q12 15 (Tropic.Op.sub q6 q8 q10) 25 rfl rfl
      have q75 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q8 q10) (@QN_cast _))
      have q84 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))))) 25 rfl rfl
      have q90 := Tropic.spot_intro q6 q12 6 (Tropic.Op.sub q6 (q8 / 2) q4) 25 rfl rfl
      have q91 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (q8 / 2) q4)) (Tropic.Op.leSub q6 (q8 / 2) q4) (@And.left _ _ (@Playhouse.tape q3 qi1))
      have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q90 q91) 2
      have q99 := fun (q1 : ¬2 * Playhouse.master q3 ≤ q4) => have q71 := (fun (q69 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (2 * Playhouse.master q3) q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q4)
        (@Tropic.Step.sign_cover q6 _ q69)) :); have q72 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q12 2 _ 25 rfl rfl) (Classical.byContradiction q71) :); have q80 := (fun (q52 : ¬Tropic.Cmp q6 q24 q10 q9) =>
        have q73 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q12 7 q9 25 rfl rfl) q52 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q73 (Tropic.Pack.spot (Nat.pow 25 15))
        (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q74 q75) :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 2)) q72 _ q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q54 _ q68) _ q77 :);
        (Tropic.Lin.finish q6 q12 true q10 true (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q6 q12 9 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
        (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 25 5))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
        (Nat.pow 25 15))))) q78 0 (@Tropic.checked q6 q12 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q10) (@And.left _ _ (@Q_large _))) :) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 9 q10 25 rfl rfl) _ _
        (Tropic.spot_intro q6 q12 7 q9 25 rfl rfl) (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q57) q49 :); have q87 := (fun (q23 : (Tropic.Cmp q6 q24 q9 (Playhouse.bar q3 ^ 2) :)) =>
        have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.weak q6 q12 _ q24 q9 _ (Tropic.spot_intro q6 q12 7 q9 25 rfl rfl) _ _ q14 q23 (@Tropic.Step.cmp_link q6 q24 q10 q9 (Classical.byContradiction q80)
        (Tropic.Step.cmp_z _ _ _ _ q57)) q49) :); have q83 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q51 _ q82) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _
        (Tropic.spot_intro q6 q12 9 q10 25 rfl rfl) q57 q28 _ q83 q84 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q65) :) :); have q88 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))
        (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q87) 2 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q22) _ q88 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 2))
        (@Tropic.Lin.ofGood q6 q12 _ q9 _ _ _ (@Tropic.spot_intro q6 q12 2 _ 25 rfl rfl) (Classical.byContradiction q71)) _ q92 :); have q97 := (fun (q94 : Tropic.Good q6 true false q9) => have q95 := (Tropic.Step.sign_zero _ _ q94
        (@Iff.mp _ _ (@Tropic.Op.leSub q6 q4 q8) (@And.right _ _ (@Playhouse.tape q3 qi1))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q57) q95 :) :);
        (Tropic.Lin.finish q6 q12 true q9 false (Tropic.Pack.spot (Nat.pow 25 7)) (@Tropic.spot_intro _ _ 7 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
           (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times
           (Tropic.Pack.spot (Nat.pow 25 5)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 25 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) (Tropic.Pack.times (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 25 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) 2))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q93) 0
           (@Tropic.checked q6 q12 _ 25 rfl rfl) q97 :)
      exact Classical.byContradiction q99)

variable [PrismAPI]

/-- Two cube spool inputs. -/
abbrev clips (x y : ℝˢ) : z.Pool z.Double :=
  z.duet (z.cubeKey x) (z.cubeKey y)

set_option maxHeartbeats 4000000 in
/-- Same for two cubes. -/
lemma head_clear {x y} (hx : z.Size x) (hy : z.Size y) {m : ℕˢ} (p : 0 < m)
    (head : x ≤ z.cfg.logSize m)
    (tail : y + z.cfg.logSize m ≤ z.widthTape + 1/z.n) :
    z.heard (z.clips x y) (z.smash z.here (m • 1)) =
      z.heard (z.clips x y) (Knobs.id (K := z.feed.knobs) _) := by
  have s := z.score
  have px := z.cube_print hx
  have py := z.cube_print hy
  have pr := z.curtain
  have xw := z.cube_width x
  have yw := z.cube_width y
  have xe := z.empty_cube_width x
  have ye := z.empty_cube_width y

  have xt := hx.2.trans (show z.master ≤ z.widthTape by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 _
                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q5 := Playhouse.bar z.toPlayhouse ^ 2
                                                         have q6 := Tropic.Op.scaleMul q3 2 q5 (2 * Playhouse.master z.toPlayhouse) 1 2 rfl (Tropic.Op.castRow q3 2)
                                                         have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 (Playhouse.widthTape z.toPlayhouse)) fun h =>
                                                                                              Playhouse.widthTape z.toPlayhouse) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => 2 * Playhouse.master z.toPlayhouse) fun h =>
                                                           Tropic.Op.sub q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse))) }) 3 (2 * Playhouse.master z.toPlayhouse) 13 rfl rfl
                                                         have q8 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 (Playhouse.widthTape z.toPlayhouse)) fun h =>
                                                                                              Playhouse.widthTape z.toPlayhouse) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => 2 * Playhouse.master z.toPlayhouse) fun h =>
                                                           Tropic.Op.sub q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse))) }) 2 q5 13 rfl rfl
                                                         have q9 := Tropic.Op.subRow q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse)
                                                         have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 _ 13 rfl rfl) _ _ q7 q9
                                                         have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q6) _ q10
                                                         have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 _ 13 rfl rfl) q5 _ q8
                                                           (@Tropic.Op.subRow q3 q5 _))
                                                         have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q11)
                                                         have q17 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 (Playhouse.widthTape z.toPlayhouse)) fun h =>
                                                                                               Playhouse.widthTape z.toPlayhouse) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => 2 * Playhouse.master z.toPlayhouse) fun h =>
                                                           Tropic.Op.sub q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse))) }) 0 (Tropic.Op.sub q3 q5 (Playhouse.widthTape z.toPlayhouse)) 13 rfl rfl
                                                         have q19 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 (Playhouse.widthTape z.toPlayhouse)) fun h =>
                                                                                               Playhouse.widthTape z.toPlayhouse) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => 2 * Playhouse.master z.toPlayhouse) fun h =>
                                                           Tropic.Op.sub q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse))) }) 4 (Tropic.Op.sub q3 (2 * Playhouse.master z.toPlayhouse)
                                                           (Playhouse.widthTape z.toPlayhouse)) 13 rfl rfl
                                                         have q20 := Tropic.Op.leSub q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse)
                                                         have q21 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse))) q20 (@masterFits _ qi1)
                                                         have q25 := fun (q23 : Tropic.Good q3 true true q5) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) (@Iff.mp _ _
                                                           (@Tropic.Step.pow_zero_link q3 _ q5 1 rfl) (@Tropic.Step.sign_zero q3 q5 (@Tropic.Step.pow_even q3 _ q5 1 rfl) q23))
                                                         have q27 := fun (q1 : ¬Playhouse.master z.toPlayhouse ≤ Playhouse.widthTape z.toPlayhouse) => have q16 := (fun (q14 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q5
                                                           (Playhouse.widthTape z.toPlayhouse))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 _) (@Tropic.Step.sign_cover q3 _ q14)) :); have q18 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17
                                                           (Classical.byContradiction q16) :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                           (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q21) :);
                                                           (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 (Playhouse.widthTape z.toPlayhouse)) fun h =>
                                                                                      Playhouse.widthTape z.toPlayhouse) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => 2 * Playhouse.master z.toPlayhouse) fun h =>
                                                              Tropic.Op.sub q3 (2 * Playhouse.master z.toPlayhouse) (Playhouse.widthTape z.toPlayhouse))) }) true q5 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                              (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                              (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 13 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                              (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q22) 0 (@Tropic.checked q3 _ _ 13 rfl rfl) q25 :)
                                                         exact Classical.byContradiction q27))
  have sq : 10 ≤ z.n * z.fold := by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 _
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     let q3 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                                     let q4 := Playhouse.fold z.toPlayhouse
                                     let q5 := q3 * q4
                                     have q6 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                     let q9 := Tropic.Step.one q8
                                     have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 300000000) (Q 400000000) q9) (@Iff.refl _) (Q_gap q6)
                                     have q11 := Tropic.Step.cmp_link q8 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                     let q12 := Ej 75
                                     let q13 := Q 510000000
                                     let q14 := Tropic.Op.sub q8 (Ej 0) q12
                                     let q15 := Playhouse.fader z.toPlayhouse
                                     let q16 := q15⁻¹
                                     let q17 := q16 ^ 10
                                     let q18 := Q 1000000000
                                     let q19 : (Tropic.Basis q8) := { base := 93, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q12) fun h => Tropic.Step.cost q8
                                                                        (Ej 55))) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Ej 55) fun h => q13) (Tropic.fork q8 5 (fun h => q14) fun h => Ej 0))) (Tropic.fork q8 9 (Tropic.fork q8 7
                                                                        (fun h => Tropic.Op.sub q8 (Ej 0) q13) (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 q15 q12) fun h => q15)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h =>
                                                                        Tropic.Op.sub q8 q4 q17) fun h => q17) (Tropic.fork q8 12 (fun h => q4) fun h => 10)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h =>
                                       Tropic.Op.sub q8 10 q5) (Tropic.fork q8 15 (fun h => q5) fun h => Tropic.Op.sub q8 q3 q18)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q18) fun h => q3) (Tropic.fork q8 19 (fun h => q16) fun h =>
                                       Tropic.Step.cost q8 q12))) (Tropic.fork q8 23 (Tropic.fork q8 21 (fun h => Q 510000001) (Tropic.fork q8 22 (fun h => Tropic.Step.cost q8 (Q 510000001)) fun h => Q 700000000)) (Tropic.fork q8 25
                                       (Tropic.fork q8 24 (fun h => Tropic.Step.cost q8 (Q 700000000)) fun h => Tropic.Step.cost q8 (Ej 50)) (Tropic.fork q8 26 (fun h => Ej 50) fun h => Tropic.Op.sub q8 (Ej 0) (Ej 50))))) }
                                     have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl)
                                     have q21 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 2 _ 93 rfl rfl) (Tropic.Mag.rootMark q8 (Ej 55))
                                     have q22 := Tropic.Mag.ofUnit q8 q19 (Ej 55) (Tropic.Pack.spot (Nat.pow 93 0)) q20
                                     have q23 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
                                     have q24 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 50) (Ej 55) q9) (@Iff.refl _) q23
                                     let q25 := Tropic.Step.two q8
                                     have q26 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q8 q19 3 (Ej 55) 93 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 2 _ 93 rfl rfl) (Tropic.Step.cost_lb q8 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                       (Tropic.Mag.twoMark q8 (Ej 55))
                                     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q14 _ (@Tropic.spot_intro q8 q19 5 q14 93 rfl rfl) q12 _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) _ _
                                       (@Tropic.spot_intro q8 q19 6 _ 93 rfl rfl) (@Tropic.Op.subRow q8 _ q12))) _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 7 _ 93 rfl rfl) q13 _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) _ _
                                       (@Tropic.spot_intro q8 q19 6 _ 93 rfl rfl) (@Tropic.Op.subRow q8 _ q13))
                                     have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
                                     have q31 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 55) q12 q9) (@Iff.refl _) q30
                                     have q33 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Playhouse.high z.toPlayhouse).sharp) q3 (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                     have q35 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 10 _ 93 rfl rfl) q17 _ (Tropic.spot_intro q8 q19 11 q17 93 rfl rfl) q4 _
                                       (Tropic.spot_intro q8 q19 12 q4 93 rfl rfl) (@Tropic.Op.subRow q8 q4 q17)))
                                     have q37 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather _ qi1)))
                                     have q38 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q4 q17)) (Tropic.Op.eqSub q8 q4 q17) q37
                                     have q39 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q19 10 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q38)
                                     have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 5 q14 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 (Ej 0) 93 rfl rfl) (Tropic.Op.subRow q8
                                       (Ej 0) q12)
                                     have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 7 _ 93 rfl rfl) q13 _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) _ _
                                       (Tropic.spot_intro q8 q19 6 (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q8 _ q13)))
                                     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 8 _ 93 rfl rfl) q12 _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) q15 _
                                       (@Tropic.spot_intro q8 q19 9 q15 93 rfl rfl) (@Tropic.Op.subRow q8 q15 q12))) _ q44
                                     have q48 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q15 q12) (@And.left _ _ (@Playhouse.weather _ qi1)))
                                     have q49 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q19 8 _ 93 rfl rfl) q48
                                     let q51 := Tropic.Step.zero q8
                                     have q53 := fun (q50 : ¬Tropic.Good q8 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q51 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q50)
                                     have q54 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) (Classical.byContradiction q53)
                                     have q55 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Ej 0) q13)) (Tropic.Op.eqSub q8 (Ej 0) q13) (And.left (And.right (Ej_trigger 50)))
                                     have q56 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q19 7 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q55)
                                     have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 4)) q54 (Tropic.Pack.spot (Nat.pow 93 7)) q56
                                     have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 8)) q49 _ q57
                                     let q75 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Q 700000000) q12) (Q 510000001)
                                     have q84 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q75 _ _ (@Tropic.Mag.rootMark q8 q75))
                                     have q85 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 20 _ 93 rfl rfl) q84
                                     have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.rscale q8 q19 _ _ (@Tropic.spot_intro q8 q19 13 _ 93 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) 1 10
                                       (@Tropic.Op.castRow q8 10))) _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 14 _ 93 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 15 q5 93 rfl rfl) _ _
                                       (@Tropic.spot_intro q8 q19 13 _ 93 rfl rfl) (@Tropic.Op.subRow q8 _ q5)))
                                     have q103 := fun (q101 : ¬Tropic.Good q8 true false q3) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q51 q3)
                                       (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q101)
                                     have q114 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 16 _ 93 rfl rfl) q18 _ (Tropic.spot_intro q8 q19 17 q18 93 rfl rfl) q3 _
                                       (Tropic.spot_intro q8 q19 18 q3 93 rfl rfl) (@Tropic.Op.subRow q8 q3 q18)))
                                     have q116 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q3 q18)) (Tropic.Op.eqSub q8 q3 q18) (@And.left _ _ (@And.right _ _ (@Playhouse.facts _)))
                                     have q117 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q19 16 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q116)
                                     have q120 := fun (q113 : ¬Tropic.Cmp q8 q25 q18 q3) => have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 18 q3 93 rfl rfl) q113 :); have q118 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 18))) q115 (Tropic.Pack.spot (Nat.pow 93 16)) q117 :);
                                       (Tropic.Lin.finish q8 q19 true q18 true (Tropic.Pack.spot (Nat.pow 93 17)) (Tropic.spot_intro q8 q19 17 q18 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 93 16)) (Tropic.Pack.spot (Nat.pow 93 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 18)))
                                          (Tropic.Pack.spot (Nat.pow 93 16)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q118) 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q51 q18) (@And.left _ _ (@Q_large _))) :)
                                     have q121 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
                                     have q122 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 700000000) q18 q9) (@Iff.refl _) (Q_gap q121)
                                     have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 17 q18 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 18 q3 93 rfl rfl) (Classical.byContradiction q120) (Tropic.Step.cmp_z _ _ _ _ q122)
                                       (Tropic.Mag.twoMark q8 q75)
                                     have q126 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q15 q12) (@And.left _ _ (@Playhouse.weather _ qi1)))
                                     have q127 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q8 q19 8 _ 93 rfl rfl) q126
                                     have q136 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15)))))
                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 9)) (Tropic.Pack.spot (Nat.pow 93 19))) 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 93 19)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20))) 10))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) 10) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 12))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15)))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 1)) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 93 9)))) 10)))))) 93 rfl rfl
                                     have q138 := Tropic.spot_intro q8 q19 21 (Q 510000001) 93 rfl rfl
                                     have q139 := @Iff.mp _ (¬Tropic.Cmp q8 q12 (Q 510000001) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                                     have q140 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 22 _ 93 rfl rfl) (@Tropic.Mag.rightMark q8 q75 _ _ (@Tropic.Mag.rootMark q8 q75))
                                     have q141 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                                     have q142 := @Iff.mp _ (¬Tropic.Cmp q8 q13 (Q 510000001) q9) (@Iff.refl _) (Q_gap q141)
                                     have q143 := Tropic.Mag.weak _ _ _ q25 _ _ q138 _ _ (@Tropic.spot_intro q8 q19 22 _ 93 rfl rfl) (Tropic.Step.cost_lb q8 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q142) (Tropic.Mag.twoMark q8 q75)
                                     have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q20) _ (Tropic.Mag.plus _ _ _ _ q140 _ q143)
                                     have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) _ _ q138 q139 q11 _ q144 (@Tropic.checked q8 q19 _ 93 rfl rfl)
                                     have q146 := Tropic.spot_intro q8 q19 23 (Q 700000000) 93 rfl rfl
                                     have q147 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q75 _ _ (@Tropic.Mag.rootMark q8 q75))
                                     have q148 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 24 _ 93 rfl rfl) q147
                                     have q149 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
                                     have q150 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 510000001) (Q 700000000) q9) (@Iff.refl _) (Q_gap q149)
                                     have q151 := Tropic.Mag.weak _ _ _ q25 _ _ q146 _ _ (@Tropic.spot_intro q8 q19 24 _ 93 rfl rfl) (Tropic.Step.cost_lb q8 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q150) (Tropic.Mag.twoMark q8 q75)
                                     have q152 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q20) _ (Tropic.Mag.plus _ _ _ _ q148 _ q151)
                                     have q153 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 93 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 24)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 93 23))))))) 93 rfl rfl
                                     have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) _ _ q146 q150 q11 _ q152 q153
                                     have q162 := Tropic.spot_intro q8 q19 7 (Tropic.Op.sub q8 (Ej 0) q13) 93 rfl rfl
                                     have q163 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q162 (Tropic.Step.of_zero _ _ true q55)
                                     have q166 := @Iff.mp _ (Tropic.Good q8 true true q14) (Tropic.Op.leSub q8 (Ej 0) q12) (@And.left _ _ (@Ej_trigger _))
                                     have q167 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q19 5 q14 93 rfl rfl) q166
                                     have q168 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 5))) q167 (Tropic.Pack.spot (Nat.pow 93 7)) (@Tropic.Lin.ofGood q8 q19 _ q13 _ _ _ q162
                                       (Tropic.Step.of_zero _ _ false q55))
                                     have q172 := fun (q165 : ¬Tropic.Promo q8 true q13 q12) => have q169 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) q165 :); have q170 := (Tropic.Lin.plus _ _ _ _ _
                                       (@Tropic.Lin.ofZero q8 q19 _ q13 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) q169 :);
                                       (Tropic.Lin.finish q8 q19 true q13 true (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 5))) (Tropic.Pack.spot (Nat.pow 93 7)))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q168) 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) (@Iff.mp _ _
                                       (Tropic.Op.ltNot q8 q51 q13) (@And.left _ _ (@Q_large _))) :)
                                     have q173 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q172)
                                     have q178 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 25 _ 93 rfl rfl) (Tropic.Mag.rootMark q8 (Ej 50))
                                     have q179 := Tropic.Mag.ofUnit _ _ (Ej 50) _ q20
                                     have q180 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                     have q181 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 50) q9) (@Iff.refl _) q180
                                     have q182 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q8 q19 26 (Ej 50) 93 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 25 _ 93 rfl rfl) (Tropic.Step.cost_lb q8 (Ej 50))
                                       (Tropic.Step.cmp_z _ _ _ _ q181) (Tropic.Mag.twoMark q8 (Ej 50))
                                     have q184 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ q162 q13 _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 (Ej 0) 93 rfl rfl)
                                       (@Tropic.Op.subRow q8 _ q13))) _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 27 _ 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 26 (Ej 50) 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6
                                       (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                     have q185 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q184) (Tropic.Pack.spot (Nat.pow 93 7)) (@Tropic.Lin.ofGood q8 q19 _ q13 _ _ _ q162 (Tropic.Step.of_zero _ _ false q55))
                                     have q187 := Tropic.spot_intro q8 q19 27 (Tropic.Op.sub q8 (Ej 0) (Ej 50)) 93 rfl rfl
                                     have q188 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Ej 0) (Ej 50))) (Tropic.Op.leSub q8 (Ej 0) (Ej 50)) (@And.left _ _ (Ej_trigger 50))
                                     have q191 := fun (q183 : ¬Tropic.Promo q8 true q13 (Ej 50)) => have q186 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 26 (Ej 50) 93 rfl rfl) q183 :);
                                       have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 26))) q186 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q187 q188) :);
                                       (Tropic.Lin.finish q8 q19 true q13 true (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 93 27)) (Tropic.Pack.spot (Nat.pow 93 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.spot (Nat.pow 93 7))) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 93 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27))))) (Tropic.Lin.plus _ _ _ _ _ q185 _ q189) 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) (@Iff.mp _ _
                                       (Tropic.Op.ltNot q8 q51 q13) (@And.left _ _ (@Q_large _))) :)
                                     have q192 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q191)
                                     have q193 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
                                     have q194 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 400000000) q13 q9) (@Iff.refl _) (Q_gap q193)
                                     have q195 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 26 (Ej 50) 93 rfl rfl) q192 (Tropic.Step.cmp_z _ _ _ _ q194) (Tropic.Mag.twoMark q8
                                       (Ej 50))
                                     have q200 := fun (q177 : Tropic.Cmp q8 q25 (Ej 55) q13) => have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 3 (Ej 55) 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) q177
                                       (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q8 (Ej 50)) :); have q197 := (Tropic.Mag.plus _ _ _ _ q182 _ (Tropic.Mag.plus _ _ _ _ q195 _ q196) :); have q198 := (Tropic.Mag.plus _ _ _ _
                                       (Tropic.Mag.plus _ _ _ _ q179 _ q178) _ q197 :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3
                                       (Ej 55) 93 rfl rfl) q24 q11 _ q198 (@Tropic.checked q8 q19 _ 93 rfl rfl) :); (Tropic.Mag.finish _ _ q199 :)
                                     have q201 := Tropic.Mag.strong _ _ (Ej 55) _ _ _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 (Ej 55) 93 rfl rfl) q200 (Tropic.Step.cmp_z _ _ _ _ q194)
                                     have q204 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 93 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4)))))))) 93 rfl rfl
                                     have q206 := fun (q1 : ¬10 ≤ q5) => have q96 := (fun (q94 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 10 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q5) (@Tropic.Step.sign_cover q8 _ q94)) :);
                                       have q97 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q8 q19 14 _ 93 rfl rfl) (Classical.byContradiction q96) :); have q156 := (fun (q32 : ¬Tropic.Good q8 false false q14) =>
                                       have q61 := (fun (q59 : Tropic.Good q8 true false q14) => have q60 := (Tropic.Step.sign_zero _ _ q59 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q12) (@And.left _ _ (@Ej_trigger _))) :); (q32 q60 :) :);
                                       have q63 := (fun (q42 : ¬Tropic.Promo q8 true q14 q15) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 9 q15 93 rfl rfl) q42 :); have q47 := (Tropic.Lin.plus _ _ _ _ _
                                       (Tropic.Lin.ofZero _ _ true q14 _ q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))) q46 :); (Tropic.Lin.finish q8 q19 true q14 false (Tropic.Pack.spot (Nat.pow 93 5))
                                       (Tropic.spot_intro q8 q19 5 q14 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8))
                                       (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot
                                       (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 93 4)) (Tropic.Pack.spot (Nat.pow 93 7))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q58) 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _
                                       (Classical.byContradiction q63) :); have q66 := (fun (q41 : Tropic.Good q8 true true q17) => have q65 := (Iff.mp (Tropic.Step.inv_good q8 q15 q16 rfl false false) (@Iff.mp _ _
                                       (@Tropic.Step.pow_zero_link q8 q16 q17 9 rfl) (@Tropic.Step.sign_zero q8 q17 (@Tropic.Step.pow_even q8 q16 q17 5 rfl) q41)) :); (Tropic.Step.cmp_link _ q25 _ _ q64 q32 q65 :) :); have q68 := (fun
                                       (q34 : ¬Tropic.Promo q8 true q17 q4) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 12 q4 93 rfl rfl) q34 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 93 12))) q36 (Tropic.Pack.spot (Nat.pow 93 10)) q39 :); (Tropic.Lin.finish q8 q19 true q17 true (Tropic.Pack.spot (Nat.pow 93 11))
                                       (Tropic.spot_intro q8 q19 11 q17 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 10)) (Tropic.Pack.spot (Nat.pow 93 11)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.spot (Nat.pow 93 10))))
                                       (Tropic.Lin.plus _ _ _ _ _ q35 _ q40) 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q72 := (fun
                                       (q70 : Tropic.Good q8 false false q17) => Tropic.Step.cmp_link _ q25 _ _ q64 q32 (@Iff.mp _ _ (Tropic.Step.inv_good q8 q15 q16 rfl false false) (@Iff.mp _ _
                                       (@Tropic.Step.pow_zero_link q8 q16 q17 9 rfl) q70)) :); have q73 := (Tropic.Step.prod_nz q8 q3 q4 q5 rfl (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Step.cmp_link _ q25 _ _ q69 q72) :);
                                       have q74 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q19 18 q3 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 12 q4 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 15 q5 93 rfl rfl) rfl q73 :);
                                       have q76 := (Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.negUnit _ _ _ q74) :); have q77 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q19 9 q15 93 rfl rfl) _ _
                                       (Tropic.spot_intro q8 q19 19 q16 93 rfl rfl) rfl (Tropic.Step.cmp_link _ q25 _ _ q64 q32) :); have q78 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q77) 10 :); have q81 := (fun
                                       (q79 : Tropic.Good q8 false false q16) => Tropic.Step.cmp_link _ q25 _ _ q64 q32 (@Iff.mp _ _ (Tropic.Step.inv_good q8 q15 q16 rfl false false) q79) :); have q82 := (Tropic.Mag.ofPow _ _ _ _
                                       (Tropic.spot_intro q8 q19 19 q16 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 11 q17 93 rfl rfl) _ rfl q81 :); have q83 := (Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.negUnit _ _ _ q82) :);
                                       have q86 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.times _ _ _ _ q85 10) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q78) _ q86 :);
                                       have q88 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q8 q19 11 q17 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 12 q4 93 rfl rfl) q69 q72 (Tropic.Mag.twoMark q8 q75) :);
                                       have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q19 q75 _ (@Tropic.Mag.weak q8 q19 q75 q25 q12 _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 20 _ 93 rfl rfl)
                                       (@Tropic.Step.cost_lb q8 q12) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.twoMark q8 q75)) 10) _ q88 :); have q106 := (fun (q104 : ¬Tropic.Good q8 true false q4) => Tropic.Step.promo_sign _ _ _ _
                                       (Classical.byContradiction q68) (Tropic.Step.sign_cover _ _ q104) :); have q107 := (Tropic.Step.prod_sign q8 q3 q4 q5 rfl false false (Classical.byContradiction q103)
                                       (Classical.byContradiction q106) :); have q109 := (fun (q100 : Tropic.Good q8 true true q5) => Tropic.Step.prod_nz q8 q3 q4 q5 rfl (Tropic.Step.cmp_z _ _ _ _ q33)
                                       (Tropic.Step.cmp_link _ q25 _ _ q69 q72) (Tropic.Step.sign_zero _ _ q107 q100) :); have q111 := (fun (q90 : ¬Tropic.Cmp q8 q25 q5 q9) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                       (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) q90 :); have q93 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0))) q92 10 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ q93
                                       (Tropic.Pack.spot (Nat.pow 93 14)) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q91) _ q98 :); (Tropic.Lin.finish q8 q19 true q5 true (Tropic.Pack.spot
                                       (Nat.pow 93 15)) (Tropic.spot_intro q8 q19 15 q5 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 13)) 1)
                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 0)) 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 14)) (Tropic.Pack.spot
                                       (Nat.pow 93 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 13)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0))) 10) (Tropic.Pack.spot
                                       (Nat.pow 93 14)))) q99 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) q109 :) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 15 q5 93 rfl rfl) _ _
                                       (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) (Classical.byContradiction q111) q73 (Tropic.Mag.twoMark q8 q75) :); have q130 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q63) :);
                                       have q132 := (fun (q124 : ¬Tropic.Cmp q8 q25 q15 q12) => have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) q124 :); have q128 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 8))) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q19 _ q15 _
                                       (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 8 _ 93 rfl rfl) q12 _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 9 q15 93 rfl rfl)
                                       (@Tropic.Op.subRow q8 q15 q12))) _ q128 :); (Tropic.Lin.finish q8 q19 true q15 true (Tropic.Pack.spot (Nat.pow 93 9)) (Tropic.spot_intro q8 q19 9 q15 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 8))))) q129 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) q130 :) :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _
                                       (Tropic.spot_intro q8 q19 9 q15 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) (Classical.byContradiction q132) (Tropic.Step.cmp_link _ q25 _ _ q64 q32) (Tropic.Mag.twoMark q8 q75) :);
                                       have q134 := (Tropic.Mag.plus _ _ _ _ q123 _ (Tropic.Mag.times _ _ _ _ q133 10) :); have q135 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q112 _ q134) :);
                                       have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 17 q18 93 rfl rfl) q122 q11 _ (Tropic.Mag.plus _ _ _ _ q87 _ q135) q136 :);
                                       have q155 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q145) q154 :); (Tropic.Mag.finish _ _ q155 :) :); have q158 := (fun (q29 : Tropic.Cmp q8 q25 q12 q14) =>
                                       Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_z _ _ _ _ q31) (Classical.byContradiction q156) :); have q159 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                       (Tropic.spot_intro q8 q19 5 q14 93 rfl rfl) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q28) (Tropic.Pack.spot (Nat.pow 93 5)) q159 :); have q175 := (fun
                                       (q27 : ¬Tropic.Cmp q8 q25 q12 q13) => have q161 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) q27 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 93 4))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 7))) q163 :); (Tropic.Lin.finish q8 q19 true q12 true (Tropic.Pack.spot (Nat.pow 93 1))
                                       (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5))
                                       (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.spot (Nat.pow 93 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 93 7))))) (Tropic.Lin.plus _ _ _ _ _ q160 _ q164) 0 (@Tropic.checked q8 q19 _ 93 rfl rfl) q173 :) :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) _ _
                                       (Tropic.spot_intro q8 q19 4 q13 93 rfl rfl) (Classical.byContradiction q175) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.twoMark q8 (Ej 55)) :); have q202 := (Tropic.Mag.plus _ _ _ _ q26 _
                                       (Tropic.Mag.plus _ _ _ _ q176 _ q201) :); have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q21) _ q202 :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (Tropic.spot_intro q8 q19 0 q9 93 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q12 93 rfl rfl) q31 q11 _ q203 q204 :); (Tropic.Mag.finish _ _ q205 :)
                                     exact Classical.byContradiction q206)
  (suffices q0 : ∀ (P : Production), ∀ (S : Shape (Production.frame P).g), ∀ (F : Production.Panel P S), ∀ {x25 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x25) → ∀ {x27 : ℝ}, (x27 ≤ Real.log
     (Nat.cast x25) / Nat.cast P.dial.n) → ∀ {x29 : ℝ}, (x29 + Real.log (Nat.cast x25) / Nat.cast P.dial.n ≤ Dial.width P.dial + 1 / Nat.cast P.dial.n) → (Score (Theater.P
     (Scenery.theater P.toScenery)) P.K0) → ∀ (capture : Nonempty P.U), (@Flyer.Print P.toScenery (@Flyer.single P.toScenery default x27 0 0) (@Theater.Item.sku (Scenery.theater P.toScenery) (@Program.item P.toProgram
     (@Program.index P.toProgram (@Advert.index._proof_1 (@Sigma.mk ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun ρ => ℝ) (@Sigma.mk
     ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun ρ => ℝ) (@Sigma.mk ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) (⟨⟨PUnit.unit, P⟩, capture⟩)
     (@Flyer.single P.toScenery default x27 0 0)) x27) 0)) (@Flyer.single P.toScenery default x27 0 0) x27 0))) (Scenery.tix P.toScenery)) → (@Flyer.Print P.toScenery (@Flyer.single P.toScenery default x29 0 0) (@Theater.Item.sku
     (Scenery.theater P.toScenery) (@Program.item P.toProgram (@Program.index P.toProgram (@Advert.index._proof_1 (@Sigma.mk ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun ρ => ℝ)
     (@Sigma.mk ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun ρ => ℝ) (@Sigma.mk ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery)
     (⟨⟨PUnit.unit, P⟩, capture⟩) (@Flyer.single P.toScenery default x29 0 0)) x29) 0)) (@Flyer.single P.toScenery default x29 0 0) x29 0))) (Scenery.tix P.toScenery)) → (Scenery.Curtained P.toScenery) → (@Eq ℝ (@Flyer.span P.toScenery
     (@Flyer.single P.toScenery default x27 0 0) (@Sum.inl (Scenery.Pad P.toScenery) (Scenery.Pad P.toScenery) (@OfNat.ofNat (Scenery.Pad P.toScenery) (nat_lit 0) (@Fin.instOfNat P.pad (Performance.instZeroElPad._proof_1 ⟨PUnit.unit, P⟩)
     (nat_lit 0))))) x27) → (@Eq ℝ (@Flyer.span P.toScenery (@Flyer.single P.toScenery default x29 0 0) (@Sum.inl (Scenery.Pad P.toScenery) (Scenery.Pad P.toScenery) (@OfNat.ofNat (Scenery.Pad P.toScenery) (nat_lit 0) (@Fin.instOfNat P.pad
     (Performance.instZeroElPad._proof_1 ⟨PUnit.unit, P⟩) (nat_lit 0))))) x29) → (∀ (a : Scenery.Path P.toScenery), (@Not (@Eq (Scenery.Path P.toScenery) a (@Sum.inl (Scenery.Pad P.toScenery) (Scenery.Pad P.toScenery) (@OfNat.ofNat
     (Scenery.Pad P.toScenery) (nat_lit 0) (@Fin.instOfNat P.pad (Performance.instZeroElPad._proof_1 ⟨PUnit.unit, P⟩) (nat_lit 0)))))) → @Eq ℝ (@Flyer.span P.toScenery
     (@Flyer.single P.toScenery default x27 0 0) a) 0) → (∀ (a : Scenery.Path P.toScenery), (@Not (@Eq (Scenery.Path P.toScenery) a (@Sum.inl (Scenery.Pad P.toScenery) (Scenery.Pad P.toScenery) (@OfNat.ofNat (Scenery.Pad P.toScenery)
     (nat_lit 0) (@Fin.instOfNat P.pad (Performance.instZeroElPad._proof_1 ⟨PUnit.unit, P⟩) (nat_lit 0)))))) → @Eq ℝ (@Flyer.span P.toScenery (@Flyer.single P.toScenery default x29 0 0) a) 0) → (@LE.le ℝ Real.instPreorder.toLE x27
     (Dial.width P.dial)) → (Nat.cast (nat_lit 10) ≤ Nat.cast P.dial.n * Scenery.fold P.toScenery) → @Eq ℝ (@Production.heardEnt P (Shape.prod (Production.Panel.Sock F) (Production.Panel.Sock F)) S (@Bundle.prod ((Production.frame P).g)
     (Production.Panel.Sock F) (Production.Panel.Sock F) ((Production.frame P).C) (@Production.Panel.lot P S F (@Program.index P.toProgram (@Advert.index._proof_1 (@Sigma.mk
     ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun ρ => ℝ) (@Sigma.mk
     ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) (⟨⟨PUnit.unit, P⟩, capture⟩) (@Flyer.single P.toScenery default x27 0 0)) x27) 0)) (@Flyer.single P.toScenery default x27 0 0) x27 0))
     (@Production.Panel.lot P S F (@Program.index P.toProgram (@Advert.index._proof_1 (@Sigma.mk ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun ρ => ℝ) (@Sigma.mk
     ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun ρ => ℝ) (@Sigma.mk ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) (⟨⟨PUnit.unit, P⟩, capture⟩)
     (@Flyer.single P.toScenery default x29 0 0)) x29) 0)) (@Flyer.single P.toScenery default x29 0 0) x29 0))) (@Production.Panel.zip P S F (@Sum.inl (Scenery.Pad P.toScenery) (Scenery.Pad P.toScenery) (@OfNat.ofNat
     (Scenery.Pad P.toScenery) (nat_lit 0) (@Fin.instOfNat P.pad (@smash._proof_1 (@Sigma.mk ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Scenery.Path ρ.1.1.2.toScenery)
     (fun ρ => Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) (@Sigma.mk ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ =>
     Scenery.Path ρ.1.1.2.toScenery) (⟨⟨⟨PUnit.unit, P⟩, S⟩, F⟩) (@Sum.inl (Scenery.Pad P.toScenery) (Scenery.Pad P.toScenery) (@OfNat.ofNat (Scenery.Pad P.toScenery) (nat_lit 0) (@Fin.instOfNat P.pad (Performance.instZeroElPad._proof_1
     ⟨PUnit.unit, P⟩) (nat_lit 0))))) (@HSMul.hSMul ℕ (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) _ x25 (@OfNat.ofNat (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (nat_lit 1) (@One.toOfNat1
     (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (@Matrix.one (P.L × Arch P.K) ℤ (fun (a : P.L × Arch P.K) => fun (b : P.L × Arch P.K) => @instDecidableEqProd P.L (Arch P.K) (fun a b => Classical.propDecidable (a = b)) (fun a b =>
     Classical.propDecidable (a = b)) a b) _ _)))))) (nat_lit 0)))) (@Sum.inl (Scenery.Pad P.toScenery) (Scenery.Pad P.toScenery) (@OfNat.ofNat (Scenery.Pad P.toScenery) (nat_lit 0) (@Fin.instOfNat P.pad (Performance.instZeroElPad._proof_1
     ⟨PUnit.unit, P⟩) (nat_lit 0)))) (@HSMul.hSMul ℕ (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) _ x25 (@OfNat.ofNat (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (nat_lit 1) (@One.toOfNat1
     (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (@Matrix.one (P.L × Arch P.K) ℤ (fun (a : P.L × Arch P.K) => fun (b : P.L × Arch P.K) => @instDecidableEqProd P.L (Arch P.K) (fun a b => Classical.propDecidable (a = b)) (fun a b =>
     Classical.propDecidable (a = b)) a b) _ _)))))) (@Production.heardEnt P (Shape.prod (Production.Panel.Sock F) (Production.Panel.Sock F)) (Shape.prod (Production.Panel.Sock F) (Production.Panel.Sock F)) (@Bundle.prod
     ((Production.frame P).g) (Production.Panel.Sock F) (Production.Panel.Sock F) ((Production.frame P).C) (@Production.Panel.lot P S F (@Program.index P.toProgram (@Advert.index._proof_1 (@Sigma.mk
     ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun ρ => ℝ) (@Sigma.mk
     ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) (⟨⟨PUnit.unit, P⟩, capture⟩) (@Flyer.single P.toScenery default x27 0 0)) x27) 0)) (@Flyer.single P.toScenery default x27 0 0) x27 0))
     (@Production.Panel.lot P S F (@Program.index P.toProgram (@Advert.index._proof_1 (@Sigma.mk ((_ : (ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) × ℝ) (fun ρ => ℝ) (@Sigma.mk
     ((ρ : { ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) × Flyer ρ.1.2.toScenery) (fun ρ => ℝ) (@Sigma.mk ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) (⟨⟨PUnit.unit, P⟩, capture⟩)
     (@Flyer.single P.toScenery default x29 0 0)) x29) 0)) (@Flyer.single P.toScenery default x29 0 0) x29 0))) LinearMap.id) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q15 := Input.shapes (Playhouse.input q5 z.v)
      let q24 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6
      have q25 := thePanel._proof_3 q5 z.v
      have q26 := piPresent q5 z.v
      have q27 := thePanel._proof_6 q5 z.v
      let q39 := fixed ℝ
      let q41 := (cfg z).n
      let q42 : (Hy ℝ) := hnatCast q41
      have q43 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog (hnatCast m)) q42
      let q49 := sceneOf q6
      let q52 := fixed Scenery
      let q58 := Params.logSize (cfg z) m
      let q80 := Playhouse.widthTape q5
      let q81 : (Hy ℝ) := hnatCast (Playhouse.n q5)
      let q82 := 1 / q81
      have q85 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q81
      have q87 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n q5)
      let q103 := Playhouse.Col q5
      let q104 := (Playhouse.high q5).k
      let q105 := NF.Gal q104
      let q106 := (Playhouse.high q5).L
      let q115 := fixed StationField
      let q118 := GermKit.U.standard Type
      let q125 := Playhouse.Adverts q5
      let q126 := Playhouse.cube q5 x
      have q128 := Advert.index._proof_2 q126 x 0 (@Playhouse.opened _ qi2 qi1)
      have q130 := @Playhouse.opened _ qi2 qi1
      let q134 := Playhouse.Tickets q5
      let q135 := Playhouse.cubeKey q5 x
      let q157 := Playhouse.cube q5 y
      let q166 := Playhouse.cubeKey q5 y
      let q173 := Playhouse.here q5
      let q190 := Playhouse.Pod q5
      have q191 := Performance.instZeroElPad._proof_2 (Playhouse.showing q5 View.high)
      let q195 := Playhouse.Path q5
      have q299 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q301 := @instMulHy._proof_1 ℝ Real.instMul q81 (Playhouse.fold q5)
      let q315 : (Input.Reg (feed z)) := Double z
      let q316 := clips z x y
      let q317 := smash z q173 (m • 1)
      let q320 := Input.shapes (feed z)
      have q321 := Input.pairShape._proof_1 (feed z) ((Sock z).val) ((Sock z).val)
      have q332 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
      have q333 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
      have q334 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
      have q342 := @Input.prodOre._proof_2 (feed z) (Sock z) (Sock z) (lot z q135) (lot z q166)
      have q384 := smash._proof_2 z
      have q385 := smash._proof_5 z
      have q386 := smash._proof_6 z
      have q389 := Params.instSMulElFixedNatIntGrid._proof_1 (cfg z) m 1
      have q403 := @heard._proof_1 z q315 q315 q316 (@Knobs.id (Input.knobs (feed z)) q315)
      have q457 := fun (q1 : ShelfModel.Stage) => have q455 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q453 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q452 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
        (String z).val q13) => have q450 := (fun (q16 : Reidx q12.stage) (q17 : ∀ (i : ShelfModel.Sample), q13 (q16.run i) = q13 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q16.run i)) q18 (@Rep.reidx _ q15 _ _ q13 q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q19 :); have q449 := (fun
        (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q16.run (q21.run i))))) (q13 (q16.run (q21.run i)))) (q23 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q16) q21) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active
        (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i))))
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) q24 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active
        (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.solo)))) q25) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6)
        (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12)
        (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q27) q22) => have q447 := (fun
        (q28 : Reidx q21.stage) (q29 : ∀ (i : ShelfModel.Sample), q22 (q28.run i) = q22 (q28.run i)) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q28.stage)
        (@Transfer.tr_std q28.stage ℕ 0) :); have q445 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q28.stage m q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q30 q32 q31 :);
        have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q33 :); have q444 := (fun (q35 : Reidx q28.stage) (q36 : ∀ (i : ShelfModel.Sample), 0 < q30 (q35.run i)) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ m _ (fun i => q30 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (hnatCast m) _ (fun i => Nat.cast (q30 (q35.run i))) (@Transfer.Prog.models_empty q35.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
        (hnatCast m)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (hlog (hnatCast m)) _ (fun i => Real.log (Nat.cast (q30 (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q47 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q35) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q50 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run i))))))).toScenery) (@Transfer.Prog.models_empty q35.stage) q51 :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q49) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q35.run i))))))).dial.n) (@Transfer.Prog.models_empty q35.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q41) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q39 _ q42 _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run i))))))).dial.n) q48 q56 :); have q322 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
        (@Rep.reidx _ q15 _ _ q13 q14 q16) q21) q28) q35 :); have q442 := (fun (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q35.stage x q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ q37
        (@Transfer.Prog.models_empty q35.stage) q38 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q58 _ (fun i => Real.log (Nat.cast (q30 (q35.run i))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q35.run i))))))).dial.n) q40 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q57) :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q59 :); have q441 := (fun (q61 : Reidx q35.stage)
        (q62 : ∀ (i : ShelfModel.Sample), q37 (q61.run i) ≤ Real.log (Nat.cast (q30 (q35.run (q61.run i)))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run i)))))))).dial.n) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (hnatCast m) _ (fun i => Nat.cast (q30 (q35.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q39
        (@hnatCast._proof_1 ℝ Real.instNatCast m) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx q31 q35) q61))) :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast m)) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (hlog (hnatCast m)) _ (fun i => Real.log (Nat.cast (q30 (q35.run (q61.run i)))))
        (@Transfer.Prog.models_empty q61.stage) q67 :); have q69 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q35) q61 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run i)))))))) (@Transfer.Prog.models_empty q61.stage) q69 :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run i)))))))).toScenery) (@Transfer.Prog.models_empty q61.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q49) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _
        (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run i)))))))).dial.n) (@Transfer.Prog.models_empty q61.stage) q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q41) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q42 _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run i)))))))).dial.n) q68 q75 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.widthTape._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q61.stage) q69) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q80 _ (fun i => Dial.width (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run i)))))))).dial) (@Transfer.Prog.models_empty q61.stage) q83 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q61.stage) (@Transfer.tr_std q61.stage ℝ 1) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ q87 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q61.stage) q73) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q81 _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run i)))))))).dial.n) q86 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q82 _ (fun i => 1 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run i)))))))).dial.n) q84 (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q89) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q80 q82) _ q90 :); have q439 := (fun (q63 : ShelfModel.Sample → ℝ)
        (q64 : Rep q61.stage y q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ y _ q63 (@Transfer.Prog.models_empty q61.stage) q64 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q58 _ (fun i => Real.log
        (Nat.cast (q30 (q35.run (q61.run i)))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run i)))))))).dial.n) q65 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q76) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd y q58) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (y + q58) _ (fun i => q63 i + Real.log (Nat.cast (q30 (q35.run (q61.run i)))) / Nat.cast (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run i)))))))).dial.n) (@Transfer.Prog.models_empty q61.stage) q78 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (q80 + q82) _ (fun i => Dial.width (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run i)))))))).dial + 1 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run i)))))))).dial.n) q79 q91 :); have q93 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q92 :); have q438 := (fun (q94 : Reidx q61.stage) (q95 : ∀ (i : ShelfModel.Sample), q63 (q94.run i) + Real.log (Nat.cast (q30 (q35.run (q61.run (q94.run i))))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run i))))))))).dial.n ≤ Dial.width (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run i))))))))).dial + 1 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run i))))))))).dial.n) => have q328 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q22 q23 q28) q35) q61) q94 :); have q390 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q35) q61) q94 :);
        have q436 := (fun (q96 : Reidx q94.stage) (q97 : ∀ (i : ShelfModel.Sample), Score (Theater.P (Scenery.theater (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run i)))))))))).toScenery)) (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run i)))))))))).K0) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run i)))))))))) (@Transfer.Prog.models_empty q96.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q69 q94) q96) :); have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty ρ.2.U) _ _ q98 :);
        have q107 := (Rep.reidx (Rep.reidx (Rep.reidx q38 q61) q94) q96 :); have q323 := (Rep.reidx (Rep.reidx (Rep.reidx q322 q61) q94) q96 :); have q434 := (fun (q100 : Reidx q96.stage) (q101 : ∀ (i : ShelfModel.Sample), Nonempty (q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))).U) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))) (@Transfer.Prog.models_empty q100.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q69 q94) q96) q100) :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q102 (@Transfer.tr_std q100.stage Stamp default) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ (fun i =>
        q37 (q61.run (q94.run (q96.run (q100.run i))))) q108 (Rep.reidx q107 q100) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q109 (@Transfer.tr_std q100.stage ℝ 0) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))) (@Transfer.Prog.models_empty q100.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q69 q94) q96) q100) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery) q52 _ q49 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))).toScenery) (@Transfer.Prog.models_empty q100.stage) q112 :);
        have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q49) _ q113 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run i))))))))))).toStationField) (@Transfer.Prog.models_empty q100.stage) q114 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q116 :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q105 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))).K/ℚ))
        (@Transfer.Prog.models_empty q100.stage) q117 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q106 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run i))))))))))).L) q119 (@Transfer.Prog.rep_readType _ _ _ _ _ q113) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run i))))))))))).toStationField) q120 q114 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q104 q105 q106) _ q121 :); have q123 := (Transfer.Prog.models_push _
        (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _ (fun i => 0) q110 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default x 0 0) _ q123 :);
        have q127 := (@Transfer.Prog.models_push q100.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q126 (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
        (q96.run (q100.run i))))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run
        (q100.run i))))) 0 0) q102 q124 :); have q129 := (@Transfer.Prog.models_assumeProof q100.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ q24 (@Playhouse.opened _ qi2 qi1) (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))⟩) q101 q102 :); have q131 := (@Transfer.Prog.models_push q100.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ =>
        Flyer ρ.1.2.toScenery) q125 (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Playhouse.Open q5) q24 q130) q126 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run i))))))))))⟩, q101 i⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))).toScenery default (q37 (q61.run (q94.run
        (q96.run (q100.run i))))) 0 0) q129 q124 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ (fun i => q37 (q61.run (q94.run (q96.run (q100.run i))))) q131 (Rep.reidx q107 q100) :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q132 (@Transfer.tr_std q100.stage ℝ 0) :); have q136 := (@Transfer.Prog.models_push q100.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
        (fun ρ => ρ.1.2.U) q134 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q126) q135 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run i))))))))))⟩, Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run i))))) 0 0⟩) (fun i =>
        Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run i))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run i))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run i))))) 0 0) (q37 (q61.run (q94.run (q96.run (q100.run i))))) 0) q127 (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q133) :);
        have q137 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q136 :); have q142 := (Rep.reidx (Rep.reidx (Rep.reidx q64 q94) q96) q100 :); have q433 := (fun
        (q138 : Reidx q100.stage) (q139 : ∀ (i : ShelfModel.Sample), Flyer.Print (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toScenery default (q37
        (q61.run (q94.run (q96.run (q100.run (q138.run i)))))) 0 0) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).item (Program.index (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run i)))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run i)))))) 0 0) (q37 (q61.run (q94.run (q96.run (q100.run (q138.run i)))))) 0)).sku (Scenery.tix (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toScenery)) => have q140 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q69 q94) q96) q100) q138 :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i))))))))))))
        (@Transfer.Prog.models_empty q138.stage) q140 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q141 (@Transfer.tr_std q138.stage Stamp default) :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ y _ (fun i => q63 (q94.run (q96.run (q100.run (q138.run i))))) q143 (Rep.reidx q142 q138) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i =>
        0) q144 (@Transfer.tr_std q138.stage ℝ 0) :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q49) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q52 _ q49 _ _ (@Transfer.Prog.models_empty q138.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q52 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q138.stage) q140))) :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toStationField) (@Transfer.Prog.models_empty q138.stage) q146 :);
        have q148 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q105 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run i)))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q138.stage) q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toScenery) (@Transfer.Prog.models_empty q138.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q52 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q138.stage) q140)) :); have q151 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q106 _ (fun i =>
        (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).L) q149 q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toStationField) q152 q146 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instZeroElArrMat._proof_1 q104 q105 q106) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _ (fun i => 0) q145 q154 :);
        have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default y 0 0) _ q155 :); have q158 := (@Transfer.Prog.models_push q138.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q157
        (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run i)))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run i))))) 0 0) q141 q156 :); have q160 := (fun (q159 : ShelfModel.Sample) => q101 (q138.run q159) :);
        have q161 := (@Transfer.Prog.models_assumeProof q138.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ q24 q130 (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run i)))))))))))⟩) q160 q141 :); have q162 := (@Transfer.Prog.models_push q138.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) q125 (Transfer.Prog.assumeProof
        ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Playhouse.Open q5) q24 q130) q157 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run i)))))))))))⟩, q101 (q138.run i)⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toScenery default (q63 (q94.run (q96.run
        (q100.run (q138.run i))))) 0 0) q161 q156 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ y _ (fun i => q63 (q94.run (q96.run (q100.run (q138.run i))))) q162 (Rep.reidx q142 q138) :);
        have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q163 (@Transfer.tr_std q138.stage ℝ 0) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Advert.index._proof_2 q157 y 0 q130) _ q164 :);
        have q167 := (@Transfer.Prog.models_push q138.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => ρ.1.2.U) q134 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q125 q24 q157) q166 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))⟩, Flyer.single (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run i))))) 0 0⟩) (fun i => Program.index (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run i)))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run i)))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run i))))) 0 0) (q63 (q94.run (q96.run (q100.run (q138.run i))))) 0) q158 q165 :); have q168 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q167 :); have q329 := (Rep.reidx (Rep.reidx (Rep.reidx q328 q96) q100) q138 :); have q391 := (Rep.reidx (Rep.reidx (Rep.reidx q390 q96) q100) q138 :);
        have q432 := (fun (q169 : Reidx q138.stage) (q170 : ∀ (i : ShelfModel.Sample), Flyer.Print (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run i))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run i)))))) 0 0) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run i))))))))))))).item (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run i))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run i))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run i)))))) 0 0) (q63 (q94.run (q96.run (q100.run (q138.run
        (q169.run i)))))) 0)).sku (Scenery.tix (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run i))))))))))))).toScenery)) => have q324 := (Rep.reidx (Rep.reidx
        (Rep.reidx q323 q100) q138) q169 :); have q430 := (fun (q171 : Reidx q169.stage) (q172 : ∀ (i : ShelfModel.Sample), Scenery.Curtained (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run i)))))))))))))).toScenery) => have q174 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run i)))))))))))))) (@Transfer.Prog.models_empty q171.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q140 q169) q171) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ default _ (fun i => default) q174 (@Transfer.tr_std q171.stage Stamp default) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ (fun i => q37 (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run i)))))))) q175 (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (Rep.reidx q107 q100) q138) q169) q171) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i =>
        0) q176 (@Transfer.tr_std q171.stage ℝ 0) :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q171.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q140 q169) q171)) :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run i)))))))))))))).toScenery) (@Transfer.Prog.models_empty q171.stage) q178 :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q49) _ q179 :);
        have q181 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run i)))))))))))))).toStationField) (@Transfer.Prog.models_empty q171.stage) q180 :); have q182 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q118 _ q105 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run i)))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q171.stage) q182 :);
        have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q106 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run i)))))))))))))).L) q183
        (@Transfer.Prog.rep_readType _ _ _ _ _ q179) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run i)))))))))))))).toStationField) q184 q180 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q104 q105 q106) _ q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ =>
        Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _ (fun i => 0) q177 q186 :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default x 0 0) _ q187 :);
        have q189 := (@Transfer.Prog.models_push q171.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q126 (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run i)))))))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run i)))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run i)))))))) 0 0) q174 q188 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ q191 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q171.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q140 q169) q171)) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) q190 _ 0 _
        (fun i => 0) q174 q192 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.stepIn._proof_1 q5 0) _ q193 :); have q196 := (@Transfer.Prog.models_push q171.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
        (fun ρ => Scenery.Path ρ.1.2.toScenery) q195 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q126) q173 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run i)))))))))))))⟩, Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run i)))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run i)))))))) 0 0⟩) (fun i => Sum.inl 0) q189 q194 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Advert.width._proof_1 q5 q126 q173) _ q196 :); have q198 := (Transfer.tr_eq _ _ (Advert.width q126 q173) _ _ _ q197 (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _
        (Rep.reidx q107 q100) q138) q169) q171) :); have q429 := (fun (q199 : Reidx q171.stage) (q200 : ∀ (i : ShelfModel.Sample), Flyer.span (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))) 0 0) (Sum.inl 0) = q37 (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))) => have q201 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))) (@Transfer.Prog.models_empty q199.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q140 q169) q171) q199) :);
        have q202 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q201 (@Transfer.tr_std q199.stage Stamp default) :); have q203 := (Rep.reidx (@Rep.reidx _ q39 _ y _ (@Rep.reidx _ q39 _ y _
        (Rep.reidx q142 q138) q169) q171) q199 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ y _ (fun i => q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i)))))))) q202 q203 :);
        have q205 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q204 (@Transfer.tr_std q199.stage ℝ 0) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))) (@Transfer.Prog.models_empty q199.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q140 q169) q171) q199) :); have q207 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))).toScenery) (@Transfer.Prog.models_empty q199.stage) q207 :);
        have q209 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q49) _ q208 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))).toStationField) (@Transfer.Prog.models_empty q199.stage) q209 :); have q211 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Gal(ρ.2.K/ℚ)) _ _ q210 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q105 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run i))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q199.stage) q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q106 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))).L) q212 (@Transfer.Prog.rep_readType _ _ _ _ _ q208) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _
        (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))).toStationField) q213 q209 :);
        have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q104 q105 q106) _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _
        (fun i => 0) q205 q215 :); have q217 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default y 0 0) _ q216 :); have q218 := (@Transfer.Prog.models_push q199.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q125 q24 q157 (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))⟩) (fun i => Flyer.single
        (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run i)))))))) 0 0) q201 q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing q5 View.high).p) _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))) (@Transfer.Prog.models_empty q199.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q140 q169) q171) q199) :);
        have q220 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) q190 _ 0 _ (fun i => 0) q201 (Transfer.Prog.rep_read _ _ _ _ _ q191 _ q219) :); have q221 := (Transfer.Prog.rep_read _ _ _ _ _
        (Playhouse.stepIn._proof_1 q5 0) _ q220 :); have q222 := (@Transfer.Prog.models_push q199.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q195 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q157) q173 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run i))))))))))))))⟩, Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run i))))))))))))))).toScenery default (q63 (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run i)))))))) 0 0⟩) (fun i => Sum.inl 0) q218 q221 :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.width._proof_1 q5 q157 q173) _ q222 :); have q224 := (Transfer.tr_eq _ _
        (Advert.width q157 q173) _ _ _ q223 q203 :); have q239 := (Rep.reidx (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (Rep.reidx q107 q100) q138) q169) q171) q199 :); have q330 := (Rep.reidx (Rep.reidx
        (Rep.reidx q329 q169) q171) q199 :); have q392 := (Rep.reidx (Rep.reidx (Rep.reidx q391 q169) q171) q199 :); have q428 := (fun (q225 : Reidx q199.stage) (q226 : ∀ (i : ShelfModel.Sample), Flyer.span (Flyer.single (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run i)))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run i))))))))) 0 0) (Sum.inl 0) = q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run i))))))))) => have q227 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q140 q169) q171) q199) q225 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run i)))))))))))))))) (@Transfer.Prog.models_empty q225.stage) q227 :); have q229 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q228 :);
        have q257 := (fun (q230 : NSA.Obj.El q195) (q231 : Reidx q225.stage) (q232 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q231.run i))))))))))))))))).toScenery) (q233 : Rep q231.stage q230 q232) => have q234 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))) (@Transfer.Prog.models_empty q231.stage) (@Rep.reidx _ q4 _ _ _ q227 q231) :);
        have q235 := (Transfer.Prog.rep_read _ _ _ _ _ q191 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q231.stage) (@Rep.reidx _ q4 _ _ _ q227 q231)) :); have q236 := (Transfer.Prog.models_push _
        (fun ρ => Scenery.Pad ρ.2.toScenery) q190 _ 0 _ (fun i => 0) q234 q235 :); have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.stepIn._proof_1 q5 0) _ q236 :); have q238 := (Transfer.tr_not _ _
        (Transfer.tr_eq _ _ _ q173 _ _ q233 q237) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q234 (@Transfer.tr_std q231.stage Stamp default) :);
        have q241 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ (fun i => q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))) q240 (Rep.reidx
        (Rep.reidx q239 q225) q231) :); have q242 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q241 (@Transfer.tr_std q231.stage ℝ 0) :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _
        (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))).toScenery)
        (@Transfer.Prog.models_empty q231.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q52 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q231.stage)
        (@Rep.reidx _ q4 _ _ _ q227 q231))) :); have q244 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q49) _ q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))).toStationField) (@Transfer.Prog.models_empty q231.stage) q244 :);
        have q246 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q245 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q105 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q231.stage) q246 :); have q248 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q118 _ q106 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))).L) q247
        (@Transfer.Prog.rep_readType _ _ _ _ _ q243) :); have q249 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))).toStationField) q248 q244 :); have q250 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q104 q105 q106) _ q249 :);
        have q251 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _ (fun i => 0) q242 q250 :); have q252 := (Transfer.Prog.rep_read _ _ _ _ _
        (Playhouse.card._proof_1 q5 default x 0 0) _ q251 :); have q253 := (@Transfer.Prog.models_push q231.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q126 (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q231.run i))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q231.run i))))))))))) 0 0) q234 q252 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) q195 _ q230 _ q232 q253 q233 :); have q255 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Advert.width._proof_1 q5 q126 q230) _ q254 :); have q256 := (Transfer.tr_eq _ _ (Advert.width q126 q230) _ _ _ q255 (@Transfer.tr_std q231.stage ℝ 0) :); (Transfer.tr_arrow _ _ _ _ q238 q256 :) :);
        have q258 := (Transfer.tr_all q195 _ (fun a => a ≠ q173 → Advert.width q126 a = 0) (fun i a => ¬a = Sum.inl 0 → Flyer.span (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run i)))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run i)))))))))) 0 0) a = 0) q229 q257 :);
        have q325 := (Rep.reidx (Rep.reidx (Rep.reidx q324 q171) q199) q225 :); have q427 := (fun (q259 : Reidx q225.stage) (q260 : ∀ (i : ShelfModel.Sample) (a : Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run i))))))))))))))))).toScenery), ¬a = Sum.inl 0 → Flyer.span (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run i))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run i))))))))))) 0 0) a = 0) => have q289 := (fun (q261 : NSA.Obj.El q195) (q262 : Reidx q259.stage) (q263 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))).toScenery) (q264 : Rep q262.stage q261 q263) => have q265 := (Transfer.Prog.rep_read _ _ _ _ _ q191 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q227 q259) q262)) :); have q266 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _
        (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i))))))))))))))))))
        (@Transfer.Prog.models_empty q262.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q227 q259) q262) :); have q267 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) q190 _ 0 _ (fun i => 0) q266 q265 :);
        have q268 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.stepIn._proof_1 q5 0) _ q267 :); have q269 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ q173 _ _ q264 q268) :); have q270 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ default _ (fun i => default) q266 (@Transfer.tr_std q262.stage Stamp default) :); have q271 := (Rep.reidx (@Rep.reidx _ q39 _ y _ (@Rep.reidx _ q39 _ y _ q203 q225) q259) q262 :);
        have q272 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ y _ (fun i => q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i))))))))))) q270 q271 :);
        have q273 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q272 (@Transfer.tr_std q262.stage ℝ 0) :); have q274 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q262.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q227 q259) q262)) :); have q275 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))).toScenery) (@Transfer.Prog.models_empty q262.stage) q274 :);
        have q276 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q49) _ q275 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))).toStationField) (@Transfer.Prog.models_empty q262.stage) q276 :);
        have q278 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q105 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q262.stage) q278 :); have q280 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q118 _ q106 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))).L) q279
        (@Transfer.Prog.rep_readType _ _ _ _ _ q275) :); have q281 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))).toStationField) q280 q276 :); have q282 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q104 q105 q106) _ q281 :);
        have q283 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _ (fun i => 0) q273 q282 :); have q284 := (Transfer.Prog.rep_read _ _ _ _ _
        (Playhouse.card._proof_1 q5 default y 0 0) _ q283 :); have q285 := (@Transfer.Prog.models_push q262.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q125 q24 q157 (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q262.run i)))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q262.run i))))))))))) 0 0) q266 q284 :); have q286 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) q195 _ q261 _ q263 q285 q264 :);
        have q287 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.width._proof_1 q5 q157 q261) _ q286 :); have q288 := (Transfer.tr_eq _ _ (Advert.width q157 q261) _ _ _ q287 (@Transfer.tr_std q262.stage ℝ 0) :);
        (Transfer.tr_arrow _ _ _ _ q269 q288 :) :); have q290 := (Transfer.tr_all q195 _ (fun a => a ≠ q173 → Advert.width q157 a = 0) (fun i a => ¬a = Sum.inl 0 → Flyer.span (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run i))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run i)))))))))) 0 0) a = 0) (@Transfer.Prog.rep_readType _ _ _ q24 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q227 q259))) q289 :); have q426 := (fun
        (q291 : Reidx q259.stage) (q292 : ∀ (i : ShelfModel.Sample) (a : Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run i)))))))))))))))))).toScenery), ¬a = Sum.inl 0 → Flyer.span (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run i)))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run i))))))))))) 0 0) a = 0) =>
        have q293 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.widthTape._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q227 q259) q291)) :); have q294 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ (fun i => q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run i)))))))))))) (@Transfer.Prog.models_empty q291.stage) (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (Rep.reidx q239 q225) q259) q291) :); have q295 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q80 _ (fun i =>
        Dial.width (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run i)))))))))))))))))).dial) q294 q293 :);
        have q296 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q295 :); have q331 := (Rep.reidx (Rep.reidx (Rep.reidx q330 q225) q259) q291 :); have q393 := (Rep.reidx (Rep.reidx (Rep.reidx q392 q225) q259) q291 :);
        have q425 := (fun (q297 : Reidx q291.stage) (q298 : ∀ (i : ShelfModel.Sample), q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run i)))))))))))) ≤ Dial.width (q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run i))))))))))))))))))).dial) =>
        have q300 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 10 _ (fun i => Nat.cast 10) (@Transfer.Prog.models_empty q297.stage) (@Transfer.tr_std q297.stage ℝ (Nat.cast 10)) :); have q302 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run i)))))))))))))))))))
        (@Transfer.Prog.models_empty q297.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q227 q259) q291) q297) :); have q303 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q302 :);
        have q304 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run i))))))))))))))))))).toScenery) (@Transfer.Prog.models_empty q297.stage) q303 :); have q305 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q49) _ q304 :);
        have q306 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n q5) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run i))))))))))))))))))).dial.n) (@Transfer.Prog.models_empty q297.stage) q305 :); have q307 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q81 _ (fun i => Nat.cast (q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run i))))))))))))))))))).dial.n) (@Transfer.Prog.models_empty q297.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q306) :); have q308 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run i))))))))))))))))))) (@Transfer.Prog.models_empty q297.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q227 q259) q291) q297) :); have q309 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fold._proof_1 q5) _ q308 :); have q310 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (Playhouse.fold q5) _ (fun i =>
        Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run i))))))))))))))))))).toScenery) q307 q309 :);
        have q311 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (q81 * Playhouse.fold q5) _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run i))))))))))))))))))).dial.n * Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run i))))))))))))))))))).toScenery) q300 (Transfer.Prog.rep_read _ _ _ _ _ q301 _ q310) :); have q312 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q311 :); have q326 := (Rep.reidx
        (Rep.reidx (Rep.reidx q325 q259) q291) q297 :); have q370 := (Rep.reidx (@Rep.reidx _ q39 _ y _ (@Rep.reidx _ q39 _ y _ (@Rep.reidx _ q39 _ y _ q203 q225) q259) q291) q297 :); have q424 := (fun (q313 : Reidx q297.stage)
        (q314 : ∀ (i : ShelfModel.Sample), Nat.cast 10 ≤ Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).dial.n * Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery) => have q318 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q227 q259) q291) q297) q313 :); have q319 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))) (@Transfer.Prog.models_empty q313.stage) q318 :); have q327 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run
        (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))) q319 (Rep.reidx q326 q313) :); have q335 := (Transfer.Prog.models_push _
        (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire q5 z.v z.r).val)) _ (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q24 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.solo)))) q332) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
        (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
        (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
        (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape
        (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2)
        (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
        (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat
        (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q333)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a)
        (Playhouse.wire q5 z.v Rack.big)))) q334) _ (fun i => q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))) q327
        (Rep.reidx (Rep.reidx q331 q297) q313) :); have q336 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ q335 :); have q337 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))))
        (@Transfer.Prog.models_empty q313.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q313.stage) q318)) :); have q338 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q320 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))) q337 q336 :); have q339 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q320 _ ((Sock z).val) _ (fun i =>
        Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))) q338 q336 :);
        have q340 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q320 _ q315.val _ (fun i => Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run (q297.run (q313.run i)))))))))))))))))) q319 (Transfer.Prog.rep_read _ _ _ _ _ q321 _ q339) :); have q341 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q320 _ ((String z).val) _ (fun i => q13
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))) q340 (Rep.reidx q326 q313) :); have q345 := (fun
        (q343 : ShelfModel.Sample) => q101 (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q343))))))))) :); have q346 := (@Transfer.Prog.models_assumeProof q313.stage ((_ : PUnit.{1}) × Production)
        (fun ρ => Nonempty ρ.2.U) _ q24 q130 (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))⟩) q345 q319 :); have q347 := (Rep.reidx (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (@Rep.reidx _ q39 _ x _ (Rep.reidx q239 q225) q259) q291) q297) q313 :);
        have q348 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q319 (@Transfer.tr_std q313.stage Stamp default) :); have q349 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ (fun i =>
        q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) q348 q347 :); have q350 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _
        (fun i => 0) q349 (@Transfer.tr_std q313.stage ℝ 0) :); have q351 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q49) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q52 _ q49 _ _ (@Transfer.Prog.models_empty q313.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q52 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q313.stage) q318))) :); have q352 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toStationField) (@Transfer.Prog.models_empty q313.stage) q351 :); have q353 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q352 :); have q354 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q118 _ q105 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q313.stage) q353 :); have q355 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q52 _ q49 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery) (@Transfer.Prog.models_empty q313.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q52 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q313.stage) q318)) :); have q356 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2.L) _ _ q355 :); have q357 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ q106 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L) q354 q356 :); have q358 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ q104 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toStationField) q357 q351 :);
        have q359 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q104 q105 q106) _ q358 :); have q360 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _
        (fun i => 0) q350 q359 :); have q361 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default x 0 0) _ q360 :); have q362 := (@Transfer.Prog.models_push q313.stage
        ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) q125 (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Playhouse.Open q5) q24 q130) q126 (fun i =>
        ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, q101
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))) 0 0) q346 q361 :); have q363 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ x _ (fun i => q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run (q297.run (q313.run i)))))))))))))) q362 q347 :); have q364 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q363 (@Transfer.tr_std q313.stage ℝ 0) :); have q365 := (@Transfer.Prog.models_push q313.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2.U) q134 (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun
        (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q24
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a)
        (Playhouse.wire q5 z.v Rack.solo)))) q332) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q15) (fun
        (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val
        (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q333) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q334)) q135 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, q13 (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))⟩, q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))⟩) (fun i => Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))) 0 0) (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0) q335
        (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q364) :); have q366 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z q135) _ q365 :); have q367 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q320 _ ((Sock z).val) _ (fun i =>
        Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))) q337 q336 :);
        have q368 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q320 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run (q313.run i))))))))))))))))) q367 q336 :); have q369 := (@Transfer.Prog.models_push q313.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2)
        (Input.Ore (feed z) (Sock z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q320 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q320
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) (Sock z).val) (Sock z).val) (lot z q135) (fun i => ⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))))))⟩, Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))⟩, Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))⟩) (fun i => Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0 0) (q37 (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0)) q368 q366 :); have q371 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ y _ (fun i => q63 (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) q348 (Rep.reidx q370 q313) :); have q372 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i =>
        0) q371 (@Transfer.tr_std q313.stage ℝ 0) :); have q373 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q103 _ 0 _ (fun i => 0) q372 q359 :);
        have q374 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default y 0 0) _ q373 :); have q375 := (@Transfer.Prog.models_push q313.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ =>
        Flyer ρ.1.2.toScenery) q125 (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Playhouse.Open q5) q24 q130) q157 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, q101 (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0 0) q346 q374 :);
        have q376 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ y _ (fun i => q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) q375
        (Rep.reidx q370 q313) :); have q377 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 0 _ (fun i => 0) q376 (@Transfer.tr_std q313.stage ℝ 0) :); have q378 := (Transfer.Prog.rep_read _ _ _ _ _
        (Advert.index._proof_2 q157 y 0 q130) _ q377 :); have q379 := (@Transfer.Prog.models_push q313.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2.U) q134
        (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (String z)))
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) q24 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active
        (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.solo)))) q332) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6)
        (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12)
        (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q333) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q334)) q166 (fun i => ⟨⟨⟨PUnit.unit, q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, q13 (q16.run (q21.run
        (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))⟩, q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))⟩) (fun i => Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i))))))))))))) 0 0) (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0) q335 q378 :);
        have q380 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z q166) _ q379 :); have q381 := (@Transfer.Prog.models_push q313.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2)
        (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) (Sock z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore (feed z) (Sock z))
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q320 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q320 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty (feed z).f) (Sock z).val) (Sock z).val) (lot z q135)) (lot z q166) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))))))⟩, Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))⟩, Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run (q297.run (q313.run i))))))))))))))))⟩, Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0 0) (q37 (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0)⟩) (fun i => Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i))))))))))))) 0 0) (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0)) q369 q380 :);
        have q382 := (@Transfer.Prog.models_push q313.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z q315)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q320 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q320 q24 q315.val) (String z).val) q316 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run (q297.run (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))⟩, q13 (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))⟩) (fun i =>
        Bundle.prod (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))) (Program.index (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0 0) (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0)) (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0 0) (q63 (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0))) q341 (Transfer.Prog.rep_read _ _ _ _ _ q342 _ q381) :); have q383 := (Transfer.Prog.rep_read _ _ _ _ _
        (Playhouse.stepIn._proof_1 q5 0) _ (@Transfer.Prog.models_push _ _ _ q190 q24 _ _ _ q319 (@Transfer.Prog.rep_read _ _ _ _ _ _ q191 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q313.stage) q318))) :); have q387 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g)
        (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire q5 z.v z.r).val)) _ (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q24
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a)
        (Playhouse.wire q5 z.v Rack.solo)))) q384) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q15) (fun
        (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val
        (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q385) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q386) _ (fun i => q22 (q28.run (q35.run (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))) q327 (Rep.reidx (Rep.reidx q331 q297) q313) :); have q388 := (@Transfer.Prog.models_push q313.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Scenery.Path ρ.1.1.2.toScenery) q195 (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun
        (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q24
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a)
        (Playhouse.wire q5 z.v Rack.solo)))) q384) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q15) (fun
        (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val
        (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q385) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q386)) q173 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, q13 (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))⟩, q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))⟩) (fun i => Sum.inl 0) q387 q383 :); have q394 := (Transfer.Prog.models_push _ (fun ρ => Type) q118 _ ((cfg z).L) _ (fun i => (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L)
        (@Transfer.Prog.models_empty q313.stage) q356 :); have q395 := (Transfer.Prog.models_push _ (fun ρ => StationField) q115 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toStationField) q394 q351 :); have q396 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i =>
        q30 (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))) q395 (Rep.reidx (Rep.reidx q393 q297) q313) :);
        have q397 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instOneElIntGrid._proof_1 (cfg z)) _ q395 :); have q398 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (Params.intGrid
        (cfg z)) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) ℤ) (@Matrix.one ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) ℤ (fun (a : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) => fun (b : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) => @instDecidableEqProd ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))))))))).L) (Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _))) q396 q397 :); have q399 := (Transfer.Prog.models_push _ (fun ρ => Matrix
        (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) (Params.intGrid (cfg z)) _ (m • 1) _ (fun (i : ShelfModel.Sample) => @HSMul.hSMul ℕ (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ℤ) (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))))))))).K) ℤ) _ (q30 (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))) (@OfNat.ofNat (Matrix
        ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ℤ) (@Matrix.one ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ℤ (fun (a : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) => fun (b : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) => @instDecidableEqProd ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L) (Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _)))) q388
        (Transfer.Prog.rep_read _ _ _ _ _ q389 _ q398) :); have q400 := (Transfer.Prog.rep_read _ _ _ _ _ (smash._proof_7 z q173 (m • 1)) _ q399 :); have q401 := (@Transfer.Prog.models_push q313.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) q315 (String z))
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z q315) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q320 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q320 q24 q315.val)
        (String z).val) q316) q317 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))⟩, Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))⟩, q13
        (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))⟩, Bundle.prod (Production.Panel.lot (q22 (q28.run
        (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
        (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0 0) (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))) 0)) (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))
        (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram
        (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0 0) (q63 (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0))⟩) (fun (i : ShelfModel.Sample) => @Production.Panel.zip (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))) (q13 (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))) (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))))) (Sum.inl 0) (Sum.inl 0) (@HSMul.hSMul ℕ (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
        (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) ℤ) (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).K) ℤ) _ (q30 (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))) (@OfNat.ofNat (Matrix ((q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
        (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ℤ) (@Matrix.one ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) ℤ (fun (a : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) => fun (b : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) => @instDecidableEqProd ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
        (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).L) (Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _))))) q382 q400 :); have q402 := (Transfer.Prog.rep_read _ _ _ _ _
        (@heard._proof_1 z q315 (String z) q316 q317) _ q401 :); have q404 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 (feed z) q315) _ (@Transfer.Prog.models_push _ _ _ q320 _ _ _ _ q337
        (Transfer.Prog.rep_read _ _ _ _ _ q321 _ q339)) :); have q405 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q320 _ q315.val _ (fun i => Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))) q340 (Transfer.Prog.rep_read _ _ _ _ _ q321 _ q339) :); have q406 := (@Transfer.Prog.models_push q313.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z q315) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q320 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q320 q24 q315.val) q315.val) q316 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))⟩, Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))⟩) (fun i =>
        Bundle.prod (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))) (Program.index (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run
        (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0 0) (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
        (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0)) (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0 0) (q63 (q94.run (q96.run (q100.run
        (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0))) q405 (Transfer.Prog.rep_read _ _ _ _ _ q342 _ q381) :); have q407 := (@Transfer.Prog.models_push q313.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) q315 q315)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z q315) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q320 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q320 q24 q315.val) q315.val) q316) (@Knobs.id (Input.knobs (feed z)) q315) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
        (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))⟩, Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
        (q297.run (q313.run i)))))))))))))))))⟩, Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))⟩, Bundle.prod (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))))))
        (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram
        (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0 0) (q37 (q61.run (q94.run
        (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))) 0)) (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run
        (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
        (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
        (q313.run i))))))))))))) 0 0) (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run i))))))))))))) 0))⟩) (fun i => LinearMap.id) q406 q404 :);
        have q408 := (Transfer.tr_eq _ _ (heard z q316 q317) (@heard z q315 q315 q316 (@Knobs.id (Input.knobs (feed z)) q315)) _ _ q402 (Transfer.Prog.rep_read _ _ _ _ _ q403 _ q407) :);
        have q422 : (∀ (q409 : ShelfModel.Sample), @Eq ℝ (@Production.heardEnt (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
          (q291.run (q297.run (q313.run q409)))))))))))))))))))) (Shape.prod (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409))))))))))))))))) (Production.Panel.Sock (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409))))))))))))))))))
          (q13 (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))) (Bundle.prod (Production.Panel.lot (q22
          (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
          (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run
          (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run
          (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))) 0 0) (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
          (q297.run (q313.run q409)))))))))))))) 0)) (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
          (q297.run (q313.run q409)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409))))))))))))) 0 0) (q63 (q94.run
          (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409))))))))))))) 0))) (@Production.Panel.zip (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
          (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))) (q13 (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run
          (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))) (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
          (q291.run (q297.run (q313.run q409)))))))))))))))) (Sum.inl 0) (Sum.inl 0) (@HSMul.hSMul ℕ (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run
          (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run
          (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
          (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
          (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) ℤ) (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run
          (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
          (q297.run (q313.run q409)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409)))))))))))))))))))).K) ℤ) _ (q30 (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409))))))))))))))) (@OfNat.ofNat (Matrix ((q2
          (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run
          (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run
          (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run
          (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q7.run
          (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run
          (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run
          (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
          (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) ℤ) (@Matrix.one ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run
          (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
          (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) ℤ (fun (a : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run
          (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
          (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) => fun (b : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
          (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
          (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) => @instDecidableEqProd ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run
          (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).L) (Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run
          (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable
          (a = b)) a b) _ _)))))) (Production.heardEnt (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409)))))))))))))))))))) (Bundle.prod (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run
          (q297.run (q313.run q409)))))))))))))))))))).toScenery default (q37 (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))) 0 0) (q37
          (q61.run (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))) 0)) (Production.Panel.lot (q22 (q28.run (q35.run (q61.run (q94.run (q96.run
          (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run (q100.run
          (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q35.run (q61.run (q94.run (q96.run
          (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run (q313.run q409)))))))))))))))))))).toScenery default (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run
          (q259.run (q291.run (q297.run (q313.run q409))))))))))))) 0 0) (q63 (q94.run (q96.run (q100.run (q138.run (q169.run (q171.run (q199.run (q225.run (q259.run (q291.run (q297.run
          (q313.run q409))))))))))))) 0))) LinearMap.id)) := (fun (q409 : ShelfModel.Sample) => let q410 := (q291.run (q297.run (q313.run q409)) :); let q411 := (q225.run (q259.run q410) :); let q412 := (q199.run q411 :);
        let q413 := (q171.run q412 :); let q414 := (q169.run q413 :); let q415 := (q138.run q414 :); let q416 := (q100.run q415 :); let q417 := (q96.run q416 :); let q418 := (q94.run q417 :); let q419 := (q61.run q418 :);
        let q420 := (q28.run (q35.run q419) :); (q0 _ (q13 (q16.run (q21.run q420))) (q22 q420) (q36 q419) (q62 q418) (q95 q417) (q97 q416) (q101 q415) (q139 q414) (q170 q413) (q172 q412) (q200 q411) (q226 (q259.run q410)) (q260 q410) (q292
        (q297.run (q313.run q409))) (q298 (q313.run q409)) (q314 q409) :) :); (Transfer.doneBase q313.stage _ (Transfer.finish _ _ q408 q422) :) :); (Transfer.dischargeProof _ _ _ sq _ q312 q424 :) :);
        (Transfer.dischargeProof _ _ _ xt _ q296 q425 :) :); (Transfer.dischargeProof _ _ _ ye _ q290 q426 :) :); (Transfer.dischargeProof _ _ _ xe _ q258 q427 :) :); (Transfer.dischargeProof _ _ _ yw _ q224 q428 :) :);
        (Transfer.dischargeProof _ _ _ xw _ q198 q429 :) :); (Transfer.dischargeProof _ _ _ pr _ (@Transfer.Prog.tr_readProp _ _ _ q24 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ _ _ q140 q169))) q430 :) :); (Transfer.dischargeProof _ _ _ py _ q168 q432 :) :); (Transfer.dischargeProof _ _ _ px _ q137 q433 :) :); (Transfer.dischargeProof _ _ _ (id
        (@Playhouse.opened _ qi2 qi1)) _ q99 q434 :) :); (Transfer.dischargeProof _ _ _ s _ (@Transfer.Prog.tr_readProp _ _ _ q24 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ _ _ q69 q94))) q436 :) :); (Transfer.dischargeProof _ _ _ tail _ q93 q438 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage Type ℝ) q439 :) :);
        (Transfer.dischargeProof _ _ _ head _ q60 q441 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage Type ℝ) q442 :) :); (Transfer.dischargeProof _ _ _ p _ q34 q444 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28.stage Type ℕ) q445 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q22 q22 q23 q23) q447 :) :); (Transfer.discharge _ _ _ _ _ q20 q449 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q15 _ _ _ q13 q13 q14 q14) q450 :) :); (Transfer.discharge _ _ q15 _ _ q11 q452 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q453 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q455 :)
      exact Transfer.doneClose _ _ q457); clear x y hx hy m p head tail s px py pr xw yw xe ye xt sq; intro P S F m p x head y tail s capture px py pr xw yw xe ye xt sq)
  have := s.laws
  exact F.through px py pr p xw yw xe ye xt sq head tail

/-- Hence dimension of radix join covers both nominal sizes. -/
lemma pair_through {x y} (hx : z.Size x) (hy : z.Size y) {m : ℕˢ} (p : 0 < m)
    (head : x ≤ z.cfg.logSize m)
    (tail : y + z.cfg.logSize m ≤ z.widthTape + 1/z.n) :
    z.base.unit * z.G.res x + z.base.unit * z.G.res y ≤
      (z.axis x ⊔ (z.axis y).image (z.motor.slide m)).dim := by
  have h := z.feed_duet (z.cubeKey x) (z.cubeKey y)
  have d := z.size_image h (z.smash z.here (m • 1))
  have e := z.size_image h (Knobs.id (K := z.feed.knobs) _)
  rw [z.head_clear hx hy p head tail] at d
  have eq := d.trans e.symm
  rw [z.smash_rc, Zone.image_id, duet, z.rc_combine (z.feed_lot _) (z.feed_lot _),Zone.dim_prod] at eq
  apply (add_le_add (z.le_dim_cube hx) (z.le_dim_cube hy)).trans
  exact (Scale.R.eq_iff.mpr eq).ge
