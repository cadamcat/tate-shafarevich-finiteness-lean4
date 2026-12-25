-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Crop
public import OAI.NumberTheory.RankCircuits.Rectangle.Sheets

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)
theorem B_pos : 0 < z.B := by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toSettings
                                         let q3 := q2.bar
                                         let q4 := Scale.res q2.G q3
                                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                         let q8 := Scale.v q2.G
                                         let q9 := Tropic.Step.one q7
                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q3 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                         have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q3 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                         let q12 := Scale.R.val q4
                                         let q13 := q3 - q12
                                         let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q2.G 0) q12
                                         let q15 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q9) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h =>
                                                                            Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q8) fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 7
                                           (fun h => q14) (Tropic.fork q7 8 (fun h => q12) fun h => Tropic.Step.zero q7))) }
                                         have q16 := Tropic.spot_intro q7 q15 4 (Tropic.Step.cost q7 (Scale.v q2.h)) 11 rfl rfl
                                         have q17 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.r) (Scale.v q2.h)) q8)
                                         have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                         have q19 := Tropic.spot_intro q7 q15 3 (Scale.v q2.h) 11 rfl rfl
                                         have q20 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                         let q21 := Tropic.Step.two q7
                                         have q22 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.r) (Scale.v q2.h)) q8)
                                         have q23 := Tropic.Mag.weak _ _ _ q21 _ _ q19 _ _ q16 (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q20) q22
                                         have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q16 q18) _ q23
                                         have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q9 11 rfl rfl))) _ q24
                                         have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 3 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                           (@Settings.on_h q2))) q11 _ q25 (@Tropic.checked q7 q15 _ 11 rfl rfl)
                                         have q27 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                         have q28 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q7 q15 5 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 6 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q27) q22
                                         have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q15 _ q8 _ (@Tropic.spot_intro q7 q15 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q8 q17)) _ q28
                                         have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 _ _ (@Tropic.Mag.ofOne q7 q15 _ (Tropic.spot_intro q7 q15 1 q9 11 rfl rfl))) _ q29
                                         have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q15 5 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                           (@Settings.on_h q2))) q11 _ q30 (@Tropic.checked q7 q15 _ 11 rfl rfl)
                                         have q34 := fun (q5 : ¬Tropic.Cmp q7 q8 q3 q9) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q3 11 rfl rfl) q5 q11 _
                                           (@Tropic.Mag.weak q7 q15 _ _ q3 _ (Tropic.spot_intro q7 q15 2 q3 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q15 1 q9 11 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                           (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17))) (@Tropic.checked q7 q15 _ 11 rfl rfl) :); have q33 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q31) q32 :);
                                           (Tropic.Mag.finish _ _ q33 :)
                                         have q35 := Tropic.Op.impApp _ _ (@Scale.res_approx q2.G q3) (Classical.byContradiction q34)
                                         have q36 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q13) (@Iff.refl _) q35
                                         have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q3 11 rfl rfl)
                                           (Tropic.Op.subRow q7 q3 q12)
                                         have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q14 _ (@Tropic.spot_intro q7 q15 7 q14 11 rfl rfl) q12 _ (@Tropic.spot_intro q7 q15 8 q12 11 rfl rfl) _ _
                                           (@Tropic.spot_intro q7 q15 9 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ q12))) _ q38
                                         have q40 := Tropic.spot_intro q7 q15 9 (Tropic.Step.zero q7) 11 rfl rfl
                                         have q41 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
                                         have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q40 q41)
                                         have q45 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
                                         have q59 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                         have q60 := @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3) q59
                                         have q66 := fun (q1 : ¬0 < q4) => have q48 := (fun (q46 : ¬Tropic.Good q7 true true q12) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ q4) (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q12) q46)) :);
                                           have q49 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q15 8 q12 11 rfl rfl) (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 9))
                                           (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q40 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q15 _ q14 _
                                           (@Tropic.Lin.radd q7 q15 q14 _ (Tropic.spot_intro q7 q15 7 q14 11 rfl rfl) q12 _ (Tropic.spot_intro q7 q15 8 q12 11 rfl rfl) _ _ q40 (@Tropic.Op.subRow q7 _ q12))) _ q50 :); have q53 := (fun
                                           (q44 : ¬Tropic.Good q7 true false q14) => Tropic.Lin.finish q7 q15 true q14 false (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q7 q15 7 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) q51 0 (@Tropic.checked q7 q15 _ 11 rfl rfl) q44 :); have q55 := (fun (q43 : Tropic.Promo q7 false q3 q14) =>
                                           Tropic.Step.promo_sign _ _ _ _ q43 (Classical.byContradiction q53) :); have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 7 q14 11 rfl rfl) q55 :); have q62 := (fun
                                           (q37 : ¬Tropic.Promo q7 true q3 q13) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 11 rfl rfl) q37 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                           (Nat.pow 11 7)) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q57 :); (Tropic.Lin.finish q7 q15 true q3 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q15 2 q3 11 rfl rfl)
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
                                           (Tropic.Lin.plus _ _ _ _ _ q42 _ q58) 0 (@Tropic.checked q7 q15 _ 11 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :);
                                           have q64 := (Tropic.Step.cmp_link _ q21 _ _ q63 (Tropic.Step.cmp_z _ _ _ _ q10) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                           (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q36 q64 _ (@Tropic.Mag.plus q7 q15 q8 _ (@Tropic.Mag.strong q7 q15 q8 _ q9 _ (Tropic.spot_intro q7 q15 1 q9 11 rfl rfl) q3 _
                                           (Tropic.spot_intro q7 q15 2 q3 11 rfl rfl) q10 q11) _ (@Tropic.Mag.weak q7 q15 q8 q21 q3 _ (Tropic.spot_intro q7 q15 2 q3 11 rfl rfl) q13 _ (Tropic.spot_intro q7 q15 0 q13 11 rfl rfl) q63
                                           (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q7 q8))) (@Tropic.checked q7 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :)
                                         exact Classical.byContradiction q66)
end Params

theorem Chassis.free_red₂ (z : Chassis) {p A} (hp : z.Has p) (U : z.C.Zone A) :
    (z.red₂ p U).obj.Free (2*z.B) U.dim :=
  z.Q.free_red hp _

namespace Sheets

section
variable {plain : Bool} (z : Sheets plain)

theorem free_V₂_dim {p} (hp : z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.V x).dim := by
  let D : (z.red₂ p (z.v x)).obj.Sub := ⟨z.den₂ p, bot_le, z.den₂_le p x⟩
  have d : D.obj.Free (2*z.B) z.den.dim := by
    change (z.den₂ p).obj.Free (2*z.B) _
    rw [← z.red_den p]
    exact z.free_red₂ hp _
  exact (Obj.Sub.free_obj.mp d).quo (z.free_red₂ hp _)

theorem free_Vy_dim {p} (hp : z.Has p) (x) :
    (z.Vy x p).Free z.B (z.V x).dim :=
  (z.free_V₂_dim hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2 + z.B ≤ 2*z.B by linarith [z.B_pos])

theorem slice_surj (x p) : (z.slice x p).Surjective :=
  Obj.Sub.proj_surjective _

end
variable (z : Sheets true)

theorem free_V₂' {p} (hp : z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.v x).dim :=
  z.free_red₂ hp _

theorem free_Vy' {p} (hp : z.Has p) (x) :
    (z.Vy x p).Free z.B (z.v x).dim :=
  (z.free_V₂' hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2 + z.B ≤ 2*z.B by linarith [z.B_pos])

end Sheets
end OAI.NumberTheory.RankCircuits.Square
