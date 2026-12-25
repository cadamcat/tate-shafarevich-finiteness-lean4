-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Heat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF OAI.NumberTheory.RankCircuits.HX.Obj
theorem share_compl {p : HPrime} {a b} (r : SliceOK p a b) (G : Scale) :
    G.res (share p b (a*p.num)) = 1 - G.res (share p a b) := by
  rw [eq_sub_iff_add_eq',← Scale.res_add (r.share_mod _) (r.compl.share_mod _),
    (SliceOK.shell p r.1).add r.pos,SliceOK.share_shell p r.1,Scale.res_one]

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {p : HPrime} (hp : z.Has p) {x a b : ℝˢ}
include u hp

set_option maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem small_heat (hx : z.Slim x) (r : SliceOK p a b) (short : b ≤ 2*a)
    {h} (h₀ : 0 < h) (h₁ : h ≤ 1) (hh : 0 < z.G.res h) :
    z.heat p x (z.bind U p x) a b / z.B +
      z.heat p 1 ((z.bind U p 1).roll (z.B-z.G.res h)) a b / z.G.res h ≤
      (z.mass U * z.G.res (x+1+h)) * z.G.res (share p a b) := by
  have hwx := z.slim_width hx
  have hy : z.Width (x+1) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toParams
                                 let q3 := x + 1
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.one q6
                                 have q10 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) 2 x 7 rfl rfl
                                 have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) 0 q7 7 rfl rfl
                                 have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) 1 q3 7 rfl rfl
                                 have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                                 have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                 have q15 := Tropic.Lin.ofGood _ _ true q7 false _ _ q10 (@And.left _ _ hwx)
                                 have q18 := fun (q9 : ¬Tropic.Promo q6 true q7 q3) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q16) 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                                     (Tropic.Step.pos_one q6) :)
                                 have q20 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.sign_cover _ _ q8)
                                 let q23 := Tropic.Step.two q6
                                 let q24 := q2.toSettings
                                 have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q23 (Scale.v q24.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                 have q26 := Tropic.Step.cmp_link q6 (Scale.v q24.sharp) (Scale.v q24.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q25)
                                 have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
                                 have q31 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                 have q36 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q18)
                                 have q43 := fun (q1 : ¬Params.Width q2 q3) => have q22 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q21 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                   (Classical.byContradiction q20) q4 :); (q1 q21 :) :); have q33 := (fun (q28 : Tropic.Cmp q6 q23 q3 q7) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 q28 (Tropic.Step.cmp_link _ q23 _ _ q29 q26)
                                   (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2))) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q22 q26 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :) :); have q38 := (fun
                                   (q27 : ¬Tropic.Cmp q6 q23 q3 x) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q33) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q27) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ q13) _ q34 :); (Tropic.Lin.finish q6
                                   ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q35 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q36 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38)
                                   (Tropic.Step.cmp_link _ q23 _ _ q29 q26) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (@And.right _ _ hwx) q39 (@Tropic.Mag.rootMark q6 _) :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _
                                   (@Tropic.Mag.weak q6 _ _ q23 q3 _ q12 x _ q10 (Classical.byContradiction q38) (Tropic.Step.cmp_link _ q23 _ _ q29 q26) (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2)))) :);
                                   have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) q22 q26 _ q41 (@Tropic.checked q6 _ _ 7 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q42 :)
                                 exact Classical.byContradiction q43)
  have one : z.Width 1 := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                              have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                              let q13 := q2.toSettings
                              have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                              have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                              have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                              have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1)
                                (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                              exact Classical.byContradiction q19)
  let w := x+1+h
  have hw : z.Width w := by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := x + 1 + h
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Tropic.Step.one q6
                                       let q10 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x)) (Tropic.fork q6 3 (fun h => x + 1) (Tropic.fork q6 4
                                         (fun h_1 => h) fun h_1 => Tropic.Op.sub q6 h q7)) }
                                       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 (x + 1) 15 rfl rfl) (@Eq.refl (NSA.Obj.El
                                         (fixed ℝ)) (x + 1))
                                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 3 (x + 1) 15 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 h 15 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q3 15 rfl rfl) rfl
                                       have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                       have q14 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q10 2 x 15 rfl rfl) (@And.left _ _ hwx)
                                       have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q13) (Tropic.Pack.spot (Nat.pow 15 2)) q14
                                       have q18 := fun (q16 : ¬Tropic.Good q6 true false h) => @Iff.mp (0 < h) (¬Tropic.Good q6 true true h) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) h) h₀ (Tropic.Step.sign_cover _ _ q16)
                                       have q19 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q10 4 h 15 rfl rfl) (Classical.byContradiction q18)
                                       let q23 := Tropic.Step.two q6
                                       let q24 := q2.toSettings
                                       have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q23 (Scale.v q24.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                       have q28 := fun (q22 : Tropic.Good q6 true true q7) => have q26 := (Tropic.Step.sign_zero q6 q7 (@And.left _ _ one) q22 :);
                                         (Tropic.Step.cmp_link q6 (Scale.v q24.sharp) (Scale.v q24.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q25) q26 :)
                                       have q30 := fun (q9 : ¬Tropic.Promo q6 true q7 q3) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 15 rfl rfl) q9 :); have q21 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.spot (Nat.pow 15 4)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q20 :);
                                         (Tropic.Lin.finish q6 q10 true q7 true (Tropic.Pack.spot (Nat.pow 15 0)) (@Tropic.spot_intro q6 _ 0 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q21) 0 (@Tropic.checked q6 q10 _ 15 rfl rfl) q28 :)
                                       have q32 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.sign_cover _ _ q8)
                                       have q36 := Tropic.Lin.rzPlus _ _ _ q11 _ (@Tropic.Lin.rzPlus q6 q10 _ q12 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 5 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) h _
                                         (Tropic.spot_intro q6 q10 4 h 15 rfl rfl) (@Tropic.Op.subRow q6 h q7)))
                                       have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                                       have q39 := Tropic.Step.cmp_link _ q23 _ _ q38 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _ (@Settings.on_sharp q24)) (Tropic.Step.cmp_z _ _ _ _ q25))
                                       have q47 := Tropic.spot_intro q6 q10 5 (Tropic.Op.sub q6 h q7) 15 rfl rfl
                                       have q48 := @Iff.mp (h ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 h q7)) (Tropic.Op.leSub q6 h q7) h₁
                                       have q50 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q30)
                                       have q57 := fun (q1 : ¬Params.Width q2 q3) => have q34 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q33 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                         (Classical.byContradiction q32) q4 :); (q1 q33 :) :); have q42 := (fun (q37 : Tropic.Cmp q6 q23 q3 q7) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 15 rfl rfl) _ _
                                         (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) q37 q39 (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2))) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) _ _
                                         (Tropic.spot_intro q6 q10 1 q3 15 rfl rfl) q34 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _ (@Settings.on_sharp q24)) (Tropic.Step.cmp_z _ _ _ _ q25)) _ q40
                                         (@Tropic.checked q6 q10 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) q42 :);
                                         have q44 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q43 2 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q36) _ q44 :);
                                         have q52 := (fun (q35 : ¬Tropic.Cmp q6 q23 q3 x) => have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 2 x 15 rfl rfl) q35 :); have q49 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q47 q48) :); (Tropic.Lin.finish q6 q10 true q3 true
                                         (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q10 1 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                         (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q49) 0 (@Tropic.checked q6 q10 _ 15 rfl rfl) q50 :) :);
                                         have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q39 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 2 x 15 rfl rfl) _ _
                                         (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) (@And.right _ _ hwx) q53 (@Tropic.Mag.rootMark q6 _) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.weak q6 q10 _ q23 q3 _
                                         (Tropic.spot_intro q6 q10 1 q3 15 rfl rfl) x _ (Tropic.spot_intro q6 q10 2 x 15 rfl rfl) (Classical.byContradiction q52) q39 (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2)))) :);
                                         have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 15 rfl rfl) q34 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _
                                         (@Settings.on_sharp q24)) (Tropic.Step.cmp_z _ _ _ _ q25)) _ q55 (@Tropic.checked q6 q10 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :)
                                       exact Classical.byContradiction q57)
  rcases r.2.1.eq_or_lt with rfl|lt
  · rw [z.heat_zero hp hwx _ r.1,z.heat_zero hp one _ r.1,zero_div,zero_div,add_zero]
    exact mul_nonneg (mul_nonneg (z.mass_nonneg U) (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := z.toParams
                                                        let q3 := q2.toSettings
                                                        let q4 := q3.G
                                                        let q5 := x + 1 + h
                                                        let q6 := Scale.res q4 q5
                                                        have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                        let q10 := Scale.v q4
                                                        let q11 := Tropic.Step.one q9
                                                        let q13 := Scale.R.val q6
                                                        let q14 := q5 - q13
                                                        let q16 := q3.bar
                                                        let q17 := Scale.v q3.h
                                                        let q18 := Tropic.Op.sub q9 h q11
                                                        let q19 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q5) fun h => x)) (Tropic.fork q9 3
                                                                                           (fun h => q16) (Tropic.fork q9 4 (fun h => q17) fun h => Tropic.Step.cost q9 q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q10)
                                                          (Tropic.fork q9 7 (fun h => Tropic.Step.cost q9 q10) fun h => q14)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x + 1) fun h_1 => h) (Tropic.fork q9 11 (fun h => q13) fun h =>
                                                          q18))) }
                                                        have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 9 (x + 1) 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 10 h 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl)
                                                          (@Eq.refl (Hy ℝ) q5)
                                                        have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 8 q14 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 11 q13 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl)
                                                          (Tropic.Op.subRow q9 q5 q13)
                                                        have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                                                        have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ x _ (@Tropic.spot_intro q9 _ 2 x 15 rfl rfl) q11 _ (@Tropic.spot_intro q9 _ 0 q11 15 rfl rfl) _ _
                                                          (@Tropic.spot_intro q9 _ 9 _ 15 rfl rfl) rfl)) _ q22
                                                        have q28 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q9 q19 2 x 15 rfl rfl) (@And.left _ _ hwx)
                                                        have q31 := fun (q29 : ¬Tropic.Good q9 true false h) => @Iff.mp (0 < h) (¬Tropic.Good q9 true true h) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) h) h₀ (Tropic.Step.sign_cover _ _ q29)
                                                        have q32 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q19 10 h 15 rfl rfl) (Classical.byContradiction q31)
                                                        have q37 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (Params.bigger q2)) q16 q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                                        let q39 := Scale.v q3.r
                                                        have q41 := fun (q36 : Tropic.Good q9 true true q11) => have q38 := (Tropic.Step.sign_zero q9 q11 (@And.left _ _ one) q36 :);
                                                          (Tropic.Step.cmp_link q9 q39 q16 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q37) q38 :)
                                                        have q45 := Tropic.Step.cmp_link q9 q39 q16 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                        let q46 := Tropic.Step.two q9
                                                        have q55 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q9 q19 _ (@Tropic.Lin.rzNeg q9 q19 _ (@Tropic.Lin.radd q9 q19 x _ (Tropic.spot_intro q9 q19 2 x 15 rfl rfl) q11 _
                                                          (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 9 (x + 1) 15 rfl rfl) rfl)) _ (Tropic.Lin.rzNeg _ _ _ q20))
                                                        have q56 := Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.spot (Nat.pow 15 2)) q28
                                                        have q60 := fun (q54 : ¬Tropic.Promo q9 true q11 q5) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl) q54 :);
                                                          have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q57 :);
                                                          (Tropic.Lin.finish q9 q19 true q11 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))
                                                             (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
                                                             (Tropic.Lin.plus _ _ _ _ _ q56 _ q58) 0 (@Tropic.checked q9 q19 _ 15 rfl rfl) q41 :)
                                                        have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
                                                        have q72 := @Iff.mp (h ≤ 1) (Tropic.Good q9 true true q18) (Tropic.Op.leSub q9 h q11) h₁
                                                        have q73 := Tropic.Lin.ofGood _ _ _ h _ _ _ (Tropic.spot_intro q9 q19 12 q18 15 rfl rfl) q72
                                                        have q76 := @Iff.mp (0 < h) (¬Tropic.Good q9 true true h) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) h) h₀
                                                        have q78 := fun (q70 : ¬Tropic.Cmp q9 q46 h q11) => have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) q70 :);
                                                          have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q73 :);
                                                          have q75 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q19 _ h _ (@Tropic.Lin.radd q9 q19 q18 _ (@Tropic.spot_intro q9 q19 12 q18 15 rfl rfl) q11 _
                                                          (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) h _ (Tropic.spot_intro q9 q19 10 h 15 rfl rfl) (@Tropic.Op.subRow q9 h q11))) _ q74 :);
                                                          (Tropic.Lin.finish q9 q19 true h true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q9 q19 10 h 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) q75 0 (@Tropic.checked q9 q19 _ 15 rfl rfl) q76 :)
                                                        have q81 := fun (q79 : Tropic.Good q9 false false h) => @Iff.mp (0 < h) (¬Tropic.Good q9 true true h) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) h) h₀
                                                          (Tropic.Step.of_zero q9 h true q79)
                                                        have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 10 h 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) (Classical.byContradiction q78) q81
                                                          (Tropic.Mag.twoMark q9 q10)
                                                        have q87 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q60)
                                                        let q91 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 (Scale.v (Params.d q2))) q39) q17
                                                        have q92 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q91)
                                                        have q93 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q92)
                                                        have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 3 q16 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                          (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.rightMark q9 q91 _ q39 q92)
                                                        have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 3 q16 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                          (@Params.gaps_d q2))) q45 _ q97 (@Tropic.checked q9 q19 _ 15 rfl rfl)
                                                        have q99 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        have q100 := @Iff.mp _ (¬Tropic.Cmp q9 q39 q17 q11) (@Iff.refl _) (And.left (And.right q99))
                                                        have q101 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl)
                                                        have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q101) _ (@Tropic.Mag.plus q9 q19 q91 _ (@Tropic.Mag.marked q9 q19 q91 q17 _ (@Tropic.spot_intro q9 q19 5 _ 15 rfl rfl)
                                                          (@Tropic.Mag.rightMark q9 q91 _ q17 (Tropic.Mag.rootMark q9 q91))) _ (@Tropic.Mag.weak q9 q19 q91 q46 q17 _ (Tropic.spot_intro q9 q19 4 q17 15 rfl rfl) _ _
                                                          (@Tropic.spot_intro q9 q19 5 _ 15 rfl rfl) (@Tropic.Step.cost_lb q9 q17) (@Tropic.Step.cmp_z q9 q39 q17 q11 q100) (Tropic.Mag.twoMark q9 q91)))
                                                        have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 4 q17 15 rfl rfl) q100 q45 _ q102
                                                          (@Tropic.checked q9 q19 _ 15 rfl rfl)
                                                        have q105 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q19 7 _ 15 rfl rfl) (@Tropic.Mag.leftMark q9 q91 q10 _ (Tropic.Mag.leftMark _ _ _ _ q92))
                                                        have q106 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q10 q11) (@Iff.refl _) (@And.right _ _ (And.right q99))
                                                        have q107 := Tropic.spot_intro q9 q19 7 (Tropic.Step.cost q9 q10) 15 rfl rfl
                                                        have q108 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q19 6 q10 15 rfl rfl) _ _ q107 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q106)
                                                          (Tropic.Mag.twoMark q9 q91)
                                                        have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q101) _ (Tropic.Mag.plus _ _ _ _ q105 _ q108)
                                                        have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 6 q10 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                          (And.right q99))) q45 _ q109 (@Tropic.checked q9 q19 _ 15 rfl rfl)
                                                        have q112 := fun (q1 : ¬0 ≤ q6) => have q25 := (fun (q24 : Tropic.Good q9 true false q13) => q1 (@Iff.mpr _ _ (@RTrop.le q4 _ q6) q24) :);
                                                          have q26 := (Tropic.Lin.ofGood _ _ true q11 true _ _ (Tropic.spot_intro q9 q19 11 q13 15 rfl rfl) (Tropic.Step.sign_cover _ _ q25) :); have q27 := (Tropic.Lin.plus _ _ _ _ _
                                                          (Tropic.Lin.ofZero _ _ true q11 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q26 :); have q43 := (fun (q15 : ¬Tropic.Promo q9 true q11 q14) =>
                                                          have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q19 8 q14 15 rfl rfl) q15 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q32
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q28 _ q34 :);
                                                          (Tropic.Lin.finish q9 q19 true q11 true (Tropic.Pack.spot (Nat.pow 15 0)) (@Tropic.spot_intro q9 _ 0 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q35) 0 (@Tropic.checked q9 q19 _ 15 rfl rfl) q41 :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _
                                                          (Classical.byContradiction q43) :); have q47 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 8 q14 15 rfl rfl) q44 q45
                                                          (Tropic.Mag.twoMark q9 q10) :); have q49 := (fun (q12 : ¬Tropic.Cmp q9 q10 q11 q14) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 8 q14 15 rfl rfl) _ _
                                                          (@Tropic.spot_intro q9 _ 0 q11 15 rfl rfl) q12 (Tropic.Step.cmp_link _ q46 _ _ q44 q45) _ q47 (@Tropic.checked q9 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :);
                                                          have q51 := (fun (q7 : Tropic.Cmp q9 q10 q5 q11) => @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q5) q7)
                                                          (Classical.byContradiction q49) :); have q64 := (fun (q53 : Tropic.Cmp q9 q46 q5 q11) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl) _ _
                                                          (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) q53 (Tropic.Step.cmp_link _ q46 _ _ q61 q45) (Tropic.Mag.twoMark q9 q10) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl) q51 q45 _ q62 (@Tropic.checked q9 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :);
                                                          have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q19 _ q5 _
                                                          (@Tropic.Lin.rzPlus q9 q19 _ (@Tropic.Lin.radd q9 q19 x _ (Tropic.spot_intro q9 q19 2 x 15 rfl rfl) q11 _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 9
                                                          (x + 1) 15 rfl rfl) rfl) _ q20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q65 :); have q84 := (fun (q68 : Tropic.Cmp q9 q46 q5 h) =>
                                                          have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 10 h 15 rfl rfl) q68 (Tropic.Step.cmp_link _ q46 _ _ q61 q45)
                                                          (Tropic.Mag.twoMark q9 q10) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl) q51 q45 _
                                                          (Tropic.Mag.plus _ _ _ _ q69 _ q82) (@Tropic.checked q9 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                          (Tropic.spot_intro q9 q19 10 h 15 rfl rfl) q84 :); have q89 := (fun (q52 : ¬Tropic.Cmp q9 q46 q5 x) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                          (Tropic.spot_intro q9 q19 2 x 15 rfl rfl) q52 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q67 (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 15 10))) q85 :); (Tropic.Lin.finish q9 q19 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))
                                                          (Tropic.Lin.plus _ _ _ _ _ q66 _ q86) 0 (@Tropic.checked q9 q19 _ 15 rfl rfl) q87 :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89)
                                                          (Tropic.Step.cmp_link _ q46 _ _ q61 q45) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 0 q11 15 rfl rfl)
                                                          (@And.right _ _ hwx) q90 q93 :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 x 15 rfl rfl)
                                                          (Classical.byContradiction q89) (Tropic.Step.cmp_link _ q46 _ _ q61 q45) (Tropic.Mag.twoMark q9 q91) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q5 15 rfl rfl) q51 q45 _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) (@Tropic.checked q9 q19 _ 15 rfl rfl) :);
                                                          have q104 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q98) q103 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q104 q110) :)
                                                        exact Classical.byContradiction q112)))
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 := z.toSettings
           let q3 := q2.G
           let q4 := share p a a
           let q5 := Scale.res q3 q4
           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
           let q9 := Scale.v q3
           let q10 := Tropic.Step.one q8
           let q12 := Scale.R.val q5
           let q13 := q4 - q12
           let q15 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q12
           let q16 : (Tropic.Basis q8) := { base := 9, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q4) fun h => q15)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q12) fun h => Tropic.Step.zero q8)
             (Tropic.fork q8 5 (fun h => q13) fun h => Tropic.Op.sub q8 q4 q10)) }
           have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 5 q13 9 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q12 9 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q4 9 rfl rfl) (Tropic.Op.subRow q8 q4 q12)
           have q18 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q8 q16 1 q4 9 rfl rfl) (SliceOK.share_nonneg r)
           let q30 := Tropic.Step.two q8
           have q39 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.bigger z.toParams)) q2.bar q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger _))
           have q40 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q39)
           have q44 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q15 _ (Tropic.spot_intro q8 q16 2 q15 9 rfl rfl) q12 _ (Tropic.spot_intro q8 q16 3 q12 9 rfl rfl) _ _
             (@Tropic.spot_intro q8 q16 4 _ 9 rfl rfl) (@Tropic.Op.subRow q8 _ q12)))
           have q45 := Tropic.spot_intro q8 q16 4 (Tropic.Step.zero q8) 9 rfl rfl
           have q59 := Tropic.spot_intro q8 q16 6 (Tropic.Op.sub q8 q4 q10) 9 rfl rfl
           have q60 := @Iff.mp (q4 ≤ 1) (Tropic.Good q8 true true (Tropic.Op.sub q8 q4 q10)) (Tropic.Op.leSub q8 q4 q10) (SliceOK.share_le r)
           have q70 := fun (q1 : ¬0 ≤ q5) => have q23 := (fun (q22 : Tropic.Good q8 true false q12) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ q5) q22) :); have q25 := (fun (q14 : ¬Tropic.Promo q8 true q12 q13) =>
             have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q16 5 q13 9 rfl rfl) q14 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 1)) q18 (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 9 5))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q17) _ q20 :); (Tropic.Lin.finish q8 q16 true q12 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q8 _ 3 q12 9 rfl rfl)
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q21 0 (@Tropic.checked q8 q16 _ 9 rfl rfl) q23 :) :); have q26 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25) :); have q29 := (fun
             (q27 : Tropic.Good q8 false false q12) => have q28 := (@Iff.mpr _ (Tropic.Good q8 true false q12) (@RTrop.le q3 0 q5) (Tropic.Step.of_zero q8 q12 false q27) :); (q1 q28 :) :); have q35 := (fun (q32 : @Eq (NSA.Obj.El (fixed ℝ))
             (@Scale.R.val q3 0) q12) => have q33 := (Tropic.Step.of_zero q8 q12 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q12) q32) :); have q34 := (@Iff.mpr _ (Tropic.Good q8 true false q12) (@RTrop.le q3 0 q5) q33 :); (q1 q34 :) :);
             have q36 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 0 q5) (Iff.mpr (@Iff.refl _) q35) :); have q38 := (fun (q31 : ¬Tropic.Cmp q8 q9 q10 q15) => @Iff.mp _ (¬¬Grow q9 1 q15) (@Iff.refl _) q36 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
             have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 q15 9 rfl rfl) (Classical.byContradiction q38) q40 (Tropic.Mag.rootMark q8 q9) :);
             have q42 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q16 3 q12 9 rfl rfl) _ _ (Tropic.spot_intro q8 q16 5 q13 9 rfl rfl) q26 q29 (Tropic.Mag.twoMark q8 q9) :); have q48 := (Tropic.Step.cmp_link _ _ _ _
             (Classical.byContradiction q38) q40 :); have q50 := (fun (q43 : ¬Tropic.Cmp q8 q30 q15 q12) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q16 3 q12 9 rfl rfl) q43 :);
             have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ false q15 true _ _ q45 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q46 :); (Tropic.Lin.finish q8 q16 false q15 true
             (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q8 q16 2 q15 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3)))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 0
             (@Tropic.checked q8 q16 _ 9 rfl rfl) q48 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 2 q15 9 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q12 9 rfl rfl) (Classical.byContradiction q50) q48
             (Tropic.Mag.twoMark q8 q9) :); have q52 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q42 _ q51) :); have q54 := (fun (q11 : ¬Tropic.Cmp q8 q9 q10 q13) => have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (@Tropic.spot_intro q8 _ 5 q13 9 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 0 q10 9 rfl rfl) q11 (Tropic.Step.cmp_link _ q30 _ _ q26 q29) _ q52 (@Tropic.checked q8 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :);
             have q56 := (fun (q6 : Tropic.Cmp q8 q9 q4 q10) => @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) q6) (Classical.byContradiction q54) :); have q65 := (fun
             (q63 : Tropic.Good q8 true true q4) => have q64 := (Tropic.Step.sign_zero q8 q4 (SliceOK.share_nonneg r) q63 :); (Tropic.Step.cmp_z _ _ _ _ q56 q64 :) :); have q67 := (fun (q57 : ¬Tropic.Cmp q8 q30 q4 q10) =>
             have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 0 q10 9 rfl rfl) q57 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q58 (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q59 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q16 _ q4 _ (@Tropic.Lin.radd q8 q16 _ _
             (@Tropic.spot_intro q8 q16 6 _ 9 rfl rfl) q10 _ (Tropic.spot_intro q8 q16 0 q10 9 rfl rfl) q4 _ (Tropic.spot_intro q8 q16 1 q4 9 rfl rfl) (@Tropic.Op.subRow q8 q4 q10))) _ q61 :); (Tropic.Lin.finish q8 q16 true q4 true
             (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q8 q16 1 q4 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) q62 0 (@Tropic.checked q8 q16 _ 9 rfl rfl) q65 :) :);
             have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q4 9 rfl rfl) _ _ (Tropic.spot_intro q8 q16 0 q10 9 rfl rfl) (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.twoMark q8 q9) :);
             have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 9 rfl rfl) q56 q40 _ q68 (@Tropic.checked q8 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :)
           exact Classical.byContradiction q70))
  obtain ⟨k,s,sa,sb,bnd,ex,e,mu⟩ :=
    z.recenter hp r lt short (w := w) (by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     let q4 := Tropic.Step.one q3
                                                     have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x) fun h => q4) (Tropic.fork q3 2 (fun h => x + 1) (Tropic.fork q3 3 (fun h_1 => h)
                                                       fun h_1 => x + 1 + h)) }) 0 x 11 rfl rfl
                                                     have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x) fun h => q4) (Tropic.fork q3 2 (fun h => x + 1) (Tropic.fork q3 3 (fun h_1 => h)
                                                       fun h_1 => x + 1 + h)) }) 1 q4 11 rfl rfl
                                                     have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x) fun h => q4) (Tropic.fork q3 2 (fun h => x + 1) (Tropic.fork q3 3 (fun h_1 => h)
                                                       fun h_1 => x + 1 + h)) }) 2 (x + 1) 11 rfl rfl
                                                     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (x + 1))
                                                     have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ q7 h _ (@Tropic.spot_intro q3 _ 3 h 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) rfl)
                                                     have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                     have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (@And.left _ _ hx)
                                                     have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 11 0)) q11
                                                     have q15 := fun (q13 : ¬Tropic.Good q3 true false h) => @Iff.mp (0 < h) (¬Tropic.Good q3 true true h) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) h) h₀ (Tropic.Step.sign_cover _ _ q13)
                                                     have q16 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x) fun h => q4) (Tropic.fork q3 2 (fun h => x + 1) (Tropic.fork q3 3 (fun h_1 => h)
                                                       fun h_1 => x + 1 + h)) }) 3 h 11 rfl rfl
                                                     have q17 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 (Classical.byContradiction q15)
                                                     have q20 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x) fun h => q4) (Tropic.fork q3 2 (fun h => x + 1) (Tropic.fork q3 3 (fun h_1 => h)
                                                       fun h_1 => x + 1 + h)) }) 4 (x + 1 + h) 11 rfl rfl
                                                     have q24 := fun (q1 : ¬0 < x + 1 + h) => have q19 := (fun (q18 : ¬Tropic.Good q3 true true (x + 1 + h)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q18) :);
                                                       have q21 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q20 (Classical.byContradiction q19) :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q17 (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 4))) q21 :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x) fun h => q4) (Tropic.fork q3 2 (fun h => x + 1)
                                                                                                     (Tropic.fork q3 3 (fun h_1 => h) fun h_1 => x + 1 + h)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q22) 0
                                                                                                     (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                     exact Classical.byContradiction q24)) (by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                                                                                          let q2 := z.toParams
                                                                                                          let q3 := Params.ledge q2
                                                                                                          let q4 := q3 ^ 2
                                                                                                          have q5 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                          let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                          let q8 := Scale.v (Params.basic q2)
                                                                                                          let q9 := Tropic.Step.one q7
                                                                                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3 q9) (@Iff.refl _) q5
                                                                                                          let q11 := Tropic.Step.two q7
                                                                                                          let q12 := q2.toSettings
                                                                                                          let q13 := Scale.v q12.G
                                                                                                          have q14 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q13 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                                          have q15 := Tropic.Step.cmp_link q7 (Scale.v q12.sharp) q13 q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _)))
                                                                                                            (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                                                          let q16 := Tropic.Op.sub q7 (x + 1 + h) q4
                                                                                                          let q17 := Tropic.Op.sub q7 x q3
                                                                                                          let q18 := Tropic.Op.sub q7 h q9
                                                                                                          let q19 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q3)
                                                                                                                                             (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => x) fun h => x + 1))) (Tropic.fork q7 6
                                                                                                            (Tropic.fork q7 5 (fun h_1 => h) fun h_1 => x + 1 + h) (Tropic.fork q7 7 (fun h => q16) (Tropic.fork q7 8 (fun h => q17) fun h =>
                                                                                                            q18))) }
                                                                                                          have q20 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _
                                                                                                            (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                          have q21 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                                                                          have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q16 _
                                                                                                            (@Tropic.spot_intro q7 q19 7 q16 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _ _
                                                                                                            (@Tropic.spot_intro q7 q19 6 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ q4))) _ (@Tropic.Lin.rzPlus q7 q19 _
                                                                                                            (@Tropic.Lin.radd q7 q19 q17 _ (@Tropic.spot_intro q7 q19 8 q17 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) x _
                                                                                                            (@Tropic.spot_intro q7 q19 3 x 23 rfl rfl) (@Tropic.Op.subRow q7 x q3)) _ (@Tropic.Lin.radd q7 q19 q18 _
                                                                                                            (@Tropic.spot_intro q7 q19 9 q18 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) h _
                                                                                                            (@Tropic.spot_intro q7 q19 5 h 23 rfl rfl) (@Tropic.Op.subRow q7 h q9)))
                                                                                                          have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 x _
                                                                                                            (@Tropic.spot_intro q7 q19 3 x 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) _ _
                                                                                                            (@Tropic.spot_intro q7 q19 4 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 4 _ 23 rfl rfl) h _
                                                                                                            (@Tropic.spot_intro q7 q19 5 h 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 6 _ 23 rfl rfl) rfl)) _ q23
                                                                                                          have q26 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) _ _
                                                                                                            (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) q10 q15
                                                                                                          have q29 := fun (q27 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _
                                                                                                            (@Tropic.Step.pow_zero_link q7 q3 q4 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)) q27)
                                                                                                          have q33 := fun (q25 : Tropic.Cmp q7 q11 q4 q9) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                            (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) q25 q29 (Tropic.Mag.twoMark q7 q8) :);
                                                                                                            have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q19 q8 _ (@Tropic.Mag.ofUnit q7 q19 q8 _ (@Tropic.Mag.ofOne q7 q19 _
                                                                                                            (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl))) _ q21) _ (Tropic.Mag.plus _ _ _ _ q26 _ q30) :);
                                                                                                            have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) _ _
                                                                                                            (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) q10 q15 _ q31 (@Tropic.checked q7 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
                                                                                                          have q34 := Tropic.Lin.ofSmall q7 q19 true q4 true q9 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) q33
                                                                                                          have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q34 2
                                                                                                          have q43 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 x q3) (@And.right _ _ hx)
                                                                                                          have q44 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 8 q17 23 rfl rfl) q43
                                                                                                          have q45 := @Iff.mp (h ≤ 1) (Tropic.Good q7 true true q18) (Tropic.Op.leSub q7 h q9) h₁
                                                                                                          have q46 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 9 q18 23 rfl rfl) q45
                                                                                                          have q47 := Tropic.Lin.plus q7 q19 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q44 (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 23 9))) q46
                                                                                                          have q51 := fun (q49 : Tropic.Good q7 true true q4) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _
                                                                                                            (@Tropic.Step.pow_zero_link q7 q3 q4 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)) (@Tropic.Step.sign_zero q7 q4
                                                                                                            (@Tropic.Step.pow_even q7 q3 q4 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)) q49))
                                                                                                          have q58 := fun (q1 : ¬x + 1 + h ≤ q4) => have q41 := (fun (q39 : ¬Tropic.Good q7 true false q16) => q1 (@Iff.mpr _ _
                                                                                                            (@Tropic.Op.leSub q7 _ q4) (@Tropic.Step.sign_cover q7 q16 q39)) :); have q42 := (Tropic.Lin.ofGood q7 q19 true q4 false q16
                                                                                                            (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q7 q19 7 q16 23 rfl rfl) (Classical.byContradiction q41) :);
                                                                                                            have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q42 _ q47 :); have q53 := (fun
                                                                                                            (q22 : ¬Tropic.Promo q7 true q4 q3) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                            (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) q22 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                            (Nat.pow 23 1))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q24) _ q37 :);
                                                                                                            (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl)
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                            (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                            (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                                                                                            (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                            (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                            (Nat.pow 23 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
                                                                                                            (Tropic.Lin.plus _ _ _ _ _ q38 _ q48) 0 (@Tropic.checked q7 q19 _ 23 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                            (Classical.byContradiction q53) :); have q55 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _ _
                                                                                                            (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) q54 q29 (Tropic.Mag.twoMark q7 q8) :); have q56 := (Tropic.Mag.plus _ _ _ _
                                                                                                            (@Tropic.Mag.ofUnit q7 _ q8 _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 23 rfl rfl))) _
                                                                                                            (Tropic.Mag.plus _ _ _ _ q21 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                                                                                                            (@Tropic.spot_intro _ _ 1 q3 23 rfl rfl) q10 q15 _ q56 (@Tropic.checked q7 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :)
                                                                                                          exact Classical.byContradiction q58))
  obtain ⟨m,D,di,df,cap,d⟩ :=
    u.capacity hp ex e hw (by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toParams
                                         let q3 := Params.loft q2
                                         let q4 := q3 ^ 2
                                         have q5 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                         let q8 := Params.ledge q2
                                         let q9 := Tropic.Step.one q7
                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3 q9) (@Iff.refl _) q5
                                         let q11 := Tropic.Step.two q7
                                         let q12 := q2.toSettings
                                         let q13 := Scale.v q12.G
                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q13 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                         have q15 := Tropic.Step.cmp_link q7 (Scale.v q12.sharp) q13 q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q14)
                                         let q16 := Tropic.Op.sub q7 (x + 1 + h) q4
                                         let q17 := Tropic.Op.sub q7 x q8
                                         let q18 := Tropic.Op.sub q7 h q9
                                         let q19 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q4)) (Tropic.fork q7 3 (fun h =>
                                                                            Tropic.Step.cost q7 q8) (Tropic.fork q7 4 (fun h => q8) fun h => x))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => x + 1) (Tropic.fork q7 7 (fun h_1 => h)
                                           fun h_1 => x + 1 + h)) (Tropic.fork q7 9 (fun h => q16) (Tropic.fork q7 10 (fun h => q17) fun h => q18))) }
                                         have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl)
                                         have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q20) 2
                                         have q22 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.Step.cmp_z _ _ _ _ q10)
                                         have q23 := Tropic.Mag.negUnit q7 q19 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) q22
                                         have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 3 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q8)
                                         have q25 := Tropic.Mag.ofUnit q7 q19 q8 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) q23
                                         have q26 := Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q25 _ q24)
                                         have q27 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                         have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.basic q2)) q8 q9) (@Iff.refl _) q27
                                         have q29 := Tropic.spot_intro q7 q19 3 (Tropic.Step.cost q7 q8) 23 rfl rfl
                                         have q30 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q19 4 q8 23 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q7 q8)
                                         have q31 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) q10 q15
                                         have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q16 _ (@Tropic.spot_intro q7 q19 9 q16 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _ _
                                           (@Tropic.spot_intro q7 q19 8 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ q4))) _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q17 _ (@Tropic.spot_intro q7 q19 10 q17 23 rfl rfl) q8 _
                                           (Tropic.spot_intro q7 q19 4 q8 23 rfl rfl) x _ (@Tropic.spot_intro q7 q19 5 x 23 rfl rfl) (@Tropic.Op.subRow q7 x q8)) _ (@Tropic.Lin.radd q7 q19 q18 _
                                           (@Tropic.spot_intro q7 q19 11 q18 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) h _ (@Tropic.spot_intro q7 q19 7 h 23 rfl rfl) (@Tropic.Op.subRow q7 h q9)))
                                         have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 x _ (@Tropic.spot_intro q7 q19 5 x 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) _ _
                                           (@Tropic.spot_intro q7 q19 6 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 6 _ 23 rfl rfl) h _ (@Tropic.spot_intro q7 q19 7 h 23 rfl rfl) _ _
                                           (@Tropic.spot_intro q7 q19 8 _ 23 rfl rfl) rfl)) _ q33
                                         have q38 := fun (q36 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q3 q4 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)) q36)
                                         have q40 := Tropic.Mag.ofUnit q7 q19 q8 (Tropic.Pack.spot (Nat.pow 23 0)) q20
                                         have q43 := fun (q35 : Tropic.Cmp q7 q11 q4 q9) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) q35 q38
                                           (Tropic.Mag.twoMark q7 q8) :); have q41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q25) _ (Tropic.Mag.plus _ _ _ _ q31 _ q39) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 23 rfl rfl) q10 q15 _ q41 (@Tropic.checked q7 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
                                         have q44 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 0 q9 23 rfl rfl) q43
                                         have q45 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q44 2
                                         have q53 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 x q8) (@And.right _ _ hx)
                                         have q54 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 10 q17 23 rfl rfl) q53
                                         have q55 := @Iff.mp (h ≤ 1) (Tropic.Good q7 true true q18) (Tropic.Op.leSub q7 h q9) h₁
                                         have q56 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 11 q18 23 rfl rfl) q55
                                         have q57 := Tropic.Lin.plus q7 q19 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q56
                                         have q61 := fun (q59 : Tropic.Good q7 true true q4) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q3 q4 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4))
                                           (@Tropic.Step.sign_zero q7 q4 (@Tropic.Step.pow_even q7 q3 q4 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)) q59))
                                         have q68 := fun (q1 : ¬x + 1 + h ≤ q4) => have q48 := (fun (q46 : ¬Tropic.Good q7 true false q16) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q4) (@Tropic.Step.sign_cover q7 q16 q46)) :);
                                           have q49 := (Tropic.Lin.ofGood q7 q19 true q4 false q16 (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q19 9 q16 23 rfl rfl) (Classical.byContradiction q48) :);
                                           have q50 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.spot (Nat.pow 23 9)) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q34) _ q50 :); have q63 := (fun
                                           (q32 : ¬Tropic.Promo q7 true q4 q8) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q8 23 rfl rfl) q32 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 23 4))) q52 _ q57 :); (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q58) 0 (@Tropic.checked q7 q19 _ 23 rfl rfl) q61 :) :);
                                           have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q65 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q19 2 q4 23 rfl rfl) _ _
                                           (Tropic.spot_intro q7 q19 4 q8 23 rfl rfl) q64 q38 (Tropic.Mag.twoMark q7 q8) :); have q66 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q31 _ q65) :);
                                           have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 23 rfl rfl) q10 q15 _ (Tropic.Mag.plus _ _ _ _ q26 _ q66)
                                           (@Tropic.checked q7 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
                                         exact Classical.byContradiction q68))
  let f y := (z.arc p y a b).comp (z.cut p w y)
  have xw : x ≤ w := by unfold w; linarith only [h₀]
  have yw : x+1 ≤ w := by unfold w; linarith only [h₀]
  have dx : D ≤ (f x).ker := by
    have gap : z.bar * s.b ≤ 1/2 := by
      have p₂ : 0 < 2*z.bar := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q3 := z.bar
                                   let q4 := 2 * q3
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   have q7 := Tropic.Op.scaleMul q6 2 q3 q4 1 2 rfl (Tropic.Op.castRow q6 2)
                                   have q8 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q4) fun h => q3 }) 0 q4 7 rfl rfl
                                   have q9 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q4) fun h => q3 }) 1 q3 7 rfl rfl
                                   have q10 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ q7)
                                   have q15 := And.right (And.right (Settings.gaps z.toSettings))
                                   have q16 := @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (And.left q15)
                                   have q17 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q4) fun h => q3 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 1)
                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 7 1))) 2))) 7 rfl rfl
                                   have q19 := fun (q1 : ¬0 < q4) => have q12 := (fun (q11 : ¬Tropic.Good q6 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q4) q11) :); have q13 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8
                                     (Classical.byContradiction q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q13 :);
                                     (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q4) fun h => q3 }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 7 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) q14 1 q17 q16 :)
                                   exact Classical.byContradiction q19)
      rw [← one_div, le_div_iff₀ p₂] at bnd
      linarith only [bnd]
    have j := d x z.bar hwx xw (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.bar
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    have q6 := And.right (And.right (Settings.gaps z.toSettings))
                                    have q8 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (And.left q6) (Tropic.Step.sign_cover _ _ q3)
                                    have q9 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q8)
                                    exact Classical.byContradiction q9)) le_rfl (by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                                                                               let q2 := z.toSettings
                                                                                               let q3 := q2.G
                                                                                               let q4 := q2.bar
                                                                                               let q5 := q4 * Slot.b s
                                                                                               let q6 := x + q5
                                                                                               let q7 := Scale.res q3 q6
                                                                                               let q8 := x + 1 + h
                                                                                               let q9 := Scale.res q3 q8
                                                                                               have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                               let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                                                               have q12 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                                                                               let q13 := Scale.R.val q7
                                                                                               let q14 := Scale.R.val q9
                                                                                               let q15 := Tropic.Op.sub q11 q13 q14
                                                                                               have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                               let q17 := Tropic.Op.inv q11 2
                                                                                               let q18 := Tropic.Step.one q11
                                                                                               let q19 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                                               let q20 := Tropic.Op.sub q11 q5 q19
                                                                                               let q21 := q6 - q13
                                                                                               let q22 := q8 - q14
                                                                                               let q23 := HB.b (Slot.I s)
                                                                                               let q24 := Tropic.Op.sub q11 q23 (HB.a (Slot.I s))
                                                                                               let q25 := Tropic.Op.sub q11 q23 (2 * Slot.a s)
                                                                                               let q26 := Tropic.Op.sub q11 h q18
                                                                                               let q27 := Scale.v q2.h
                                                                                               let q28 := Scale.v q3
                                                                                               let q29 : (Tropic.Basis q11) := { base := 33, env := Tropic.fork q11 12 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q15)
                                                                                                                                   (Tropic.fork q11 1 (fun h => q14) fun h => q13)) (Tropic.fork q11 3 (fun h => q17) (Tropic.fork q11 4
                                                                                                                                   (fun h => q18) fun h => q19))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q20) (Tropic.fork q11 7
                                                                                                                                   (fun h => q5) fun h => x)) (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q6) fun h => q21)
                                                                                                                                   (Tropic.fork q11 11 (fun h => x + 1) fun h_1 => h)))) (Tropic.fork q11 19 (Tropic.fork q11 15
                                                                                                 (Tropic.fork q11 13 (fun h => q8) (Tropic.fork q11 14 (fun h => q22) fun h => Tropic.Op.sub q11 q14 q13)) (Tropic.fork q11 17
                                                                                                 (Tropic.fork q11 16 (fun h => q24) fun h => HB.a (Slot.I s)) (Tropic.fork q11 18 (fun h => q23) fun h => 2 * Slot.a s))) (Tropic.fork q11 22
                                                                                                 (Tropic.fork q11 20 (fun h => q25) (Tropic.fork q11 21 (fun h => q26) fun h => q4)) (Tropic.fork q11 24 (Tropic.fork q11 23 (fun h => q27)
                                                                                                 fun h => Tropic.Step.cost q11 q27) (Tropic.fork q11 25 (fun h => q28) fun h => Tropic.Step.cost q11 q28)))) }
                                                                                               have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ q12
                                                                                               have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q29 0 q15 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 1 q14 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) (Tropic.Op.subRow q11 q13 q14)
                                                                                               have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ (Tropic.Lin.rzNeg _ _ _ q30)
                                                                                               have q33 := Tropic.Op.scaleMul _ _ _ q19 _ _ (Tropic.Op.divRow q11 q18 2) (Tropic.Op.oneRow q11)
                                                                                               have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q29 5 q19 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl) _ _ q33
                                                                                               have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q29 6 q20 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 5 q19 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 7 q5 33 rfl rfl) (Tropic.Op.subRow q11 q5 q19)
                                                                                               have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ q35
                                                                                               have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 7 q5 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) rfl
                                                                                               have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.radd q11 q29 q21 _
                                                                                                 (@Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) q13 _ (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q6 _
                                                                                                 (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) (@Tropic.Op.subRow q11 q6 q13)))
                                                                                               have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q29 14 q22 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 1 q14 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) (Tropic.Op.subRow q11 q8 q14)
                                                                                               have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.radd q11 q29 _ _ (@Tropic.spot_intro q11 q29 11 _ 33 rfl rfl) h _
                                                                                                 (@Tropic.spot_intro q11 q29 12 h 33 rfl rfl) q8 _ (@Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) rfl)) _ q39
                                                                                               have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.radd q11 q29 x _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) q18 _
                                                                                                 (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 11 _ 33 rfl rfl) rfl)) _ q40
                                                                                               have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q36) _ (Tropic.Lin.rzPlus _ _ _ q38 _ q41)
                                                                                               have q44 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q11 q29 _ (@Tropic.Lin.radd q11 q29 _ _
                                                                                                 (@Tropic.spot_intro q11 q29 15 _ 33 rfl rfl) q13 _ (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q14 _
                                                                                                 (Tropic.spot_intro q11 q29 1 q14 33 rfl rfl) (@Tropic.Op.subRow q11 q14 q13)) _ q31)
                                                                                               have q54 := @Iff.mp _ (Tropic.Good q11 true true q20) (Tropic.Op.leSub q11 q5 q19) gap
                                                                                               have q55 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q11 q29 6 q20 33 rfl rfl) q54
                                                                                               let q59 := Tropic.Step.zero q11
                                                                                               have q61 := fun (q58 : ¬Tropic.Good q11 true false h) => @Iff.mp (0 < h) (¬Tropic.Good q11 true true h) (Tropic.Op.ltNot q11 q59 h) h₀
                                                                                                 (Tropic.Step.sign_cover _ _ q58)
                                                                                               have q62 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q11 q29 12 h 33 rfl rfl) (Classical.byContradiction q61)
                                                                                               have q65 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q11 q29 _ (@Tropic.Lin.rzNeg q11 q29 _ q37) _ (@Tropic.Lin.radd q11 q29 q21 _
                                                                                                 (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) q13 _ (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q6 _
                                                                                                 (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) (@Tropic.Op.subRow q11 q6 q13)))
                                                                                               let q67 := Tropic.Step.two q11
                                                                                               have q72 := fun (q70 : Tropic.Good q11 false false q17) => Tropic.Op.scalePos _ _ _ _ q12 (Tropic.Step.of_zero _ _ true q70)
                                                                                               have q79 := Tropic.checked q11 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2)
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 4)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 3))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) 1))) 33 rfl rfl
                                                                                               have q81 := fun (q75 : ¬Tropic.Cmp q11 q67 q18 q17) => have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                 (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl) q75 :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 3))) q76 2 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q29 _ q18 _ q30) _ q77 :);
                                                                                                 (Tropic.Lin.finish q11 q29 true q18 true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 4)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) 2)) q78 0 q79 (Tropic.Step.pos_one q11) :)
                                                                                               have q82 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q4 q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                                               let q83 := Scale.v q2.r
                                                                                               have q84 := Tropic.Step.cmp_link q11 q83 q4 q18 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q82)
                                                                                               have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl)
                                                                                                 (Classical.byContradiction q81) q84 (Tropic.Mag.twoMark q11 q28)
                                                                                               have q98 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) (@And.left _ _ hwx)
                                                                                               have q102 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q29 21 q26 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 12 h 33 rfl rfl) (Tropic.Op.subRow q11 h q18)
                                                                                               have q103 := Tropic.Lin.rzPlus _ _ _ q102 _ (@Tropic.Lin.rzPlus q11 q29 _ (@Tropic.Lin.radd q11 q29 x _
                                                                                                 (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) q18 _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _
                                                                                                 (@Tropic.spot_intro q11 q29 11 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q29 _ _ (@Tropic.spot_intro q11 q29 11 _ 33 rfl rfl) h _
                                                                                                 (Tropic.spot_intro q11 q29 12 h 33 rfl rfl) q8 _ (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) rfl))
                                                                                               have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.radd q11 q29 x _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) q18 _
                                                                                                 (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 11 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q11 q29 _
                                                                                                 (@Tropic.Lin.radd q11 q29 _ _ (@Tropic.spot_intro q11 q29 11 _ 33 rfl rfl) h _ (Tropic.spot_intro q11 q29 12 h 33 rfl rfl) q8 _
                                                                                                 (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) rfl))
                                                                                               have q107 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ q106
                                                                                               have q108 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q107) (Tropic.Pack.spot (Nat.pow 33 8)) q98
                                                                                               have q112 := fun (q105 : ¬Tropic.Promo q11 true q17 q8) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) q105 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) q62
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q109 :);
                                                                                                 (Tropic.Lin.finish q11 q29 true q17 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2)
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 4)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))))) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q110) 1
                                                                                                    (@Tropic.checked q11 q29 _ 33 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q12) :)
                                                                                               have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
                                                                                               have q121 := @Iff.mp (h ≤ 1) (Tropic.Good q11 true true q26) (Tropic.Op.leSub q11 h q18) h₁
                                                                                               have q122 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q11 q29 21 q26 33 rfl rfl) q121
                                                                                               have q124 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q112)
                                                                                               let q128 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q28 (Scale.v (Params.d z.toParams))) q83) q27
                                                                                               have q129 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q128)
                                                                                               have q130 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q129)
                                                                                               have q134 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 22 q4 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl)
                                                                                                 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q82) (@Tropic.Mag.rightMark q11 q128 _ q83 q129)
                                                                                               have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 22 q4 33 rfl rfl)
                                                                                                 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q84 _ q134 (@Tropic.checked q11 q29 _ 33 rfl rfl)
                                                                                               have q136 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl)
                                                                                               have q137 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q29 24 _ 33 rfl rfl) (@Tropic.Mag.rightMark q11 q128 _ q27
                                                                                                 (Tropic.Mag.rootMark q11 q128))
                                                                                               have q138 := @Iff.mp _ (¬Tropic.Cmp q11 q83 q27 q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                                               have q139 := Tropic.spot_intro q11 q29 24 (Tropic.Step.cost q11 q27) 33 rfl rfl
                                                                                               have q140 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q11 q29 23 q27 33 rfl rfl) _ _ q139 (Tropic.Step.cost_lb q11 q27)
                                                                                                 (Tropic.Step.cmp_z _ _ _ _ q138) (Tropic.Mag.twoMark q11 q128)
                                                                                               have q141 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q128 _ q136) _ (Tropic.Mag.plus _ _ _ _ q137 _ q140)
                                                                                               have q142 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 23 q27 33 rfl rfl)
                                                                                                 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q84 _ q141 (@Tropic.checked q11 q29 _ 33 rfl rfl)
                                                                                               have q144 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q29 26 _ 33 rfl rfl) (@Tropic.Mag.leftMark q11 q128 q28 _
                                                                                                 (Tropic.Mag.leftMark _ _ _ _ q129))
                                                                                               have q145 := @Iff.mp _ (¬Tropic.Cmp q11 q27 q28 q18) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                                               have q146 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q11 q29 25 q28 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 26 _ 33 rfl rfl)
                                                                                                 (Tropic.Step.cost_lb q11 q28) (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Mag.twoMark q11 q128)
                                                                                               have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q128 _ q136) _ (Tropic.Mag.plus _ _ _ _ q144 _ q146)
                                                                                               have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 25 q28 33 rfl rfl)
                                                                                                 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q84 _ q147 (@Tropic.checked q11 q29 _ 33 rfl rfl)
                                                                                               have q150 := fun (q100 : ¬Tropic.Cmp q11 q28 q8 q18) => have q116 := (fun (q104 : Tropic.Cmp q11 q67 q8 q18) =>
                                                                                                 have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) q104
                                                                                                 (Tropic.Step.cmp_link _ q67 _ _ q113 q72) (Tropic.Mag.twoMark q11 q28) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) q100 q84 _ q114
                                                                                                 (@Tropic.checked q11 q29 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :) :); have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                 (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) q116 :); have q118 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 4))) q117 2 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q103) _ q118 :); have q126 := (fun
                                                                                                 (q101 : ¬Tropic.Cmp q11 q67 q8 x) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) q101 :);
                                                                                                 have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q120 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 21))) q122 :); (Tropic.Lin.finish q11 q29 true q8 true (Tropic.Pack.spot (Nat.pow 33 13))
                                                                                                 (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 13)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) 2)) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21)))))
                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q119 _ q123) 0 (@Tropic.checked q11 q29 _ 33 rfl rfl) q124 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                 (Classical.byContradiction q126) (Tropic.Step.cmp_link _ q67 _ _ q113 q72) :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) (@And.right _ _ hwx) q127 q130 :);
                                                                                                 have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl)
                                                                                                 (Classical.byContradiction q126) (Tropic.Step.cmp_link _ q67 _ _ q113 q72) (Tropic.Mag.twoMark q11 q128) :);
                                                                                                 have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 13 q8 33 rfl rfl) q100 q84 _ (Tropic.Mag.plus _ _ _ _ q131 _ q132) (@Tropic.checked q11 q29 _ 33 rfl rfl) :);
                                                                                                 have q143 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q135) q142 :);
                                                                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q148) :)
                                                                                               have q151 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) (Classical.byContradiction q150)
                                                                                               have q152 := @Iff.mp _ (¬Tropic.Cmp q11 q28 q18 q22) (@Iff.refl _) q151
                                                                                               have q155 := fun (q99 : Tropic.Promo q11 true q17 q22) => have q153 := (Tropic.Step.cmp_link _ q67 _ _
                                                                                                 (Tropic.Step.promo_cmp _ _ _ _ q99) q72 :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 14 q22 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) q152 q153 _ (@Tropic.Mag.plus q11 q29 q28 _ (@Tropic.Mag.weak q11 q29 q28 q67 q17 _
                                                                                                 (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl) q22 _ (Tropic.spot_intro q11 q29 14 q22 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q99) q72
                                                                                                 (Tropic.Mag.twoMark q11 q28)) _ q85) (@Tropic.checked q11 q29 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :)
                                                                                               have q156 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q29 14 q22 33 rfl rfl) q155
                                                                                               have q157 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q156
                                                                                               have q158 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q98 _ q157
                                                                                               have q166 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) (@And.left _ _ hwx)
                                                                                               have q172 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.radd q11 q29 q24 _
                                                                                                 (Tropic.spot_intro q11 q29 16 q24 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 17 _ 33 rfl rfl) q23 _
                                                                                                 (@Tropic.spot_intro q11 q29 18 q23 33 rfl rfl) (@Tropic.Op.subRow q11 q23 _))) 2
                                                                                               have q173 := Tropic.spot_intro q11 q29 19 (2 * Slot.a s) 33 rfl rfl
                                                                                               have q174 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q29 20 q25 33 rfl rfl) _ _ q173 _ _ (Tropic.spot_intro q11 q29 18 q23 33 rfl rfl)
                                                                                                 (Tropic.Op.subRow q11 q23 (2 * Slot.a s))
                                                                                               have q175 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.rscale q11 q29 _ _
                                                                                                 (@Tropic.spot_intro q11 q29 19 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 17 _ 33 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ _ _ 1 2 rfl
                                                                                                 (Tropic.Op.castRow q11 2)))) _ q174
                                                                                               have q176 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q172 _ q175)
                                                                                               have q178 := @Iff.mp _ (Tropic.Good q11 true true q25) (Tropic.Op.leSub q11 q23 (2 * Slot.a s)) (Params.b_le s)
                                                                                               have q179 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q11 q29 20 q25 33 rfl rfl) q178
                                                                                               have q183 := fun (q181 : Tropic.Good q11 true true q24) => Iff.mp (Tropic.Op.ltNot q11 (HB.a (Slot.I s)) q23) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                                                 (@Tropic.Op.leSub q11 q23 _) q181)
                                                                                               have q185 := fun (q171 : ¬Tropic.Promo q11 true q24 q23) => have q177 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 18 q23 33 rfl rfl) q171 :); have q180 := (Tropic.Lin.plus q11 q29 true q24 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 18))) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) q179 :);
                                                                                                 (Tropic.Lin.finish q11 q29 true q24 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q11 q29 16 q24 33 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
                                                                                                    (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 17)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 19)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Lin.plus _ _ _ _ _ q176 _ q180) 1
                                                                                                    (@Tropic.checked q11 q29 _ 33 rfl rfl) q183 :)
                                                                                               have q186 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q185)
                                                                                               have q190 := fun (q187 : Tropic.Good q11 false false q24) => have q188 := (@Iff.mpr _ (Tropic.Good q11 true true q24) (Tropic.Op.leSub q11 q23
                                                                                                 (HB.a (Slot.I s))) (Tropic.Step.of_zero _ _ true q187) :); (Iff.mp (Tropic.Op.ltNot q11 (HB.a (Slot.I s)) q23) (HB.lt (Slot.I s)) q188 :)
                                                                                               have q192 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                               have q194 := fun (q191 : ¬Tropic.Good q11 true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q11 true true q4) (Tropic.Op.ltNot q11 q59 q4) q192
                                                                                                 (Tropic.Step.sign_cover _ _ q191)
                                                                                               have q197 := fun (q195 : ¬Tropic.Good q11 true false q23) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q185)
                                                                                                 (Tropic.Step.sign_cover _ _ q195)
                                                                                               have q198 := Tropic.Step.prod_sign q11 q4 q23 q5 rfl false false (Classical.byContradiction q194) (Classical.byContradiction q197)
                                                                                               have q200 := fun (q170 : Tropic.Good q11 true true q5) => Tropic.Step.prod_nz q11 q4 q23 q5 rfl (Tropic.Step.cmp_z _ _ _ _ q82)
                                                                                                 (Tropic.Step.cmp_link _ q67 _ _ q186 q190) (Tropic.Step.sign_zero _ _ q198 q170)
                                                                                               have q202 := fun (q165 : ¬Tropic.Cmp q11 q67 q5 q6) => have q167 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                 (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) q165 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q166
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q29 _ q5 _
                                                                                                 (@Tropic.Lin.rzNeg q11 q29 _ q37)) _ q168 :); (Tropic.Lin.finish q11 q29 true q5 true (Tropic.Pack.spot (Nat.pow 33 7))
                                                                                                                                                  (Tropic.spot_intro q11 q29 7 q5 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot
                                                                                                                                                  (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus
                                                                                                                                                  (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                                  (Nat.pow 33 9))))) q169 0 (@Tropic.checked q11 q29 _ 33 rfl rfl) q200 :)
                                                                                               have q203 := Tropic.Step.prod_nz q11 q4 q23 q5 rfl (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Step.cmp_link _ q67 _ _ q186 q190)
                                                                                               have q204 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q203
                                                                                               have q221 := Tropic.Lin.ofGood _ _ true q21 false _ _ (Tropic.spot_intro q11 q29 8 x 33 rfl rfl) (@And.left _ _ hwx)
                                                                                               have q222 := Tropic.Lin.ofGood _ _ _ q21 false _ _ (Tropic.spot_intro q11 q29 7 q5 33 rfl rfl) q198
                                                                                               have q223 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q221 (Tropic.Pack.spot (Nat.pow 33 7)) q222
                                                                                               have q232 := fun (q1 : ¬q7 < q9) => have q47 := (fun (q45 : ¬Tropic.Op.le q11 q14 q13) => q1 (@Iff.mpr _ _ (@RTrop.lt q3 q7 q9) (@Iff.mpr _ _
                                                                                                 (@Tropic.Op.ltNot q11 q13 q14) q45)) :); have q48 := (@Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q14 q13))
                                                                                                 (Tropic.Op.leSub q11 q14 q13) (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
                                                                                                 (@Tropic.spot_intro q11 q29 15 _ 33 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 15))) q49 :); have q52 := (fun (q43 : ¬Tropic.Good q11 true false q15) => Tropic.Lin.finish q11 q29 true q15 false
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q11 q29 0 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) q50 0 (@Tropic.checked q11 q29 _ 33 rfl rfl) q43 :);
                                                                                                 have q53 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q11 q29 0 q15 33 rfl rfl) (Classical.byContradiction q52) :);
                                                                                                 have q56 := (Tropic.Lin.plus q11 q29 true q17 (Tropic.Pack.spot (Nat.pow 33 0)) q53 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 6))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q42) _ q56 :); have q94 := (fun
                                                                                                 (q92 : Tropic.Promo q11 false q17 q15) => Tropic.Step.promo_sign _ _ _ _ q92 (Classical.byContradiction q52) :);
                                                                                                 have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q29 0 q15 33 rfl rfl) q94 :); have q160 := (fun
                                                                                                 (q90 : ¬Tropic.Promo q11 true q17 q13) => have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q90 :);
                                                                                                 have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) q91 (Tropic.Pack.spot (Nat.pow 33 0)) q95 :);
                                                                                                 have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q29 _ q17 _ (@Tropic.Lin.rzPlus q11 q29 _ q32 _ q41)) _ q96 :);
                                                                                                 (Tropic.Lin.finish q11 q29 true q17 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 4)) 1)))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.spot (Nat.pow 33 0))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 14)))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q158) 1 (@Tropic.checked q11 q29 _ 33 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q12) :) :);
                                                                                                 have q161 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q160) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) (@Scale.R.mod q3 q7)
                                                                                                 (Tropic.Step.cmp_link _ q67 _ _ q161 q72) (Tropic.Mag.rootMark q11 q28) :); have q227 := (fun (q63 : Tropic.Promo q11 false q17 q21) =>
                                                                                                 have q73 := (Tropic.Step.cmp_link _ q67 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63) q72 :); have q74 := (Tropic.Mag.weak _ _ _ q67 _ _
                                                                                                 (Tropic.spot_intro q11 q29 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q63) q72
                                                                                                 (Tropic.Mag.twoMark q11 q28) :); have q87 := (fun (q69 : ¬Tropic.Cmp q11 q28 q18 q21) => have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) q69 q73 _ (Tropic.Mag.plus _ _ _ _ q74 _ q85)
                                                                                                 (@Tropic.checked q11 q29 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :); have q89 := (fun (q68 : Tropic.Cmp q11 q28 q6 q18) => @Iff.mp _
                                                                                                 (¬Tropic.Cmp q11 q28 q18 q21) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q6) q68) (Classical.byContradiction q87) :);
                                                                                                 have q207 := (fun (q164 : Tropic.Cmp q11 q67 q6 q13) => have q205 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q164 q204 (Tropic.Mag.twoMark q11 q28) :);
                                                                                                 have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _
                                                                                                 (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) q89 q84 _ (Tropic.Mag.plus _ _ _ _ q162 _ q205) (@Tropic.checked q11 q29 _ 33 rfl rfl) :);
                                                                                                 (Tropic.Mag.finish _ _ q206 :) :); have q208 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q207 :);
                                                                                                 have q213 := (fun (q163 : ¬Tropic.Cmp q11 q67 q6 q21) => have q209 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                 (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) q163 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 2))) q208 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q209 :); have q211 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                 (@Tropic.Lin.ofZero q11 q29 _ q6 _ (@Tropic.Lin.radd q11 q29 q21 _ (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) q13 _
                                                                                                 (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q6 _ (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) (@Tropic.Op.subRow q11 q6 q13))) _ q210 :);
                                                                                                 (Tropic.Lin.finish q11 q29 false q6 true (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 10))))) q211 0 (@Tropic.checked q11 q29 _ 33 rfl rfl) q204 :) :); have q214 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) (Classical.byContradiction q213) q204
                                                                                                 (Tropic.Mag.twoMark q11 q28) :); have q218 := (fun (q66 : Tropic.Cmp q11 q67 q21 q13) => have q215 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q66 q73 (Tropic.Mag.twoMark q11 q28) :);
                                                                                                 have q216 := (Tropic.Mag.plus _ _ _ _ q162 _ (Tropic.Mag.plus _ _ _ _ q214 _ q215) :); have q217 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                 (Tropic.spot_intro q11 q29 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q11 q29 9 q6 33 rfl rfl) q89 q84 _ q216
                                                                                                 (@Tropic.checked q11 q29 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q217 :) :); have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                 (Tropic.spot_intro q11 q29 2 q13 33 rfl rfl) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 2))) q219 :); have q225 := (fun (q64 : ¬Tropic.Good q11 true false q21) => Tropic.Lin.finish q11 q29 true q21 false
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 2)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Lin.plus _ _ _ _ _ q220 _ q223) 0
                                                                                                 (@Tropic.checked q11 q29 _ 33 rfl rfl) q64 :); (Tropic.Step.promo_sign _ _ _ _ q63 (Classical.byContradiction q225) :) :);
                                                                                                 have q228 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q29 10 q21 33 rfl rfl) q227 :); have q229 := (Tropic.Lin.plus _ _ _ _
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 10)) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q156 :); have q230 := (Tropic.Lin.plus _ _ _ _
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 12)) q62 _ q229 :);
                                                                                                 (Tropic.Lin.finish q11 q29 true q17 true (Tropic.Pack.spot (Nat.pow 33 3)) (@Tropic.spot_intro _ _ 3 _ 33 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 33 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 33 13)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 33 14)))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q230) 0 (@Tropic.checked q11 q29 _ 33 rfl rfl)
                                                                                                    (Tropic.Op.scalePos _ _ _ _ q12) :)
                                                                                               exact Classical.byContradiction q232))
    rw [sa,sb,z.arc_shift hp hwx r.1,
      show z.G.res z.bar = z.B by rfl,
      (z.free_Vy_dim hp _).kill, Hom.image_le] at j
    exact j
  have dy : (f (x+1)).image D ≤ (z.Vy (x+1) p).rollKer (z.B-z.G.res h) := by
    have bg : s.b ≤ 1/2 := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Tropic.Step.two q4
                               let q6 := z.toSettings
                               let q7 := Tropic.Step.one q4
                               have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                               have q9 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                               let q10 := q6.bar
                               let q11 := 2 * q10
                               let q12 := Tropic.Op.inv q4 2
                               let q13 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q10) (Tropic.fork q4 2 (fun h => q11) fun h => q11⁻¹)) (Tropic.fork q4 5
                                 (Tropic.fork q4 4 (fun h => q12) fun h => 1 / 2) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) (1 / 2)) (Tropic.fork q4 7 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                 (Slot.I s)) q11⁻¹))) }
                               have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 0 q7 13 rfl rfl)
                               have q15 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v q6.u) _ q14) 2
                               have q17 := Tropic.Op.scaleMul q4 2 q10 q11 1 2 rfl (Tropic.Op.castRow q4 2)
                               have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q13 2 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) _ _ q17
                               have q21 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q6)))
                               have q22 := @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) q21
                               have q24 := fun (q16 : ¬Tropic.Promo q4 true q10 q11) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q11 13 rfl rfl) q16 :); have q20 := (Tropic.Lin.plus _ _ _ _ _
                                 (Tropic.Lin.ofZero _ _ true q10 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q19 :);
                                 (Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 13 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q20 1 (@Tropic.checked q4 q13 _ 13 rfl rfl) q22 :)
                               have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                               have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q6.u) q10 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q6))
                               have q27 := Tropic.Step.cmp_link _ q5 _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q26)
                               have q28 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q13 2 q11 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 3 _ 13 rfl rfl) rfl q27
                               have q29 := Tropic.Mag.ofUnit _ _ (Scale.v q6.u) _ (Tropic.Mag.negUnit _ _ _ q28)
                               have q31 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q7 2) (Tropic.Op.oneRow q4)
                               have q32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q13 5 (1 / 2) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q12 13 rfl rfl) _ _ q31
                               have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 6 _ 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 5 (1 / 2) 13 rfl rfl) _ _
                                 (@Tropic.spot_intro q4 q13 7 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 8 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 3 _ 13 rfl rfl) _ _
                                 (@Tropic.spot_intro q4 q13 7 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                               have q34 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                               have q41 := Tropic.spot_intro q4 q13 8 (Tropic.Op.sub q4 (HB.b (Slot.I s)) q11⁻¹) 13 rfl rfl
                               have q42 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I s)) q11⁻¹)) (@Tropic.Op.leSub q4 _ _) bnd
                               have q44 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                               have q49 := fun (q47 : Tropic.Good q4 false false q12) => Tropic.Op.scalePos _ _ _ _ q44 (Tropic.Step.of_zero _ _ true q47)
                               have q55 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 13 0)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) 1))) 13 rfl rfl
                               have q57 := fun (q51 : ¬Tropic.Cmp q4 q5 q7 q12) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 4 q12 13 rfl rfl) q51 :); have q53 := (Tropic.Lin.times _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q52 2 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q7 _ (@Tropic.Lin.rscale q4 q13 q12 _
                                 (Tropic.spot_intro q4 q13 4 q12 13 rfl rfl) q7 _ (Tropic.spot_intro q4 q13 0 q7 13 rfl rfl) 2 1 q44)) _ q53 :);
                                 (Tropic.Lin.finish q4 q13 true q7 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q13 0 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 4)) 2)
                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) 2)) q54 0 q55 (Tropic.Step.pos_one q4) :)
                               have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q12 13 rfl rfl) (Classical.byContradiction q57) q9 (Tropic.Mag.twoMark q4 (Scale.v q6.u))
                               have q62 := fun (q1 : ¬Slot.b s ≤ 1 / 2) => have q37 := (fun (q35 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) (1 / 2))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _)
                                 (@Tropic.Step.sign_cover q4 _ q35)) :); have q38 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q4 q13 6 _ 13 rfl rfl) (Classical.byContradiction q37) :);
                                 have q39 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.spot (Nat.pow 13 6)) q38 :); have q46 := (fun (q30 : ¬Tropic.Cmp q4 q5 q12 q11⁻¹) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                 (@Tropic.spot_intro q4 q13 3 _ 13 rfl rfl) q30 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                                 (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q41 q42) :); (Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q13 4 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q43) 0 (@Tropic.checked q4 q13 _ 13 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q44) :) :);
                                 have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q12 13 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 (q11⁻¹) 13 rfl rfl) (Classical.byContradiction q46) q49 (Tropic.Mag.twoMark q4
                                 (Scale.v q6.u)) :); have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q13 _ q5 q10 _ (Tropic.spot_intro q4 q13 1 q10 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 2 q11 13 rfl rfl) q25
                                 (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q4 _)) _ (Tropic.Mag.plus _ _ _ _ q50 _ q58) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q29) _ q59 :);
                                 have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) q9 _ q60
                                 (@Tropic.checked q4 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                               exact Classical.byContradiction q62)
    have half := mul_le_mul_of_nonneg_left bg h₀.le
    have j := d (x+1) h hy yw h₀.le (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toSettings
                                         let q3 := q2.bar
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.two q5
                                         let q7 := Scale.v q2.G
                                         let q8 := Tropic.Step.one q5
                                         have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                         have q10 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) q7 q8 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                         let q12 := Tropic.Op.sub q5 h q3
                                         let q13 := Tropic.Op.sub q5 h q8
                                         let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q3) (Tropic.fork q5 2 (fun h => q12) (Tropic.fork q5 3 (fun h_1 => h) fun h => q13)) }
                                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 h 11 rfl rfl) (Tropic.Op.subRow q5 h q3)
                                         have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 h 11 rfl rfl) (Tropic.Op.subRow q5 h q8)
                                         have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                         have q24 := @Iff.mp (h ≤ 1) (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 h q8) h₁
                                         have q25 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q24
                                         have q27 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                         have q28 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q27
                                         let q31 := Scale.v q2.u
                                         have q32 := @Iff.mp _ (¬Tropic.Cmp q5 q31 q3 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                         have q35 := fun (q1 : ¬h ≤ q3) => have q22 := (fun (q20 : ¬Tropic.Good q5 true false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 h q3) (@Tropic.Step.sign_cover q5 q12 q20)) :);
                                           have q23 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q22) :); have q26 := (Tropic.Lin.plus q5 q14 true q3 (Tropic.Pack.spot
                                           (Nat.pow 11 2)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q25 :); have q30 := (fun (q11 : ¬Tropic.Cmp q5 q6 q3 q8) => have q18 := (Tropic.Lin.ofSmall q5 q14 true q3 true q8
                                           (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl) q11 :); have q19 := (@Tropic.Lin.plus.{0} q5 q14 true q3 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.ofZero _ _ true q3 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 11 0))) q18 :); (Tropic.Lin.finish q5 q14 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q26) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q28 :) :);
                                           have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q8 11 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32)
                                           (Tropic.Mag.twoMark q5 q31) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                           (@And.right _ _ (@Settings.on_u q2))) q10 _ q33 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :)
                                         exact Classical.byContradiction q35)) (by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := z.toSettings
                                                                                              let q3 := q2.G
                                                                                              let q4 := x + 1
                                                                                              let q5 := h * Slot.b s
                                                                                              let q6 := q4 + q5
                                                                                              let q7 := Scale.res q3 q6
                                                                                              let q8 := q4 + h
                                                                                              let q9 := Scale.res q3 q8
                                                                                              have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                                                              let q13 := Scale.v q3
                                                                                              let q14 := Tropic.Step.one q12
                                                                                              let q16 := Scale.R.val q9
                                                                                              let q17 := q8 - q16
                                                                                              let q19 := q2.bar
                                                                                              let q20 := Scale.v q2.h
                                                                                              let q21 := Scale.R.val (Scale.res q3 h)
                                                                                              let q22 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q21
                                                                                              let q23 := Scale.R.val q7
                                                                                              let q24 := Tropic.Op.sub q12 q23 q16
                                                                                              let q25 := Tropic.Step.zero q12
                                                                                              let q26 := h - q21
                                                                                              let q27 := q6 - q23
                                                                                              let q28 := HB.b (Slot.I s)
                                                                                              let q29 := Tropic.Op.sub q12 q28 (HB.a (Slot.I s))
                                                                                              have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                              let q31 := Tropic.Op.sub q12 q28 (2 * Slot.a s)
                                                                                              let q32 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                                              let q33 := h * q32
                                                                                              let q34 := Tropic.Op.sub q12 q5 q33
                                                                                              let q35 := Tropic.Op.sub q12 h q14
                                                                                              let q36 : (Tropic.Basis q12) := { base := 49, env := Tropic.fork q12 13 (Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q14)
                                                                                                                                  (Tropic.fork q12 1 (fun h => q8) fun h => q4)) (Tropic.fork q12 4 (Tropic.fork q12 3 (fun h => q19) fun h =>
                                                                                                                                  q20) (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 q20) fun h => q13))) (Tropic.fork q12 9
                                                                                                                                  (Tropic.fork q12 7 (fun h => Tropic.Step.cost q12 q13) (Tropic.fork q12 8 (fun h => q17) fun h => q22))
                                                                                                                                  (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h_1 => h) fun h => q21) (Tropic.fork q12 12 (fun h => q24)
                                                                                                                                  fun h => q16)))) (Tropic.fork q12 20 (Tropic.fork q12 16 (Tropic.fork q12 14 (fun h => q23)
                                                                                                (Tropic.fork q12 15 (fun h => q25) fun h => q26)) (Tropic.fork q12 18 (Tropic.fork q12 17 (fun h => q27) fun h => q6) (Tropic.fork q12 19
                                                                                                (fun h => q5) fun h => q29))) (Tropic.fork q12 24 (Tropic.fork q12 22 (Tropic.fork q12 21 (fun h => HB.a (Slot.I s)) fun h => q28)
                                                                                                (Tropic.fork q12 23 (fun h => 2 * Slot.a s) fun h => q31)) (Tropic.fork q12 26 (Tropic.fork q12 25 (fun h => q33) fun h => q34)
                                                                                                (Tropic.fork q12 27 (fun h => Tropic.Op.sub q12 q16 q23) fun h => q35)))) }
                                                                                              have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) (@Eq.refl (Hy ℝ) q8)
                                                                                              have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q36 8 q17 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 13 q16 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) (Tropic.Op.subRow q12 q8 q16)
                                                                                              have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) _ q38
                                                                                              have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 _ _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 12 _ 49 rfl rfl) q16 _
                                                                                                (@Tropic.spot_intro q12 _ 13 q16 49 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 14 _ 49 rfl rfl) (@Tropic.Op.subRow q12 _ q16))) _ q39
                                                                                              have q45 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.radd q12 q36 q24 _
                                                                                                (@Tropic.spot_intro q12 q36 12 q24 49 rfl rfl) q16 _ (Tropic.spot_intro q12 q36 13 q16 49 rfl rfl) q23 _
                                                                                                (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) (@Tropic.Op.subRow q12 q23 q16))) 2
                                                                                              have q46 := Tropic.Op.scaleMul _ _ _ q32 _ _ (Tropic.Op.divRow q12 q14 2) (Tropic.Op.oneRow q12)
                                                                                              have q47 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                                                                              have q48 := Tropic.Op.scaleMul q12 q32 h q33 2 1 (Tropic.Op.flipMul q12 h q32 q33 rfl) (Tropic.Op.chain _ q32 _ 1 1 _ _ q46 q47)
                                                                                              have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q36 25 q33 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) _ _ q48
                                                                                              have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ (@Tropic.Lin.rzTimes q12 q36 _ (@Tropic.Lin.radd q12 q36 q34 _
                                                                                                (@Tropic.spot_intro q12 q36 26 q34 49 rfl rfl) q33 _ (Tropic.spot_intro q12 q36 25 q33 49 rfl rfl) q5 _
                                                                                                (@Tropic.spot_intro q12 q36 19 q5 49 rfl rfl) (@Tropic.Op.subRow q12 q5 q33)) 2)
                                                                                              have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.radd q12 q36 q27 _
                                                                                                (@Tropic.spot_intro q12 q36 17 q27 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) q6 _
                                                                                                (@Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) (@Tropic.Op.subRow q12 q6 q23))) 2
                                                                                              have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q36 _ (@Tropic.Lin.radd q12 q36 q4 _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) q5 _
                                                                                                (@Tropic.spot_intro q12 q36 19 q5 49 rfl rfl) q6 _ (@Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) rfl) 2) _ q51
                                                                                              have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzPlus q12 q36 _ (@Tropic.Lin.rzTimes q12 q36 _ (Tropic.Lin.rzNeg _ _ _ q37) 2) _
                                                                                                (@Tropic.Lin.rzTimes q12 q36 _ q38 2))
                                                                                              have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q50) _ q53
                                                                                              have q56 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzPlus q12 q36 _ (@Tropic.Lin.radd q12 q36 _ _
                                                                                                (@Tropic.spot_intro q12 q36 27 _ 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) q16 _
                                                                                                (Tropic.spot_intro q12 q36 13 q16 49 rfl rfl) (@Tropic.Op.subRow q12 q16 q23)) _ (@Tropic.Lin.radd q12 q36 q24 _
                                                                                                (Tropic.spot_intro q12 q36 12 q24 49 rfl rfl) q16 _ (Tropic.spot_intro q12 q36 13 q16 49 rfl rfl) q23 _
                                                                                                (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) (@Tropic.Op.subRow q12 q23 q16)))
                                                                                              have q68 := @Iff.mp _ (Tropic.Good q12 true true q34) (Tropic.Op.leSub q12 q5 q33) half
                                                                                              have q69 := Tropic.Lin.ofGood _ _ _ h _ _ _ (Tropic.spot_intro q12 q36 26 q34 49 rfl rfl) q68
                                                                                              have q70 := Tropic.Lin.times q12 q36 true h (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 26))) q69 2
                                                                                              have q76 := fun (q74 : Tropic.Good q12 false false h) => @Iff.mp (0 < h) (¬Tropic.Good q12 true true h) (Tropic.Op.ltNot q12 q25 h) h₀
                                                                                                (Tropic.Step.of_zero q12 h true q74)
                                                                                              let q77 := Tropic.Step.two q12
                                                                                              have q83 := fun (q80 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q3 0) q21) => have q81 := (Tropic.Step.of_zero q12 q21 true (@Iff.mp _ _
                                                                                                (@Tropic.Op.eqZero q12 q21) q80) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q21) (¬Tropic.Good q12 true true q21)
                                                                                                                                        (Tropic.Op.ltNot q12 q25 q21) (@Iff.mp _ _ (@RTrop.lt q3 _ _) hh) q81 :)
                                                                                              have q84 := Tropic.Op.impApp _ _ (@Scale.R.gap q3 _ _) (Iff.mpr (@Iff.refl _) q83)
                                                                                              have q86 := fun (q79 : ¬Tropic.Cmp q12 q13 q14 q22) => @Iff.mp _ (¬¬Grow q13 1 q22) (@Iff.refl _) q84 (@Iff.mpr _ _ (@Iff.refl _) q79)
                                                                                              have q87 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.u) q19 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                              let q88 := Scale.v q2.r
                                                                                              have q89 := Tropic.Step.cmp_link q12 q88 q19 q14 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q87)
                                                                                              have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 9 q22 49 rfl rfl)
                                                                                                (Classical.byContradiction q86) q89 (Tropic.Mag.rootMark q12 q13)
                                                                                              have q96 := fun (q94 : Tropic.Good q12 false false q21) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q21)
                                                                                                (¬Tropic.Good q12 true true q21) (Tropic.Op.ltNot q12 q25 q21) (@Iff.mp _ _ (@RTrop.lt q3 _ _) hh) (Tropic.Step.of_zero q12 q21 true q94)
                                                                                              have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl)
                                                                                                (@Scale.R.mod q3 _) q96 (Tropic.Mag.rootMark q12 q13)
                                                                                              have q104 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.radd q12 q36 q26 _
                                                                                                (Tropic.spot_intro q12 q36 16 q26 49 rfl rfl) q21 _ (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) h _
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) (@Tropic.Op.subRow q12 h q21)))
                                                                                              have q113 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.radd q12 q36 q22 _
                                                                                                (Tropic.spot_intro q12 q36 9 q22 49 rfl rfl) q21 _ (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) q25 _
                                                                                                (@Tropic.spot_intro q12 q36 15 q25 49 rfl rfl) (@Tropic.Op.subRow q12 q25 q21)))
                                                                                              have q114 := Tropic.Lin.ofGood _ _ false q22 true _ _ (Tropic.spot_intro q12 q36 15 q25 49 rfl rfl) rfl
                                                                                              have q117 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q89
                                                                                              have q119 := fun (q112 : ¬Tropic.Cmp q12 q77 q22 q21) => have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) q112 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 49 15))) q114 (Tropic.Pack.spot (Nat.pow 49 11)) q115 :);
                                                                                                (Tropic.Lin.finish q12 q36 false q22 true (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.spot_intro q12 q36 9 q22 49 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 49 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.spot
                                                                                                   (Nat.pow 49 11)))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q116) 0 (@Tropic.checked q12 q36 _ 49 rfl rfl) q117 :)
                                                                                              have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 9 q22 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl)
                                                                                                (Classical.byContradiction q119) q117 (Tropic.Mag.twoMark q12 q13)
                                                                                              have q123 := fun (q92 : ¬Tropic.Cmp q12 q77 q21 h) => have q98 := (Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) q92 q76 :); have q100 := (fun (q93 : ¬Tropic.Cmp q12 q13 h q14) =>
                                                                                                have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q93 q89 _ (Tropic.Mag.plus _ _ _ _ q97 _ q98) (@Tropic.checked q12 q36 _ 49 rfl rfl) :);
                                                                                                (Tropic.Mag.finish _ _ q99 :) :); have q101 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 h) (Classical.byContradiction q100) :);
                                                                                                have q102 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q26) (@Iff.refl _) q101 :); have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q92 :); have q109 := (fun (q103 : ¬Tropic.Promo q12 false q21 q26) =>
                                                                                                have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q36 16 q26 49 rfl rfl) q103 :); have q107 := (Tropic.Lin.plus _ _ _ _
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))) q105 (Tropic.Pack.spot (Nat.pow 49 16)) q106 :); (Tropic.Lin.finish q12 q36 true q21 true
                                                                                                (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.spot (Nat.pow 49 16))))
                                                                                                (Tropic.Lin.plus _ _ _ _ _ q104 _ q107) 0 (@Tropic.checked q12 q36 _ 49 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q25 q21) (@Iff.mp _ _
                                                                                                (@RTrop.lt q3 _ _) hh)) :) :); have q110 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q109) :);
                                                                                                have q111 := (Tropic.Mag.weak _ _ _ q77 _ _ (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 16 q26 49 rfl rfl) q110 q96 (Tropic.Mag.twoMark q12 q13) :); have q121 := (Tropic.Mag.plus _ _ _ _ q90 _
                                                                                                (Tropic.Mag.plus _ _ _ _ q111 _ q120) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 16 q26 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) q102 (Tropic.Step.cmp_link _ q77 _ _ q110 q96) _ q121 (@Tropic.checked q12 q36 _ 49 rfl rfl) :);
                                                                                                (Tropic.Mag.finish _ _ q122 :)
                                                                                              have q124 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 11 q21 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl)
                                                                                                (Classical.byContradiction q123) q96 (Tropic.Mag.twoMark q12 q13)
                                                                                              have q139 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) (@And.left _ _ hy)
                                                                                              have q145 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.radd q12 q36 q29 _
                                                                                                (Tropic.spot_intro q12 q36 20 q29 49 rfl rfl) _ _ (@Tropic.spot_intro q12 q36 21 _ 49 rfl rfl) q28 _
                                                                                                (@Tropic.spot_intro q12 q36 22 q28 49 rfl rfl) (@Tropic.Op.subRow q12 q28 _))) 2
                                                                                              have q146 := Tropic.spot_intro q12 q36 23 (2 * Slot.a s) 49 rfl rfl
                                                                                              have q147 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q36 24 q31 49 rfl rfl) _ _ q146 _ _ (Tropic.spot_intro q12 q36 22 q28 49 rfl rfl)
                                                                                                (Tropic.Op.subRow q12 q28 (2 * Slot.a s))
                                                                                              have q148 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.rscale q12 q36 _ _ (@Tropic.spot_intro q12 q36 23 _ 49 rfl rfl) _ _
                                                                                                (@Tropic.spot_intro q12 q36 21 _ 49 rfl rfl) 1 2 (@Tropic.Op.scaleMul q12 _ _ _ 1 2 rfl (Tropic.Op.castRow q12 2)))) _ q147
                                                                                              have q149 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q145 _ q148)
                                                                                              have q151 := @Iff.mp _ (Tropic.Good q12 true true q31) (Tropic.Op.leSub q12 q28 (2 * Slot.a s)) (Params.b_le s)
                                                                                              have q152 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q12 q36 24 q31 49 rfl rfl) q151
                                                                                              have q156 := fun (q154 : Tropic.Good q12 true true q29) => Iff.mp (Tropic.Op.ltNot q12 (HB.a (Slot.I s)) q28) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                                                (@Tropic.Op.leSub q12 q28 _) q154)
                                                                                              have q158 := fun (q144 : ¬Tropic.Promo q12 true q29 q28) => have q150 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 22 q28 49 rfl rfl) q144 :); have q153 := (Tropic.Lin.plus q12 q36 true q29 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 49 22))) q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))) q152 :);
                                                                                                (Tropic.Lin.finish q12 q36 true q29 true (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.spot_intro q12 q36 20 q29 49 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20))
                                                                                                   (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                   (Nat.pow 49 21)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 23)))
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q153) 1
                                                                                                   (@Tropic.checked q12 q36 _ 49 rfl rfl) q156 :)
                                                                                              have q159 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158)
                                                                                              have q163 := fun (q160 : Tropic.Good q12 false false q29) => have q161 := (@Iff.mpr _ (Tropic.Good q12 true true q29) (Tropic.Op.leSub q12 q28
                                                                                                (HB.a (Slot.I s))) (Tropic.Step.of_zero _ _ true q160) :); (Iff.mp (Tropic.Op.ltNot q12 (HB.a (Slot.I s)) q28) (HB.lt (Slot.I s)) q161 :)
                                                                                              have q166 := fun (q164 : ¬Tropic.Good q12 true false h) => @Iff.mp (0 < h) (¬Tropic.Good q12 true true h) (Tropic.Op.ltNot q12 q25 h) h₀
                                                                                                (Tropic.Step.sign_cover _ _ q164)
                                                                                              have q169 := fun (q167 : ¬Tropic.Good q12 true false q28) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q158)
                                                                                                (Tropic.Step.sign_cover _ _ q167)
                                                                                              have q170 := Tropic.Step.prod_sign q12 h q28 q5 rfl false false (Classical.byContradiction q166) (Classical.byContradiction q169)
                                                                                              have q172 := fun (q143 : Tropic.Good q12 true true q5) => Tropic.Step.prod_nz q12 h q28 q5 rfl q76 (Tropic.Step.cmp_link _ q77 _ _ q159 q163)
                                                                                                (Tropic.Step.sign_zero _ _ q170 q143)
                                                                                              have q174 := fun (q138 : ¬Tropic.Promo q12 true q5 q6) => have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) q138 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 2)) q139
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q36 _ q5 _
                                                                                                (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.radd q12 q36 q4 _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) q5 _
                                                                                                (Tropic.spot_intro q12 q36 19 q5 49 rfl rfl) q6 _ (Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) rfl))) _ q141 :);
                                                                                                (Tropic.Lin.finish q12 q36 true q5 true (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.spot_intro q12 q36 19 q5 49 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 49 18))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 49 18))))) q142 0 (@Tropic.checked q12 q36 _ 49 rfl rfl) q172 :)
                                                                                              have q175 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q174)
                                                                                              have q178 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q174)
                                                                                              have q179 := Tropic.Step.prod_nz q12 h q28 q5 rfl q76 (Tropic.Step.cmp_link _ q77 _ _ q159 q163)
                                                                                              have q188 := @Iff.mp (0 < h) (¬Tropic.Good q12 true true h) (Tropic.Op.ltNot q12 q25 h) h₀
                                                                                              have q200 := Tropic.Lin.ofGood _ _ true h false _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) (@And.left _ _ hy)
                                                                                              have q205 := fun (q199 : ¬Tropic.Promo q12 true h q8) => have q201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) q199 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 2)) q200
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))) q201 :); have q203 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q36 _ h _
                                                                                                (Tropic.Lin.rzNeg _ _ _ q37)) _ q202 :); (Tropic.Lin.finish q12 q36 true h true (Tropic.Pack.spot (Nat.pow 49 10))
                                                                                                                                            (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 10)))
                                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                            (Nat.pow 49 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))) q203 0
                                                                                                                                            (@Tropic.checked q12 q36 _ 49 rfl rfl) q188 :)
                                                                                              have q206 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205)
                                                                                              have q215 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q205)
                                                                                              let q219 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q13 (Scale.v (Params.d z.toParams))) q88) q20
                                                                                              have q220 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q219)
                                                                                              have q221 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q220)
                                                                                              have q225 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 3 q19 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl)
                                                                                                (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.rightMark q12 q219 _ q88 q220)
                                                                                              have q226 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 3 q19 49 rfl rfl)
                                                                                                (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q89 _ q225 (@Tropic.checked q12 q36 _ 49 rfl rfl)
                                                                                              have q227 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                              have q228 := @Iff.mp _ (¬Tropic.Cmp q12 q88 q20 q14) (@Iff.refl _) (And.left (And.right q227))
                                                                                              have q229 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl)
                                                                                              have q230 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q219 _ q229) _ (@Tropic.Mag.plus q12 q36 q219 _ (@Tropic.Mag.marked q12 q36 q219 q20 _
                                                                                                (@Tropic.spot_intro q12 q36 5 _ 49 rfl rfl) (@Tropic.Mag.rightMark q12 q219 _ q20 (Tropic.Mag.rootMark q12 q219))) _
                                                                                                (@Tropic.Mag.weak q12 q36 q219 q77 q20 _ (Tropic.spot_intro q12 q36 4 q20 49 rfl rfl) _ _ (@Tropic.spot_intro q12 q36 5 _ 49 rfl rfl)
                                                                                                (@Tropic.Step.cost_lb q12 q20) (@Tropic.Step.cmp_z q12 q88 q20 q14 q228) (Tropic.Mag.twoMark q12 q219)))
                                                                                              have q231 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 4 q20 49 rfl rfl) q228 q89 _ q230 (@Tropic.checked q12 q36 _ 49 rfl rfl)
                                                                                              have q233 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q36 7 _ 49 rfl rfl) (@Tropic.Mag.leftMark q12 q219 q13 _
                                                                                                (Tropic.Mag.leftMark _ _ _ _ q220))
                                                                                              have q234 := @Iff.mp _ (¬Tropic.Cmp q12 q20 q13 q14) (@Iff.refl _) (@And.right _ _ (And.right q227))
                                                                                              have q235 := Tropic.spot_intro q12 q36 7 (Tropic.Step.cost q12 q13) 49 rfl rfl
                                                                                              have q236 := Tropic.Mag.weak _ _ _ q77 _ _ (Tropic.spot_intro q12 q36 6 q13 49 rfl rfl) _ _ q235 (Tropic.Step.cost_lb q12 q13)
                                                                                                (Tropic.Step.cmp_z _ _ _ _ q234) (Tropic.Mag.twoMark q12 q219)
                                                                                              have q237 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q219 _ q229) _ (Tropic.Mag.plus _ _ _ _ q233 _ q236)
                                                                                              have q238 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 6 q13 49 rfl rfl)
                                                                                                (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q227))) q89 _ q237 (@Tropic.checked q12 q36 _ 49 rfl rfl)
                                                                                              have q258 := @Iff.mp (h ≤ 1) (Tropic.Good q12 true true q35) (Tropic.Op.leSub q12 h q14) h₁
                                                                                              have q259 := Tropic.Lin.ofGood _ _ _ h _ _ _ (Tropic.spot_intro q12 q36 28 q35 49 rfl rfl) q258
                                                                                              have q263 := fun (q256 : ¬Tropic.Cmp q12 q77 h q14) => have q257 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) q256 :); have q260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 49 0))) q257 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 28))) q259 :); have q261 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                (@Tropic.Lin.ofZero q12 q36 _ h _ (@Tropic.Lin.radd q12 q36 q35 _ (@Tropic.spot_intro q12 q36 28 q35 49 rfl rfl) q14 _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) h _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) (@Tropic.Op.subRow q12 h q14))) _ q260 :);
                                                                                                (Tropic.Lin.finish q12 q36 true h true (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 28)) (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 49 28))))) q261 0 (@Tropic.checked q12 q36 _ 49 rfl rfl) q188 :)
                                                                                              have q264 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl)
                                                                                                (Classical.byContradiction q263) q76 (Tropic.Mag.twoMark q12 q13)
                                                                                              have q279 := fun (q1 : ¬q7 < q9) => have q59 := (fun (q57 : ¬Tropic.Op.le q12 q16 q23) => q1 (@Iff.mpr _ _ (@RTrop.lt q3 q7 q9) (@Iff.mpr _ _
                                                                                                (@Tropic.Op.ltNot q12 q23 q16) q57)) :); have q60 := (@Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q16 q23))
                                                                                                (Tropic.Op.leSub q12 q16 q23) (Classical.byContradiction q59) :); have q61 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
                                                                                                (@Tropic.spot_intro q12 q36 27 _ 49 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 49 27))) q61 :); have q64 := (fun (q55 : ¬Tropic.Good q12 true false q24) => Tropic.Lin.finish q12 q36 true q24 false (Tropic.Pack.spot
                                                                                                (Nat.pow 49 12)) (Tropic.spot_intro q12 q36 12 q24 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 49 27)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13)))) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 27)))) q62 0 (@Tropic.checked q12 q36 _ 49 rfl rfl) q55 :);
                                                                                                have q65 := (Tropic.Lin.ofGood _ _ _ h _ _ _ (Tropic.spot_intro q12 q36 12 q24 49 rfl rfl) (Classical.byContradiction q64) :);
                                                                                                have q66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 12)) q65 2 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                (Tropic.Lin.ofZero _ _ true h _ q54) _ q66 :); have q240 := (fun (q41 : Tropic.Promo q12 true h q23) =>
                                                                                                have q130 := (Tropic.Step.cmp_link _ q77 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q76 :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) (@Scale.R.mod q3 q7) q130
                                                                                                (Tropic.Mag.rootMark q12 q13) :); have q182 := (fun (q71 : Tropic.Promo q12 false h q27) => have q78 := (Tropic.Step.cmp_link _ q77 _ _
                                                                                                (Tropic.Step.promo_cmp _ _ _ _ q71) q76 :); have q91 := (Tropic.Mag.weak _ _ _ q77 _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 17 q27 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q71) q76 (Tropic.Mag.twoMark q12 q13) :);
                                                                                                have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) _ (Tropic.Mag.plus _ _ _ _ q124 _ q120) :); have q127 := (fun
                                                                                                (q73 : ¬Tropic.Cmp q12 q13 q14 q27) => have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 17 q27 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) q73 q78 _ q125 (@Tropic.checked q12 q36 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :) :);
                                                                                                have q129 := (fun (q72 : Tropic.Cmp q12 q13 q6 q14) => @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q27) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                                                (@Scale.res_approx q3 q6) q72) (Classical.byContradiction q127) :); have q134 := (Tropic.Step.sign_cover _ _
                                                                                                (Tropic.Step.promo_sign _ _ _ _ q71) :); have q135 := (Tropic.Lin.ofGood _ _ true q6 true _ _
                                                                                                (Tropic.spot_intro q12 q36 17 q27 49 rfl rfl) q134 :); have q177 := (fun (q132 : ¬Tropic.Cmp q12 q77 q6 q23) =>
                                                                                                have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) q132 :);
                                                                                                have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) q133 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 49 17))) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q36 _ q6 _ (@Tropic.Lin.radd q12 q36 q27 _
                                                                                                (Tropic.spot_intro q12 q36 17 q27 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) q6 _
                                                                                                (Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) (@Tropic.Op.subRow q12 q6 q23))) _ q136 :); (Tropic.Lin.finish q12 q36 true q6 true
                                                                                                (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))))) q137 0
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) q175 :) :); have q180 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) (Classical.byContradiction q177) (Tropic.Step.cmp_link _ q77 _ _ q178 q179)
                                                                                                (Tropic.Mag.twoMark q12 q13) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 18 q6 49 rfl rfl) q129 q89 _ (Tropic.Mag.plus _ _ _ _ q131 _ q180) (@Tropic.checked q12 q36 _ 49 rfl rfl) :);
                                                                                                (Tropic.Mag.finish _ _ q181 :) :); have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q36 17 q27 49 rfl rfl) q182 :);
                                                                                                have q184 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 17)) q183 2 :); have q190 := (fun (q44 : ¬Tropic.Promo q12 true h q17) =>
                                                                                                have q185 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q36 8 q17 49 rfl rfl) q44 :); have q186 := (Tropic.Lin.times _ _ _ _
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))) q185 2 :); have q187 := (Tropic.Lin.plus _ _ _ _ _ q70 _
                                                                                                (Tropic.Lin.plus _ _ _ _ _ q184 _ q186) :); (Tropic.Lin.finish q12 q36 true h true (Tropic.Pack.spot (Nat.pow 49 10))
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 49 14))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                (Nat.pow 49 25)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 10)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 25))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 49 19)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) 2) (Tropic.Pack.times
                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 49 18))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))) 2)
                                                                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 49 1)))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 12)) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 26))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 17)) 2)
                                                                                                (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q187) 0
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) q188 :) :); have q191 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q190) :);
                                                                                                have q193 := (fun (q43 : ¬Tropic.Cmp q12 q13 q14 q17) => have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 8 q17 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) q43 (Tropic.Step.cmp_link _ q77 _ _ q191 q76) _
                                                                                                (@Tropic.Mag.plus q12 q36 q13 _ (@Tropic.Mag.plus q12 q36 q13 _ q90 _ (@Tropic.Mag.weak q12 q36 q13 q77 h _
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q17 _ (Tropic.spot_intro q12 q36 8 q17 49 rfl rfl) q191 q76 (Tropic.Mag.twoMark q12 q13))) _
                                                                                                (Tropic.Mag.plus _ _ _ _ q124 _ q120)) (@Tropic.checked q12 q36 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :) :); have q195 := (fun
                                                                                                (q42 : Tropic.Cmp q12 q13 q8 q14) => @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) q42)
                                                                                                (Classical.byContradiction q193) :); have q198 := (Tropic.Mag.weak _ _ _ q77 _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q76 (Tropic.Mag.twoMark q12 q13) :); have q210 := (fun
                                                                                                (q197 : Tropic.Cmp q12 q77 q8 h) => have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q197 (Tropic.Step.cmp_link _ q77 _ _ q206 q76) (Tropic.Mag.twoMark q12 q13) :);
                                                                                                have q208 := (Tropic.Mag.plus _ _ _ _ q131 _ (Tropic.Mag.plus _ _ _ _ q198 _ q207) :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) q195 q89 _ q208
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q209 :) :); have q211 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q210 :); have q217 := (fun (q196 : ¬Tropic.Cmp q12 q77 q8 q4) =>
                                                                                                have q212 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) q196 :); have q213 := (Tropic.Lin.plus _ _ _ _
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))) q211 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))) q212 :);
                                                                                                have q214 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q36 _ q8 _ q37) _ q213 :); (Tropic.Lin.finish q12 q36 true q8 true
                                                                                                (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) q214 0
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) q215 :) :); have q218 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q217)
                                                                                                (Tropic.Step.cmp_link _ q77 _ _ q206 q76) :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) (@And.right _ _ hy) q218 q221 :); have q223 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) (Classical.byContradiction q217)
                                                                                                (Tropic.Step.cmp_link _ q77 _ _ q206 q76) (Tropic.Mag.twoMark q12 q219) :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) q195 q89 _ (Tropic.Mag.plus _ _ _ _ q222 _ q223)
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) :); have q232 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q224 q226) q231 :);
                                                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q232 q238) :) :); have q241 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 14 q23 49 rfl rfl) q240 :); have q242 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true h _ q40)
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) q241 :); have q247 := (fun (q18 : ¬Tropic.Promo q12 true h q17) =>
                                                                                                have q243 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q36 8 q17 49 rfl rfl) q18 :); have q244 := (Tropic.Lin.plus _ _ _ _
                                                                                                (Tropic.Pack.spot (Nat.pow 49 2)) q200 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))) q243 :); have q245 := (Tropic.Lin.plus _ _ _ _
                                                                                                (Tropic.Pack.spot (Nat.pow 49 12)) q65 _ q244 :); (Tropic.Lin.finish q12 q36 true h true (Tropic.Pack.spot (Nat.pow 49 10))
                                                                                                (@Tropic.spot_intro q12 _ 10 h 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 10)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot
                                                                                                (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 49 8)))))) (Tropic.Lin.plus _ _ _ _ _ q242 _ q245) 0 (@Tropic.checked q12 q36 _ 49 rfl rfl) q188 :) :);
                                                                                                have q248 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q247) :); have q250 := (fun (q15 : ¬Tropic.Cmp q12 q13 q14 q17) =>
                                                                                                have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 8 q17 49 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 0 q14 49 rfl rfl) q15
                                                                                                (Tropic.Step.cmp_link _ q77 _ _ q248 q76) _ (@Tropic.Mag.plus q12 q36 q13 _ (@Tropic.Mag.plus q12 q36 q13 _ q90 _
                                                                                                (@Tropic.Mag.weak q12 q36 q13 q77 h _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q17 _ (Tropic.spot_intro q12 q36 8 q17 49 rfl rfl) q248 q76
                                                                                                (Tropic.Mag.twoMark q12 q13))) _ (Tropic.Mag.plus _ _ _ _ q124 _ q120)) (@Tropic.checked q12 q36 _ 49 rfl rfl) :);
                                                                                                (Tropic.Mag.finish _ _ q249 :) :); have q252 := (fun (q10 : Tropic.Cmp q12 q13 q8 q14) => @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _)
                                                                                                (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) q10) (Classical.byContradiction q250) :); have q266 := (fun (q254 : Tropic.Cmp q12 q77 q8 h) =>
                                                                                                have q255 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q254
                                                                                                (Tropic.Step.cmp_link _ q77 _ _ q206 q76) (Tropic.Mag.twoMark q12 q13) :); have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) q252 q89 _ (Tropic.Mag.plus _ _ _ _ q255 _ q264)
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q265 :) :); have q267 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                (Tropic.spot_intro q12 q36 10 h 49 rfl rfl) q266 :); have q272 := (fun (q253 : ¬Tropic.Cmp q12 q77 q8 q4) =>
                                                                                                have q268 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) q253 :); have q269 := (Tropic.Lin.plus _ _ _ _
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))) q267 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))) q268 :);
                                                                                                have q270 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q36 _ q8 _ q37) _ q269 :); (Tropic.Lin.finish q12 q36 true q8 true
                                                                                                (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) q270 0
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) q215 :) :); have q273 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q272)
                                                                                                (Tropic.Step.cmp_link _ q77 _ _ q206 q76) :); have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q12 q36 0 q14 49 rfl rfl) (@And.right _ _ hy) q273 q221 :); have q275 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q12 q36 1 q8 49 rfl rfl) _ _ (Tropic.spot_intro q12 q36 2 q4 49 rfl rfl) (Classical.byContradiction q272)
                                                                                                (Tropic.Step.cmp_link _ q77 _ _ q206 q76) (Tropic.Mag.twoMark q12 q219) :); have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (@Tropic.spot_intro _ _ 0 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q8 49 rfl rfl) q252 q89 _ (Tropic.Mag.plus _ _ _ _ q274 _ q275)
                                                                                                (@Tropic.checked q12 q36 _ 49 rfl rfl) :); have q277 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q276 q226) q231 :);
                                                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q277 q238) :)
                                                                                              exact Classical.byContradiction q279))
    rwa [sa,sb,z.arc_shift hp hy r.1,(z.free_Vy_dim hp _).im] at j
  have bp := z.B_pos
  have j := twin_bound hh (by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := z.toSettings
                                                let q3 := q2.G
                                                let q4 := Scale.res q3 h
                                                let q5 := q2.bar
                                                let q6 := Scale.res q3 q5
                                                have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                let q10 := Scale.v q3
                                                let q11 := Tropic.Step.one q9
                                                let q12 := Scale.v q2.u
                                                have q13 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q5 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                let q14 := Scale.v q2.r
                                                have q15 := Tropic.Step.cmp_link q9 q14 q5 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                let q16 := Scale.R.val q6
                                                let q17 := q5 - q16
                                                let q18 := Scale.v q2.h
                                                let q19 := Scale.R.val q4
                                                let q20 := h - q19
                                                let q21 := Tropic.Op.sub q9 h q11
                                                let q22 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q17) (Tropic.fork q9 1 (fun h => q11) fun h => q5)) (Tropic.fork q9 3
                                                                                   (fun h => q18) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q18) fun h => q10))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q10)
                                                  (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q19 q16) fun h => q16)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => q19) fun h => q20) (Tropic.fork q9 11 (fun h_1 => h) fun h => q21))) }
                                                have q23 := Tropic.spot_intro q9 q22 4 (Tropic.Step.cost q9 q18) 15 rfl rfl
                                                let q24 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q14 q18) q10
                                                have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q24)
                                                have q26 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q25)
                                                have q27 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q18 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                let q28 := Tropic.Step.two q9
                                                have q29 := Tropic.Mag.weak q9 q22 q24 q28 q18 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q9 q22 3 q18 15 rfl rfl) (Tropic.Step.cost q9 q18) (Tropic.Pack.spot (Nat.pow 15 4)) q23
                                                  (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q9 q24)
                                                have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q11 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q26 _ q29)
                                                have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 3 _ 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@Settings.on_h q2))) q15 _ q30 (@Tropic.checked q9 q22 _ 15 rfl rfl)
                                                have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl)
                                                have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q22 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q9 q24 _ q10 (Tropic.Mag.rootMark q9 q24))
                                                have q34 := @Iff.mp _ (¬Tropic.Cmp q9 q18 q10 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                have q35 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q9 q22 5 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 6 _ 15 rfl rfl) (Tropic.Step.cost_lb q9 q10)
                                                  (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q9 q24)
                                                have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q32) _ (Tropic.Mag.plus _ _ _ _ q33 _ q35)
                                                have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q22 5 q10 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                  (@Settings.on_h q2))) q15 _ q36 (@Tropic.checked q9 q22 _ 15 rfl rfl)
                                                have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                  (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.leftMark _ _ _ _ q25)
                                                have q41 := fun (q7 : ¬Tropic.Cmp q9 q10 q5 q11) => have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) _ _
                                                  (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) q7 q15 _ q38 (@Tropic.checked q9 q22 _ 15 rfl rfl) :); have q40 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q37) q39 :);
                                                  (Tropic.Mag.finish _ _ q40 :)
                                                have q42 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q5) (Classical.byContradiction q41)
                                                have q43 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q17) (@Iff.refl _) q42
                                                have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 0 q17 15 rfl rfl) _ _ (Tropic.spot_intro q9 q22 8 q16 15 rfl rfl) _ _ (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl)
                                                  (Tropic.Op.subRow q9 q5 q16)
                                                have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q20 _ (@Tropic.spot_intro q9 q22 10 q20 15 rfl rfl) q19 _
                                                  (@Tropic.spot_intro q9 q22 9 q19 15 rfl rfl) h _ (@Tropic.spot_intro q9 q22 11 h 15 rfl rfl) (@Tropic.Op.subRow q9 h q19))) _ q45
                                                have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 7 _ 15 rfl rfl) q16 _ (@Tropic.spot_intro q9 q22 8 q16 15 rfl rfl) q19 _
                                                  (@Tropic.spot_intro q9 q22 9 q19 15 rfl rfl) (@Tropic.Op.subRow q9 q19 q16))) _ q46
                                                have q57 := @Iff.mp (h ≤ 1) (Tropic.Good q9 true true q21) (Tropic.Op.leSub q9 h q11) h₁
                                                have q58 := Tropic.Lin.ofGood _ _ _ h _ _ _ (Tropic.spot_intro q9 q22 12 q21 15 rfl rfl) q57
                                                let q61 := Tropic.Step.zero q9
                                                have q62 := @Iff.mp (0 < h) (¬Tropic.Good q9 true true h) (Tropic.Op.ltNot q9 q61 h) h₀
                                                have q64 := fun (q55 : ¬Tropic.Cmp q9 q28 h q11) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) q55 :); have q59 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q22 _ h _
                                                  (@Tropic.Lin.radd q9 q22 q21 _ (@Tropic.spot_intro q9 q22 12 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) h _ (Tropic.spot_intro q9 q22 11 h 15 rfl rfl)
                                                  (@Tropic.Op.subRow q9 h q11))) _ q59 :); (Tropic.Lin.finish q9 q22 true h true (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q9 q22 11 h 15 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 15 12))))) q60 0 (@Tropic.checked q9 q22 _ 15 rfl rfl) q62 :)
                                                have q67 := fun (q65 : Tropic.Good q9 false false h) => @Iff.mp (0 < h) (¬Tropic.Good q9 true true h) (Tropic.Op.ltNot q9 q61 h) h₀ (Tropic.Step.of_zero q9 h true q65)
                                                have q68 := Tropic.Mag.weak q9 q22 q12 q28 h (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q9 q22 11 h 15 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 15 1))
                                                  (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) (Classical.byContradiction q64) q67 (Tropic.Mag.twoMark q9 q12)
                                                have q70 := fun (q53 : Tropic.Cmp q9 q28 q5 h) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q9 q22 11 h 15 rfl rfl) q53
                                                  (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q9 q12) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) _ _
                                                  (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) q13 q15 _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) (@Tropic.checked q9 q22 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :)
                                                have q71 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 11 h 15 rfl rfl) q70
                                                have q75 := fun (q73 : ¬Tropic.Cmp q9 q10 h q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q22 q10 q10 q11 _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) h _
                                                  (Tropic.spot_intro q9 q22 11 h 15 rfl rfl) q73 q15 _ (@Tropic.Mag.weak q9 q22 q10 q28 h _ (Tropic.spot_intro q9 q22 11 h 15 rfl rfl) q11 _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl)
                                                  (Classical.byContradiction q64) q67 (@Tropic.Mag.twoMark q9 q10)) (@Tropic.checked q9 q22 _ 15 rfl rfl))
                                                have q76 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 h) (Classical.byContradiction q75)
                                                have q77 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q20) (@Iff.refl _) q76
                                                have q80 := fun (q72 : Tropic.Promo q9 false q5 q20) => have q78 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q13) :);
                                                  have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 10 q20 15 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) q77 q78 _ (@Tropic.Mag.plus q9 q22 q10 _
                                                  (@Tropic.Mag.strong q9 q22 q10 q12 q11 _ (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) q13 q15) _ (@Tropic.Mag.weak q9 q22 q10 q28 q5 _
                                                  (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) q20 _ (Tropic.spot_intro q9 q22 10 q20 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                  (@Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q22 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                                have q81 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 10 q20 15 rfl rfl) q80
                                                have q85 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                have q86 := @Iff.mp (0 < q5) (¬Tropic.Good q9 true true q5) (Tropic.Op.ltNot q9 q61 q5) q85
                                                have q92 := fun (q1 : ¬q4 ≤ q6) => have q50 := (fun (q48 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q19 q16)) => q1 (@Iff.mpr _ _ (@RTrop.le q3 q4 q6) (@Iff.mpr _ _
                                                  (@Tropic.Op.leSub q9 q19 q16) (@Tropic.Step.sign_cover q9 _ q48))) :); have q51 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q9 q22 7 _ 15 rfl rfl)
                                                  (Classical.byContradiction q50) :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q47) (Tropic.Pack.spot (Nat.pow 15 7)) q51 :); have q88 := (fun
                                                  (q44 : ¬Tropic.Promo q9 true q5 q17) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q17 15 rfl rfl) q44 :); have q83 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.spot (Nat.pow 15 10)) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 11))) q71 _ q83 :); (Tropic.Lin.finish q9 q22 true q5 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 2)))))) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q84) 0 (@Tropic.checked q9 q22 _ 15 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _
                                                  (Classical.byContradiction q88) :); have q90 := (Tropic.Step.cmp_link _ q28 _ _ q89 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q43 q90 _ (@Tropic.Mag.plus q9 q22 q10 _ (@Tropic.Mag.strong q9 q22 q10 q12 q11 _
                                                  (Tropic.spot_intro q9 q22 1 q11 15 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) q13 q15) _ (@Tropic.Mag.weak q9 q22 q10 q28 q5 _ (Tropic.spot_intro q9 q22 2 q5 15 rfl rfl) q17 _
                                                  (Tropic.spot_intro q9 q22 0 q17 15 rfl rfl) q89 (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q22 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
                                                exact Classical.byContradiction q92)) di df (u.free_bind hp hw).kill dx dy
  rw [(u.free_bind hp hw).dim,mul_div_cancel_left₀ _ bp.ne'] at j
  have l := j.trans cap
  rw [mu,Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toSettings
                            let q3 := q2.G
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := q2.bar
                            let q7 := Tropic.Step.one q5
                            have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                            let q9 := Scale.v q2.r
                            have q10 := Tropic.Step.cmp_link q5 q9 q6 q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                            let q11 := Scale.v q2.h
                            let q12 := Scale.v q3
                            let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (Params.d z.toParams)) q9) q11) q12
                            have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                            have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                            let q16 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => q11)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                              Tropic.Step.cost q5 q11) fun h => q12) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => w)) }
                            have q17 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8) q15
                            have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q10 _ q17
                              (@Tropic.checked q5 q16 _ 7 rfl rfl)
                            have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                            have q20 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q11 q7) (@Iff.refl _) (And.left (And.right q19))
                            have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl)
                            have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q21) _ (@Tropic.Mag.plus q5 q16 q13 _ (@Tropic.Mag.marked q5 q16 q13 q11 _ (@Tropic.spot_intro q5 q16 3 _ 7 rfl rfl)
                              (@Tropic.Mag.rightMark q5 q13 _ q11 q14)) _ (@Tropic.Mag.weak q5 q16 q13 _ q11 _ (Tropic.spot_intro q5 q16 2 q11 7 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 q11)
                              (@Tropic.Step.cmp_z q5 q9 q11 q7 q20) (@Tropic.Mag.twoMark q5 q13)))
                            have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q11 7 rfl rfl) q20 q10 _ q22 (@Tropic.checked q5 q16 _ 7 rfl rfl)
                            have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q12 (Tropic.Mag.rootMark q5 q13))
                            have q25 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q12 q7) (@Iff.refl _) (@And.right _ _ (And.right q19))
                            have q26 := Tropic.spot_intro q5 q16 5 (Tropic.Step.cost q5 q12) 7 rfl rfl
                            have q27 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q16 4 q12 7 rfl rfl) _ _ q26 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q5 q13)
                            have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q21) _ (Tropic.Mag.plus _ _ _ _ q24 _ q27)
                            have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q12 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q19))) q10 _ q28
                              (@Tropic.checked q5 q16 _ 7 rfl rfl)
                            have q30 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q23) q29
                            have q32 := fun (q1 : ¬Scale.Mod q3 w) => have q31 := (Tropic.Mag.joinOut _ _ _ _ q30 (@Tropic.Mag.forceOut q5 q16 q13 q12 q7 _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) w _
                              (@Tropic.spot_intro q5 q16 6 w 7 rfl rfl) q1 q10 _ (@Tropic.Mag.weak q5 q16 q13 _ w _ (@Tropic.spot_intro q5 q16 6 w 7 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 0 q7 7 rfl rfl) (@And.right _ _ hw)
                              (@Tropic.Step.cmp_z q5 q12 w q7 q1) (@Tropic.Mag.leftMark q5 q13 _ q9 (Tropic.Mag.leftMark _ _ _ _ q14))) (@Tropic.checked q5 q16 _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q31 :)
                            exact Classical.byContradiction q32)) (r.share_mod z.G), ← mul_assoc] at l
  refine le_trans (add_le_add ?_ ?_) l
  · unfold Plates.heat f
    rw [Hom.image_comp,u.cut hp hwx hw (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.toSettings
                                            let q3 := Scale.v q2.sharp
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q7 := Tropic.Step.two q6
                                            let q8 := x - w
                                            let q9 := max q8 0
                                            let q10 := Tropic.Op.sub q6 q9 q8
                                            let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                                              (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                              (Tropic.Op.subRow q6 q9 q8)
                                            have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _
                                              (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))
                                            have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                            have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
                                            have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                            have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
                                            have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
                                            have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                            let q27 := Tropic.Step.one q6
                                            have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q27) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                            have q30 := Tropic.Step.cmp_link q6 q3 (Scale.v q2.G) q27 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q29)
                                            have q53 := fun (q1 : ¬AlmostLE q3 x w) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q28) q30 :); have q38 := (fun (q32 : ¬Tropic.Good q6 false false q10) => have q33 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q32 :);
                                              have q34 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                              (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _
                                              (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))) _ q35 :);
                                              (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 3))))) q36 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q40 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q31
                                              (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q40 :); have q45 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) =>
                                              have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q24
                                              (Tropic.Pack.spot (Nat.pow 11 0)) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.rzNeg q6 q11 _ q12)) _ q42 :); (Tropic.Lin.finish _ _ _ _ false _
                                              (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q43 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q48 := (fun (q22 : Tropic.Good q6 true false q8) =>
                                              have q46 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 x w) xw) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 q46 :) :); have q50 := (fun
                                              (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1))
                                              (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                              (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                              (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 :);
                                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q51 (Classical.byContradiction q38) :)
                                            exact Classical.byContradiction q53))]
  exact div_le_div_of_nonneg_right (u.second_reading hp hwx hw yw r.1 b _) hh.le

/-- Two arc readings share one budget: full bar at width `x` and
short bar at width one. -/
theorem twin_heat (hx : z.Slim x) (r : SliceOK p a b)
    {h : z.G.R} (h₀ : 0 < h) (h₁ : h < 1) :
    z.heat p x (z.bind U p x) a b / z.B +
      z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b / h ≤
      (z.mass U * (z.G.res x+1+h)) * z.G.res (share p a b) := by
  have hwx := z.slim_width hx
  have one : z.Width 1 := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                              have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                              let q13 := q2.toSettings
                              have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                              have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                              have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                              have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1)
                                (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                              exact Classical.byContradiction q19)
  let f a b := z.heat p x (z.bind U p x) a b / z.B +
    z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b / h
  refine spiral_res (f := f) (z.small_num hp) ?_ ?_ ?_ r
  · unfold f
    simp only [div_eq_mul_inv]
    exact fun I =>
            plot_fun fun J r x_1 a =>
              plot_fun fun J_1 r x_2 a =>
                Plot.app
                  (Plot.app (Scale.legal_add J_1)
                    (Plot.app
                      (Plot.app (Scale.legal_mul J_1)
                        (Plot.app
                          (Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (Plates.legal_heat z J_1) (legal_auto p J_1))
                                (legal_auto x J_1))
                              (legal_auto (Plates.bind z U p x) J_1))
                            (Plot.app (Plot.asLegal ‹Plot x_1› J_1)
                              (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                          ‹Plot x_2›))
                      (legal_auto (Params.B z.toParams)⁻¹ J_1)))
                  (Plot.app
                    (Plot.app (Scale.legal_mul J_1)
                      (Plot.app
                        (Plot.app
                          (Plot.app
                            (Plot.app (Plot.app (Plates.legal_heat z J_1) (legal_auto p J_1))
                              (legal_auto 1 J_1))
                            (legal_auto (Sub.roll (Plates.bind z U p 1) (Params.B z.toParams - h)) J_1))
                          (Plot.app (Plot.asLegal ‹Plot x_1› J_1)
                            (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                        ‹Plot x_2›))
                    (legal_auto h⁻¹ J_1))
  · intro a b c r ab bc
    unfold f
    rw [add_add_add_comm _ _ (_ / _) (_ / _), ← add_div, ← add_div]
    exact add_le_add
      (div_le_div_of_nonneg_right (z.heat_add hp hwx _ r ab bc) z.B_pos.le)
      (div_le_div_of_nonneg_right (z.heat_add hp one _ r ab bc) h₀.le)
  · intro a b r s
    have j := u.small_heat hp hx r s (h := h.val) (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                       have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Scale.R.val h)
                                                       have q5 := @Iff.mpr (0 < Scale.R.val h) (¬Tropic.Good q3 true true (Scale.R.val h)) q4 (@Iff.mp _ _ q4 (@Iff.mp _ _ (@RTrop.lt _ _ h) h₀))
                                                       exact Classical.byContradiction (fun (q1 : ¬0 < Scale.R.val h) => q1 q5))) (by 
                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                  let q4 := Tropic.Step.one q3
                                                                  let q5 := Tropic.Op.sub q3 (Scale.R.val h) q4
                                                                  have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h_1 => Scale.R.val h) fun h_1 =>
                                                                    Tropic.Op.sub q3 q4 (Scale.R.val h)) }) 0 q5 9 rfl rfl
                                                                  have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h_1 => Scale.R.val h) fun h_1 =>
                                                                    Tropic.Op.sub q3 q4 (Scale.R.val h)) }) 1 q4 9 rfl rfl
                                                                  have q8 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h_1 => Scale.R.val h) fun h_1 =>
                                                                    Tropic.Op.sub q3 q4 (Scale.R.val h)) }) 2 (Scale.R.val h) 9 rfl rfl
                                                                  have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 (Scale.R.val h) q4)
                                                                  have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) _ _ q8 q4 _ q7 (@Tropic.Op.subRow q3 q4 _))
                                                                  have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                                                  have q14 := fun (q12 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 (Scale.R.val h))) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val h) (@Scale.R.val z.G 1)) _
                                                                    (Tropic.Op.ltNot q3 (Scale.R.val h) q4) (Iff.mp (@RTrop.lt _ h _) h₁) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 _) (@Tropic.Step.sign_cover q3 _ q12))
                                                                  have q15 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h_1 => Scale.R.val h) fun h_1 =>
                                                                    Tropic.Op.sub q3 q4 (Scale.R.val h)) }) 3 (Tropic.Op.sub q3 q4 (Scale.R.val h)) 9 rfl rfl
                                                                  have q16 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 (Classical.byContradiction q14)
                                                                  have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q11) (Tropic.Pack.spot (Nat.pow 9 3)) q16
                                                                  have q21 := fun (q1 : ¬Scale.R.val h ≤ 1) => have q19 := (fun (q18 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q4) q18) :);
                                                                    (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h_1 => Scale.R.val h) fun h_1 =>
                                                                       Tropic.Op.sub q3 q4 (Scale.R.val h)) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q17 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q19 :)
                                                                  exact Classical.byContradiction q21)) (by rwa [Scale.res_val])
    rw [Scale.res_val,show z.G.res (x+1+h.val) = z.G.res x+1+h by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := z.toParams
                                                                   let q3 := q2.toSettings
                                                                   let q4 := q3.G
                                                                   let q5 := x + 1 + Scale.R.val h
                                                                   let q6 := Scale.res q4 q5
                                                                   let q7 := Scale.res q4 x
                                                                   let q8 := q7 + 1
                                                                   let q9 := q8 + h
                                                                   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                                   let q13 := Scale.v q4
                                                                   let q14 := Tropic.Step.one q12
                                                                   let q16 := Scale.R.val q6
                                                                   let q17 := q5 - q16
                                                                   let q19 := Tropic.Step.two q12
                                                                   let q20 := Tropic.Op.sub q12 q16 (Scale.R.val q8 + Scale.R.val h)
                                                                   let q21 := q3.bar
                                                                   let q22 := Scale.v q3.h
                                                                   let q23 := Scale.R.val q7
                                                                   let q24 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q23 (@Scale.R.val q4 1)
                                                                   let q25 := x - q23
                                                                   let q26 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                                   have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let q28 := Tropic.Op.sub q12 (Scale.v ⊥) q26
                                                                   let q29 : (Tropic.Basis q12) := { base := nat_lit 25, env := Tropic.fork q12 (nat_lit 10) (Tropic.fork q12 (nat_lit 4) (Tropic.fork q12 (nat_lit 1) (Tropic.fork q12
                                                                                                       (nat_lit 0) (fun (h : ℕ) => q14) fun (h : ℕ) => q5) (Tropic.fork q12 (nat_lit 2) (fun (h : ℕ) => x) (Tropic.fork q12 (nat_lit 3) (fun
                                                                                                       (h : ℕ) => q21) fun (h : ℕ) => q22))) (Tropic.fork q12 (nat_lit 7) (Tropic.fork q12 (nat_lit 5) (fun (h : ℕ) => Tropic.Step.cost q12 q22)
                                                                                                       (Tropic.fork q12 (nat_lit 6) (fun (h : ℕ) => q13) fun (h : ℕ) => Tropic.Step.cost q12 q13)) (Tropic.fork q12 (nat_lit 8) (fun (h : ℕ) =>
                                                                                                       q17) (Tropic.fork q12 (nat_lit 9) (fun (h : ℕ) => q20) fun (h : ℕ) => q23)))) (Tropic.fork q12 (nat_lit 16) (Tropic.fork q12 (nat_lit 13)
                                                                     (Tropic.fork q12 (nat_lit 11) (fun (h : ℕ) => q24) (Tropic.fork q12 (nat_lit 12) (fun (h_1 : ℕ) => Scale.R.val h) fun (h_1 : ℕ) => Scale.R.val q8 + Scale.R.val h))
                                                                     (Tropic.fork q12 (nat_lit 14) (fun (h : ℕ) => q16) (Tropic.fork q12 (nat_lit 15) (fun (h : ℕ) => x + OfNat.ofNat (nat_lit 1)) fun (h : ℕ) => q25))) (Tropic.fork q12
                                                                     (nat_lit 19) (Tropic.fork q12 (nat_lit 17) (fun (h_1 : ℕ) => Tropic.Op.sub q12 q14 (Scale.R.val h)) (Tropic.fork q12 (nat_lit 18) (fun (h : ℕ) => q26) fun (h : ℕ) =>
                                                                     OfNat.ofNat (nat_lit 2))) (Tropic.fork q12 (nat_lit 20) (fun (h : ℕ) => Tropic.Op.sub q12 (Scale.v ⊥) (OfNat.ofNat (nat_lit 2))) (Tropic.fork q12 (nat_lit 21) (fun
                                                                     (h : ℕ) => Scale.v ⊥) fun (h : ℕ) => q28)))) }
                                                                   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q29 10 q23 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _
                                                                     (Tropic.spot_intro q12 q29 11 q24 25 rfl rfl) (@Eq.refl (Hy ℝ) q24)
                                                                   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q29 q24 _ (Tropic.spot_intro q12 q29 11 q24 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 12 _ 25 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q12 q29 13 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q29 q20 _ (@Tropic.spot_intro q12 q29 9 q20 25 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q12 q29 13 _ 25 rfl rfl) q16 _ (@Tropic.spot_intro q12 q29 14 q16 25 rfl rfl) (@Tropic.Op.subRow q12 q16 _))
                                                                   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 x _ (@Tropic.spot_intro q12 q29 2 x 25 rfl rfl) q14 _
                                                                     (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 15 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 _ _
                                                                     (@Tropic.spot_intro q12 q29 15 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 12 _ 25 rfl rfl) q5 _ (@Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) rfl))
                                                                   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q29 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 14 q16 25 rfl rfl) _ _
                                                                     (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) (Tropic.Op.subRow q12 q5 q16)
                                                                   have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 q25 _ (@Tropic.spot_intro q12 q29 16 q25 25 rfl rfl) q23 _
                                                                     (Tropic.spot_intro q12 q29 10 q23 25 rfl rfl) x _ (@Tropic.spot_intro q12 q29 2 x 25 rfl rfl) (@Tropic.Op.subRow q12 x q23)))
                                                                   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34)
                                                                   have q39 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v (Params.bigger q2)) q21 q14) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                                                   let q40 := Scale.v q3.r
                                                                   have q41 := Tropic.Step.cmp_link q12 q40 q21 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q39)
                                                                   let q42 := Scale.v (Params.d q2)
                                                                   let q43 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q42 q40) q22) q13
                                                                   have q44 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q43)
                                                                   have q45 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q44)
                                                                   have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 3 q21 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                                     (Tropic.Step.cmp_z _ _ _ _ q39) q45
                                                                   have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 3 q21 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (@Params.gaps_d q2))) q41 _ q46 (@Tropic.checked q12 q29 _ 25 rfl rfl)
                                                                   have q48 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                   have q49 := @Iff.mp _ (¬Tropic.Cmp q12 q40 q22 q14) (@Iff.refl _) (And.left (And.right q48))
                                                                   have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl)
                                                                   have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q50) _ (@Tropic.Mag.plus q12 q29 q43 _ (@Tropic.Mag.marked q12 q29 q43 q22 _
                                                                     (@Tropic.spot_intro q12 q29 5 _ 25 rfl rfl) (@Tropic.Mag.rightMark q12 q43 _ q22 q44)) _ (@Tropic.Mag.weak q12 q29 q43 q19 q22 _
                                                                     (Tropic.spot_intro q12 q29 4 q22 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 5 _ 25 rfl rfl) (@Tropic.Step.cost_lb q12 q22) (@Tropic.Step.cmp_z q12 q40 q22 q14 q49)
                                                                     (@Tropic.Mag.twoMark q12 q43)))
                                                                   have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 4 q22 25 rfl rfl) q49 q41 _ q51
                                                                     (@Tropic.checked q12 q29 _ 25 rfl rfl)
                                                                   have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q29 7 _ 25 rfl rfl) (@Tropic.Mag.rightMark q12 q43 _ q13 (Tropic.Mag.rootMark q12 q43))
                                                                   have q54 := @Iff.mp _ (¬Tropic.Cmp q12 q22 q13 q14) (@Iff.refl _) (@And.right _ _ (And.right q48))
                                                                   have q55 := Tropic.spot_intro q12 q29 7 (Tropic.Step.cost q12 q13) 25 rfl rfl
                                                                   have q56 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q29 6 q13 25 rfl rfl) _ _ q55 (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q54)
                                                                     (Tropic.Mag.twoMark q12 q43)
                                                                   have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q50) _ (Tropic.Mag.plus _ _ _ _ q53 _ q56)
                                                                   have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 6 q13 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (And.right q48))) q41 _ q57 (@Tropic.checked q12 q29 _ 25 rfl rfl)
                                                                   have q59 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q52) q58
                                                                   have q61 := fun (q38 : ¬Tropic.Cmp q12 q13 x q14) => have q60 := (Tropic.Mag.joinOut _ _ _ _ q59 (@Tropic.Mag.forceOut q12 q29 q43 q13 q14 _
                                                                     (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) x _ (@Tropic.spot_intro q12 q29 2 x 25 rfl rfl) q38 q41 _ (@Tropic.Mag.weak q12 q29 q43 q42 x _
                                                                     (@Tropic.spot_intro q12 q29 2 x 25 rfl rfl) q14 _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) (@And.right _ _ hwx) (@Tropic.Step.cmp_z q12 q13 x q14 q38)
                                                                     (@Tropic.Mag.leftMark q12 q43 q42 q40 (Tropic.Mag.leftMark _ _ _ _ q44))) (@Tropic.checked q12 q29 _ 25 rfl rfl)) :); (Tropic.Mag.finish _ _ q60 :)
                                                                   have q62 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) (Classical.byContradiction q61)
                                                                   have q63 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q25) (@Iff.refl _) q62
                                                                   let q69 := Scale.R.val q9
                                                                   have q89 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q12 q29 _ (@Tropic.Lin.radd q12 q29 x _ (Tropic.spot_intro q12 q29 2 x 25 rfl rfl) q14 _
                                                                     (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 15 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q29 _ _
                                                                     (@Tropic.spot_intro q12 q29 15 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 12 _ 25 rfl rfl) q5 _ (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) rfl))
                                                                   have q92 := Tropic.spot_intro q12 q29 12 (Scale.R.val h) 25 rfl rfl
                                                                   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 17 _ 25 rfl rfl) _ _ q92 q14 _
                                                                     (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) (@Tropic.Op.subRow q12 q14 _))) _ q32
                                                                   have q94 := Tropic.Lin.ofGood _ _ true (Scale.R.val h) false _ _ (Tropic.spot_intro q12 q29 2 x 25 rfl rfl) (@And.left _ _ hwx)
                                                                   have q95 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Scale.R.val h) _ q93) (Tropic.Pack.spot (Nat.pow 25 2)) q94
                                                                   have q98 := fun (q96 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q14 (Scale.R.val h))) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val h)
                                                                     (@Scale.R.val q4 1)) _ (Tropic.Op.ltNot q12 (Scale.R.val h) q14) (Iff.mp (@RTrop.lt q4 h 1) h₁) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q14 _)
                                                                     (@Tropic.Step.sign_cover q12 _ q96))
                                                                   have q99 := Tropic.Lin.ofGood _ _ _ (Scale.R.val h) _ _ _ (@Tropic.spot_intro q12 q29 17 _ 25 rfl rfl) (Classical.byContradiction q98)
                                                                   have q103 := fun (q91 : ¬Tropic.Promo q12 true (Scale.R.val h) q5) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) q91 :);
                                                                     have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 17)) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) q100 :);
                                                                     (Tropic.Lin.finish q12 q29 true (Scale.R.val h) true (Tropic.Pack.spot (Nat.pow 25 12)) q92 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 12)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q101) 1 (@Tropic.checked q12 q29 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 _ _)
                                                                     (@Iff.mp _ _ (@RTrop.lt q4 _ h) h₀)) :)
                                                                   have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
                                                                   have q106 := Tropic.Op.ltNot q12 (Tropic.Step.zero q12) (Scale.R.val h)
                                                                   let q107 := Tropic.Op.inv q12 (Scale.R.val h)
                                                                   have q108 := Tropic.Step.inv_good q12 (Scale.R.val h) q107 rfl true true
                                                                   have q109 := Tropic.Step.inv_good q12 (Scale.R.val h) q107 rfl false false
                                                                   have q112 := fun (q105 : Tropic.Good q12 false false (Scale.R.val h)) => have q110 := (Iff.mp q108 (Tropic.Step.of_zero _ _ true (Iff.mpr q109 q105)) :);
                                                                     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) (Scale.R.val h)) (¬Tropic.Good q12 true true (Scale.R.val h)) q106 (Iff.mp (@RTrop.lt q4 0 h) h₀) q110 :)
                                                                   have q120 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 17 _ 25 rfl rfl) _ _ q92 q14 _
                                                                     (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) (@Tropic.Op.subRow q12 q14 _))) 2
                                                                   have q121 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q29 19 2 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.Op.castRow q12 2)
                                                                   have q122 := Tropic.spot_intro q12 q29 21 (Scale.v ⊥) 25 rfl rfl
                                                                   have q123 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q29 22 q28 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 18 q26 25 rfl rfl) _ _ q122 (Tropic.Op.subRow q12
                                                                     (Scale.v ⊥) q26)
                                                                   have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 20 _ 25 rfl rfl) _ _
                                                                     (Tropic.spot_intro q12 q29 19 2 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 21 _ 25 rfl rfl) (@Tropic.Op.subRow q12 _ _))) _ q123
                                                                   have q125 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q120 _ q121) _ q124
                                                                   have q126 := Tropic.Lin.ofZero _ _ true (Scale.R.val h) _ q125
                                                                   have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 17)) q99 2
                                                                   have q128 := Tropic.spot_intro q12 q29 20 (Tropic.Op.sub q12 (Scale.v ⊥) 2) 25 rfl rfl
                                                                   have q129 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 _ _) Scale.v_bot)
                                                                   have q130 := Tropic.Lin.ofGood _ _ _ (Scale.R.val h) _ _ _ q128 q129
                                                                   have q132 := @Iff.mp _ (Tropic.Good q12 false false q28) (Tropic.Op.eqSub q12 (Scale.v ⊥) q26) rfl
                                                                   have q133 := Tropic.Lin.ofGood q12 q29 true (Scale.R.val h) true q28 (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.spot_intro q12 q29 22 q28 25 rfl rfl)
                                                                     (Tropic.Step.of_zero _ _ true q132)
                                                                   have q138 := fun (q119 : ¬Tropic.Promo q12 true (Scale.R.val h) q26) => have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                     (Tropic.spot_intro q12 q29 18 q26 25 rfl rfl) q119 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))) q131 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 25 22))) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 20)) q130 _ q134 :);
                                                                     have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q126 _ q127) _ q135 :);
                                                                     (Tropic.Lin.finish q12 q29 true (Scale.R.val h) true (Tropic.Pack.spot (Nat.pow 25 12)) q92 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 25 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                        (Tropic.Pack.spot (Nat.pow 25 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.spot
                                                                        (Nat.pow 25 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot
                                                                        (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 25 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))))) q136 1
                                                                        (@Tropic.checked q12 q29 _ 25 rfl rfl) (@Iff.mp _ _ q106 (Iff.mp (@RTrop.lt q4 0 h) h₀)) :)
                                                                   have q139 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138)
                                                                   have q140 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q29 18 q26 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) (@And.left _ _
                                                                     (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q19 _ _ q139 q112) (Tropic.Mag.twoMark q12 q13)
                                                                   have q146 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103)
                                                                   have q150 := Tropic.Mag.rootMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q13 q42) q40) q22)
                                                                   have q151 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q150)
                                                                   have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 3 q21 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (@Params.gaps_d q2))) q41 _ (@Tropic.Mag.weak q12 q29 _ q40 q21 _ (Tropic.spot_intro q12 q29 3 q21 25 rfl rfl) q14 _
                                                                     (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.rightMark q12 _ _ q40
                                                                     (Tropic.Mag.leftMark _ _ _ _ q150))) (@Tropic.checked q12 q29 _ 25 rfl rfl)
                                                                   have q156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q29 _ _ q50) _ (@Tropic.Mag.plus q12 q29 _ _ (@Tropic.Mag.marked q12 q29 _ q22 _
                                                                     (@Tropic.spot_intro q12 q29 5 _ 25 rfl rfl) (@Tropic.Mag.rightMark q12 _ _ q22 q150)) _ (@Tropic.Mag.weak q12 q29 _ q19 q22 _
                                                                     (Tropic.spot_intro q12 q29 4 q22 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 5 _ 25 rfl rfl) (@Tropic.Step.cost_lb q12 q22) (@Tropic.Step.cmp_z q12 q40 q22 q14 q49)
                                                                     (@Tropic.Mag.twoMark q12 _)))
                                                                   have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 4 q22 25 rfl rfl) q49 q41 _ q156
                                                                     (@Tropic.checked q12 q29 _ 25 rfl rfl)
                                                                   have q159 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q29 _ _ q50) _ (@Tropic.Mag.plus q12 q29 _ _ (@Tropic.Mag.marked q12 q29 _ q13 _ q55
                                                                     (@Tropic.Mag.leftMark q12 _ q13 q42 q151)) _ (@Tropic.Mag.weak q12 q29 _ q19 q13 _ (Tropic.spot_intro q12 q29 6 q13 25 rfl rfl) _ _ q55 (Tropic.Step.cost_lb q12 q13)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q54) (@Tropic.Mag.twoMark q12 _)))
                                                                   have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 6 q13 25 rfl rfl) q54 q41 _ q159
                                                                     (@Tropic.checked q12 q29 _ 25 rfl rfl)
                                                                   have q162 := fun (q1 : ¬q6 = q9) => have q66 := (fun (q64 : Tropic.Good q12 false false q20) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q6 q9) (@Iff.mpr _ _
                                                                     (@Tropic.Op.eqSub q12 q16 _) q64)) :); have q70 := (fun (q68 : q16 = q69) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q6 q9) q68) :); have q71 := (Tropic.Op.impApp _ _
                                                                     (@Scale.R.gap q4 q6 q9) (Iff.mpr (@Iff.refl _) q70) :); have q73 := (fun (q67 : ¬Tropic.Cmp q12 q13 q14 q20) => @Iff.mp _ (¬¬Grow q13 1 (q16 - q69)) (@Iff.refl _) q71
                                                                     (@Iff.mpr _ _ (@Iff.refl _) q67) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 9 q20 25 rfl rfl)
                                                                     (Classical.byContradiction q73) q41 (Tropic.Mag.rootMark q12 q13) :); have q77 := (fun (q37 : Tropic.Cmp q12 q19 q20 q25) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q12 q29 9 q20 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 16 q25 25 rfl rfl) q37 q66 (Tropic.Mag.twoMark q12 q13) :);
                                                                     have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 16 q25 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) q63
                                                                     (Tropic.Step.cmp_link _ _ _ _ q37 q66) _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) (@Tropic.checked q12 q29 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :);
                                                                     have q78 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q29 16 q25 25 rfl rfl) q77 :); have q82 := (fun (q18 : ¬Tropic.Cmp q12 q19 q20 q17) =>
                                                                     have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q29 8 q17 25 rfl rfl) q18 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 25 8))) q36 (Tropic.Pack.spot (Nat.pow 25 16)) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q35) _ q79 :);
                                                                     (Tropic.Lin.finish q12 q29 false q20 false (Tropic.Pack.spot (Nat.pow 25 9)) (@Tropic.spot_intro q12 _ 9 q20 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 25 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
                                                                     (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 16)))) q80 0 (@Tropic.checked q12 q29 _ 25 rfl rfl) q66 :) :);
                                                                     have q83 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q66 :); have q85 := (fun (q15 : ¬Tropic.Cmp q12 q13 q14 q17) =>
                                                                     have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 8 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 0 q14 25 rfl rfl) q15 q83 _
                                                                     (@Tropic.Mag.plus q12 q29 q13 _ q74 _ (@Tropic.Mag.weak q12 q29 q13 q19 q20 _ (Tropic.spot_intro q12 q29 9 q20 25 rfl rfl) q17 _
                                                                     (Tropic.spot_intro q12 q29 8 q17 25 rfl rfl) (Classical.byContradiction q82) q66 (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q29 _ 25 rfl rfl) :);
                                                                     (Tropic.Mag.finish _ _ q84 :) :); have q87 := (fun (q10 : Tropic.Cmp q12 q13 q5 q14) => @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                     (@Scale.res_approx q4 q5) q10) (Classical.byContradiction q85) :); have q115 := (fun (q90 : Tropic.Cmp q12 q19 q5 q14) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) q90 (Tropic.Step.cmp_link _ q19 _ _ q104 q112)
                                                                     (Tropic.Mag.twoMark q12 q13) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _
                                                                     (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) q87 q41 _ q113 (@Tropic.checked q12 q29 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :) :);
                                                                     have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ q89 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 25 0))) q116 :); have q143 := (fun (q118 : Tropic.Cmp q12 q19 q5 (Scale.R.val h)) => have q141 := (Tropic.Mag.plus _ _ _ _ q140 _
                                                                     (@Tropic.Mag.plus q12 q29 q13 _ (@Tropic.Mag.weak q12 q29 q13 q19 _ _ q92 q26 _ (Tropic.spot_intro q12 q29 18 q26 25 rfl rfl) q139 q112 (Tropic.Mag.twoMark q12 q13)) _
                                                                     (@Tropic.Mag.weak q12 q29 q13 q19 q5 _ (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) _ _ q92 q118 (Tropic.Step.cmp_link _ q19 _ _ q104 q112)
                                                                     (Tropic.Mag.twoMark q12 q13))) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) _ _
                                                                     (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) q87 q41 _ q141 (@Tropic.checked q12 q29 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q142 :) :); have q148 := (fun
                                                                     (q88 : ¬Tropic.Cmp q12 q19 q5 x) => have q144 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q29 2 x 25 rfl rfl) q88 :);
                                                                     have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q92 q143) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 25 2))) q144 :); (Tropic.Lin.finish q12 q29 true q5 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 0)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 12)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q145) 0 (@Tropic.checked q12 q29 _ 25 rfl rfl) q146 :) :);
                                                                     have q149 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) (Tropic.Step.cmp_link _ q19 _ _ q104 q112) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q12 q29 2 x 25 rfl rfl) _ _ (Tropic.spot_intro q12 q29 0 q14 25 rfl rfl) (@And.right _ _ hwx) q149 (Tropic.Mag.rightMark _ _ _ _ q151) :);
                                                                     have q153 := (Tropic.Mag.plus _ _ _ _ q152 _ (@Tropic.Mag.weak q12 q29 _ q19 q5 _ (Tropic.spot_intro q12 q29 1 q5 25 rfl rfl) x _
                                                                     (Tropic.spot_intro q12 q29 2 x 25 rfl rfl) (Classical.byContradiction q148) (Tropic.Step.cmp_link _ q19 _ _ q104 q112) (@Tropic.Mag.twoMark q12 _)) :);
                                                                     have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q5 25 rfl rfl) q87 q41 _ q153
                                                                     (@Tropic.checked q12 q29 _ 25 rfl rfl) :); have q158 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q154 q155) q157 :);
                                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q158 q160) :)
                                                                   exact Classical.byContradiction q162)] at j
    exact j

omit u hp in
private theorem strip {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b m : K} (m₀ : 0 ≤ m) (h : ∀ x : K, 0 < x → x < 1 → a ≤ b + x*m) : a ≤ b := by
  by_contra! ba
  obtain ⟨x,x₀,hx⟩ := exists_between (show (0:K) < min 1 ((a-b)/(m+1)) from
    lt_min zero_lt_one (div_pos (sub_pos.mpr ba) (by linarith)))
  rw [lt_min_iff, lt_div_iff₀ (by linarith : 0 < m+1)] at hx
  linarith [h x x₀ hx.1]

theorem heat_bound (hx : z.Slim x) (r : SliceOK p a b) :
    z.heat p x (z.bind U p x) a b ≤
      z.B * (z.mass U * z.G.res x) * z.G.res (share p a b) := by
  rw [mul_assoc,← div_le_iff₀' z.B_pos]
  apply strip (z.mass_nonneg U)
  intro h h₀ h₁
  let c := a*p.num
  let T := (z.bind U p 1).roll (z.B-h)
  have hb : h ≤ z.B := h₁.le.trans (by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := z.toParams
                                                         let q3 := q2.toSettings
                                                         let q4 := q3.G
                                                         let q5 := q3.bar
                                                         let q6 := Scale.res q4 q5
                                                         have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                         let q10 := Scale.v q4
                                                         let q11 := Tropic.Step.one q9
                                                         have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (Params.bigger q2)) q5 q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                                         let q13 := Scale.v q3.r
                                                         have q14 := Tropic.Step.cmp_link q9 q13 q5 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                         let q15 := Scale.R.val q6
                                                         let q16 := q5 - q15
                                                         let q17 := Scale.v q3.h
                                                         let q18 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q16) fun h => q11) (Tropic.fork q9 2 (fun h => q5) fun h => q17))
                                                                                            (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q17) fun h => q10) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q10)
                                                           (Tropic.fork q9 7 (fun h => q15) fun h => Tropic.Op.sub q9 q11 q15))) }
                                                         have q19 := Tropic.spot_intro q9 q18 4 (Tropic.Step.cost q9 q17) 7 rfl rfl
                                                         let q20 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q13 q17) q10
                                                         have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q20)
                                                         have q22 := Tropic.Mag.marked _ _ _ _ _ q19 (Tropic.Mag.rightMark _ _ _ _ q21)
                                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q17 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                         let q24 := Tropic.Step.two q9
                                                         have q25 := Tropic.Mag.weak q9 q18 q20 q24 q17 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q9 q18 3 q17 7 rfl rfl) (Tropic.Step.cost q9 q17) (Tropic.Pack.spot
                                                           (Nat.pow 7 4)) q19 (Tropic.Step.cost_lb q9 q17) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q9 q20)
                                                         have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q11 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q22 _ q25)
                                                         have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q11 7 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                           (@Settings.on_h q3))) q14 _ q26 (@Tropic.checked q9 q18 _ 7 rfl rfl)
                                                         have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl)
                                                         have q29 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q18 6 _ 7 rfl rfl) (@Tropic.Mag.rightMark q9 q20 _ q10 (Tropic.Mag.rootMark q9 q20))
                                                         have q30 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q10 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                         have q31 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q18 5 q10 7 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 6 _ 7 rfl rfl) (Tropic.Step.cost_lb q9 q10)
                                                           (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q9 q20)
                                                         have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q28) _ (Tropic.Mag.plus _ _ _ _ q29 _ q31)
                                                         have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 q10 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                           (@Settings.on_h q3))) q14 _ q32 (@Tropic.checked q9 q18 _ 7 rfl rfl)
                                                         have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                           (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.leftMark _ _ _ _ q21)
                                                         have q37 := fun (q7 : ¬Tropic.Cmp q9 q10 q5 q11) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl) _ _
                                                           (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl) q7 q14 _ q34 (@Tropic.checked q9 q18 _ 7 rfl rfl) :); have q36 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q33) q35 :);
                                                           (Tropic.Mag.finish _ _ q36 :)
                                                         have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q5) (Classical.byContradiction q37)
                                                         have q39 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q16) (@Iff.refl _) q38
                                                         have q43 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 8 _ 7 rfl rfl) q15 _
                                                           (Tropic.spot_intro q9 q18 7 q15 7 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl) (@Tropic.Op.subRow q9 q11 q15)))
                                                         have q61 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                         have q62 := @Iff.mp (0 < q5) (¬Tropic.Good q9 true true q5) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q5) q61
                                                         have q67 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                           (@Settings.on_u q3))) q14
                                                         have q70 := fun (q1 : ¬1 ≤ q6) => have q47 := (fun (q45 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q11 q15)) => q1 (@Iff.mpr _ _ (@RTrop.le q4 _ q6) (@Iff.mpr _ _
                                                           (@Tropic.Op.leSub q9 q11 q15) (@Tropic.Step.sign_cover q9 _ q45))) :); have q48 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q9 q18 8 _ 7 rfl rfl)
                                                           (Classical.byContradiction q47) :); have q56 := (fun (q41 : Tropic.Promo q9 true q5 q15) => have q51 := (fun (q42 : ¬Tropic.Cmp q9 q24 q15 q11) =>
                                                           have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl) q42 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 7 1))) q44 (Tropic.Pack.spot (Nat.pow 7 8)) q48 :); (Tropic.Lin.finish q9 q18 true q15 true (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.spot_intro q9 q18 7 q15 7 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 7 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.spot (Nat.pow 7 8)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q49) 0
                                                           (@Tropic.checked q9 q18 _ 7 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q41) :) :); have q52 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41)
                                                           (Tropic.Step.cmp_z _ _ _ _ q12) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 7 q15 7 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl)
                                                           (Classical.byContradiction q51) q52 (Tropic.Mag.twoMark q9 (Scale.v (Params.d q2))) :); have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q24 q5 _
                                                           (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 7 q15 7 rfl rfl) (@Tropic.Step.promo_cmp q9 q5 q15 _ q41) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                           (@Tropic.Mag.twoMark q9 _)) _ q53 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl)
                                                           (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q14 _ q54 (@Tropic.checked q9 q18 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :);
                                                           have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 7 q15 7 rfl rfl) q56 :); have q64 := (fun (q40 : ¬Tropic.Promo q9 true q5 q16) =>
                                                           have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q16 7 rfl rfl) q40 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 7 7))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q5 _
                                                           (@Tropic.Lin.radd q9 q18 q16 _ (@Tropic.spot_intro q9 q18 0 q16 7 rfl rfl) q15 _ (@Tropic.spot_intro q9 q18 7 q15 7 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl)
                                                           (@Tropic.Op.subRow q9 q5 q15))) _ q59 :); (Tropic.Lin.finish q9 q18 true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q60 0 (@Tropic.checked q9 q18 _ 7 rfl rfl) q62 :) :);
                                                           have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Step.cmp_link _ q24 _ _ q65 (Tropic.Step.cmp_z _ _ _ _ q12) :);
                                                           have q68 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q18 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q16 7 rfl rfl) q65 (Tropic.Step.cmp_z _ _ _ _ q12)
                                                           (Tropic.Mag.twoMark q9 q10) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q39 q66 _
                                                           (Tropic.Mag.plus _ _ _ _ q67 _ q68) (@Tropic.checked q9 q18 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :)
                                                         exact Classical.byContradiction q70))
  have one : z.Width 1 := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                              have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                              let q13 := q2.toSettings
                              have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                              have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                              have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                              have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1)
                                (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                              exact Classical.byContradiction q19)
  have d : T.dim/h = z.mass U := by
    unfold T
    rw [(u.free_bind hp one).dim_roll,max_eq_left (sub_nonneg.mpr hb),
      sub_sub_cancel,max_eq_left h₀.le,Scale.res_one,mul_one,mul_div_cancel_left₀ _ h₀.ne']
  have both : z.mass U ≤ z.heat p 1 T a b / h + z.heat p 1 T b c / h := by
    rw [← d,← add_div]
    exact div_le_div_of_nonneg_right (z.heat_compl hp one T r) h₀.le
  have base := u.twin_heat hp (show z.Slim 0 by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toParams
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (Params.ledge q2)) (Tropic.fork q4 1 (fun h => Params.ledge q2) fun h => x) }) 2 x 7 rfl rfl
                                                 have q6 := Tropic.Lin.ofGood _ _ true (Params.ledge q2) false _ _ q5 (And.left hx)
                                                 have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (Params.ledge q2)) (Tropic.fork q4 1 (fun h => Params.ledge q2) fun h => x) }) 0
                                                   (Tropic.Op.sub q4 x (Params.ledge q2)) 7 rfl rfl
                                                 have q8 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x (Params.ledge q2))) (@Tropic.Op.leSub q4 x _) (@And.right _ _ hx)
                                                 have q9 := Tropic.Lin.ofGood _ _ _ (Params.ledge q2) _ _ _ q7 q8
                                                 have q10 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q9
                                                 have q11 := Tropic.Lin.ofZero _ _ true (Params.ledge q2) _ (@Tropic.Lin.radd q4 _ _ _ q7 _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) x _ q5 (@Tropic.Op.subRow q4 x _))
                                                 have q13 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                 have q17 := fun (q1 : ¬Params.Slim q2 0) => have q15 := (fun (q12 : Tropic.Good q4 true false (Params.ledge q2)) => have q14 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 0)
                                                   (0 ≤ Params.ledge q2) (Tropic.Step.of_zero _ _ true q13) q12 :); (q1 q14 :) :);
                                                   (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (Params.ledge q2)) (Tropic.fork q4 1 (fun h => Params.ledge q2) fun h => x) }) true
                                                      (Params.ledge q2) false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                      (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q15 :)
                                                 exact Classical.byContradiction q17)) r.compl h₀ h₁
  rw [Scale.res_zero,share_compl r] at base
  have nn : 0 ≤ z.heat p 0 (z.bind U p 0) b c / z.B :=
    div_nonneg (Sub.dim_nonneg _) z.B_pos.le
  unfold T c at *
  linarith [u.twin_heat hp hx r h₀ h₁]

/-- Exact horizontal balance on middle-window binding. -/
theorem heat_eq (hx : z.Slim x) (r : SliceOK p a b) :
    z.heat p x (z.bind U p x) a b =
      z.B * (z.mass U * z.G.res x) * z.G.res (share p a b) := by
  apply le_antisymm (u.heat_bound hp hx r)
  have l := u.heat_bound hp hx r.compl
  rw [share_compl r] at l
  have w := z.slim_width hx
  have e := z.heat_compl hp w (z.bind U p x) r
  rw [(u.free_bind hp w).dim] at e
  linarith

theorem arc (hx : z.Slim x) (ha : 0 < a) (b) :
    (z.arc p x a b).image (z.bind U p x) ≤ z.bind U p x := by
  have w := z.slim_width hx
  have f := z.arc_on hp w ha
  rcases le_total b a with ba|ab
  · rw [f.of_le ba,Hom.image_le]
    intro _ _ _
    simp
  rcases le_total (a*p.num) b with cb|bc
  · rw [f.of_ge cb,image_identity]
  have r : SliceOK p a b := ⟨ha,ab,bc⟩
  rw [← Sub.leak_eq_zero,(f.proj b).leak, ← f.right,
    ← RadialView.slice,z.arc_step hp w ha ab bc le_rfl,
    ← Plates.heat, ← Plates.heat,u.heat_eq hp hx r,u.heat_eq hp hx r.compl,
    share_compl r,(u.free_bind hp w).dim]
  ring

end Sync
end OAI.NumberTheory.RankCircuits.Square
