-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Uri

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

/-- Saturation by the full integer action. -/
def Full (U : (z.V 1).Sub) : Prop := ∀ M, m.paddle.Stores (m.spread U) M

variable {m} {U : (z.V 1).Sub}

lemma Full.wheel (h : m.Full U) (a) :
    (m.wheel a).image (m.spread U) ≤ m.spread U := h _

variable [SectionPage z]

lemma Full.vx (h : m.Full U) {A} (p : z.Pass x y A) :
    (z.vx x y A).image (m.reach U x) ≤ m.reach U y := by
  rw [Hom.image_le_iff]
  intro a ha
  rw [mem_reach] at ha ⊢
  rw [m.enter_vx p]
  exact h _ (Hom.mem_image_of_mem _ ha)

variable {w : ℝˢ}

lemma Full.linkUp (h : m.Full U) (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (e : x + y =ₐ[z.sharp.v] w) :
    (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y)) ≤ m.reach U w := by
  rw [Hom.image_le_iff]; intro a ha
  obtain ⟨hl,hr⟩ := Sub.mem_prod.mp ha
  rw [Plates.linkUp,Hom.copair_apply]
  exact Sub.add_mem _ (h.vx (hx.pass hw (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             let q3 := Scale.v q2.sharp
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := x - w
                                             let q7 := max q6 0
                                             let q8 := Tropic.Op.sub q5 q7 q6
                                             let q9 := Tropic.Step.zero q5
                                             let q10 := Tropic.Op.sub q5 q7 q9
                                             let q11 := x + y - w
                                             let q12 := Tropic.Step.one q5
                                             let q13 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => w) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q8)
                                                                                fun h => q7))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q10) (Tropic.fork q5 6 (fun h => q9) fun h => y)) (Tropic.fork q5 8 (fun h => x + y)
                                               (Tropic.fork q5 9 (fun h => q11) fun h => q12))) }
                                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 w 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 x 21 rfl rfl)
                                               (Tropic.Op.subRow q5 x w)
                                             have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl)
                                               (Tropic.Op.subRow q5 q7 q6)
                                             have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                             have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 w 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 (x + y) 21 rfl rfl)
                                               (Tropic.Op.subRow q5 (x + y) w)
                                             have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 x _ (Tropic.spot_intro q5 q13 2 x 21 rfl rfl) y _ (@Tropic.spot_intro q5 q13 7 y 21 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 q13 8 _ 21 rfl rfl) rfl)) _ q17
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 5 q10 21 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 6 q9 21 rfl rfl) q7 _
                                               (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) (@Tropic.Op.subRow q5 q7 q9))) _ q18
                                             have q20 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q19)
                                             have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                             have q22 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q13 6 q9 21 rfl rfl) q21
                                             have q23 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 21 6)) q22
                                             have q25 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 5 q10 21 rfl rfl) q9 _
                                               (Tropic.spot_intro q5 q13 6 q9 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) (@Tropic.Op.subRow q5 q7 q9)))
                                             have q26 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q13 6 q9 21 rfl rfl) rfl
                                             let q31 := q2.bar
                                             have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q31 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q33 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q31 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q32)
                                             have q39 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q5 q13 7 y 21 rfl rfl) (@And.left _ _ hy)
                                             let q44 := Tropic.Step.two q5
                                             have q45 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rzPlus q5 q13 _ q14 _ (@Tropic.Lin.rzNeg q5 q13 _ q15)) _ (@Tropic.Lin.rzPlus q5 q13 _
                                               (@Tropic.Lin.radd q5 q13 x _ (Tropic.spot_intro q5 q13 2 x 21 rfl rfl) y _ (Tropic.spot_intro q5 q13 7 y 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 (x + y) 21 rfl rfl) rfl) _
                                               (@Tropic.Lin.rzNeg q5 q13 _ q17)))
                                             have q55 := Tropic.Lin.ofGood _ _ true y false _ _ (Tropic.spot_intro q5 q13 5 q10 21 rfl rfl) (Tropic.Op.maxY q5 q6 q9)
                                             have q59 := Tropic.Lin.ofGood _ _ _ y _ _ _ (Tropic.spot_intro q5 q13 6 q9 21 rfl rfl) q21
                                             have q60 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ y _ (Tropic.Lin.rzPlus _ _ _ q16 _ q19)) (Tropic.Pack.spot (Nat.pow 21 6)) q59
                                             have q90 := fun (q1 : ¬AlmostLE q3 x w) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 q3 q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q30) q33 :); have q36 := (fun (q24 : ¬Tropic.Good q5 false false q8) => have q27 := (Tropic.Lin.ofGood _ _ false q7 false _ _
                                               (Tropic.spot_intro q5 q13 5 q10 21 rfl rfl) (Tropic.Op.maxComp q5 q6 q9 q24) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q26 (Tropic.Pack.spot
                                               (Nat.pow 21 5)) q27 :); (Tropic.Lin.finish q5 q13 false q7 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q5 q13 _ 21 rfl rfl) q34 :) :);
                                               have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q13 3 q8 21 rfl rfl) q37 :);
                                               have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 10 q12 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) (Classical.byContradiction q30) q33
                                               (Tropic.Mag.rootMark q5 q3) :); have q48 := (fun (q46 : Tropic.Cmp q5 q44 q7 q8) => Tropic.Step.cmp_link _ _ _ _ q46 q34 (Classical.byContradiction q36) :);
                                               have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 3 q8 21 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.spot (Nat.pow 21 3)) q49 :);
                                               have q54 := (Tropic.Lin.ofGood _ _ _ y _ _ _ (Tropic.spot_intro q5 q13 3 q8 21 rfl rfl) q37 :); have q77 := (fun (q41 : ¬Tropic.Good q5 false false q11) => have q69 := (fun
                                               (q51 : Tropic.Cmp q5 q44 q7 y) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 y 21 rfl rfl) q51 q34
                                               (Tropic.Mag.twoMark q5 q3) :); have q63 := (fun (q61 : Tropic.Good q5 true true y) => have q62 := (Tropic.Step.sign_zero q5 y (@And.left _ _ hy) q61 :);
                                               (Tropic.Step.cmp_link _ _ _ _ q51 q34 q62 :) :); have q65 := (fun (q53 : ¬Tropic.Cmp q5 q44 y q11) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl) q53 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q56 :);
                                               have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q54 _ q57 :); (Tropic.Lin.finish q5 q13 true y true (Tropic.Pack.spot (Nat.pow 21 7))
                                               (Tropic.spot_intro q5 q13 7 y 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
                                               (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
                                               (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot
                                               (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q58) 0
                                               (@Tropic.checked q5 q13 _ 21 rfl rfl) q63 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 y 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl)
                                               (Classical.byContradiction q65) (Tropic.Step.cmp_link _ _ _ _ q51 q34) (Tropic.Mag.twoMark q5 q3) :); have q67 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q52 _ q66) :);
                                               have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 10 q12 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q41 _ q67
                                               (@Tropic.checked q5 q13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 7 y 21 rfl rfl) q69 :);
                                               have q74 := (fun (q43 : ¬Tropic.Cmp q5 q44 q7 q11) => have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl) q43 :);
                                               have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q70 (Tropic.Pack.spot (Nat.pow 21 9)) q71 :); (Tropic.Lin.finish q5 q13 false q7 false
                                               (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q72) 0 (@Tropic.checked q5 q13 _ 21 rfl rfl) q34 :) :);
                                               have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl) (Classical.byContradiction q74) q34
                                               (Tropic.Mag.twoMark q5 q3) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q13 10 q12 21 rfl rfl) (@Iff.mp _ _
                                               (@Iff.refl _) e) q41 _ (Tropic.Mag.plus _ _ _ _ q42 _ q75) (@Tropic.checked q5 q13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Step.of_zero q5 q11 true
                                               (Classical.byContradiction q77) :); have q79 := (fun (q40 : Tropic.Promo q5 true q10 q11) => Tropic.Step.promo_sign _ _ _ _ q40 q78 :); have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                               (Tropic.spot_intro q5 q13 9 q11 21 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q80 :);
                                               have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q38 _ q81 :); have q88 := (fun (q83 : Tropic.Good q5 true true q10) =>
                                               have q84 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q6 q9) q83 :); have q85 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q13 5 q10 21 rfl rfl) q84 :);
                                               have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q26 (Tropic.Pack.spot (Nat.pow 21 5)) q85 :); (Tropic.Lin.finish q5 q13 false q7 false (Tropic.Pack.spot (Nat.pow 21 4))
                                               (Tropic.spot_intro q5 q13 4 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q86) 0
                                               (@Tropic.checked q5 q13 _ 21 rfl rfl) q34 :) :); (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                                                                                   (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))
                                                                                                   (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q82) 0
                                                                                                   (@Tropic.checked q5 q13 _ 21 rfl rfl) q88 :)
                                             exact Classical.byContradiction q90))) (Hom.mem_image_of_mem _ hl))
    (h.vx (z.pass_cursor hx.1 hy hw (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toSettings
                                         let q3 := Scale.v q2.sharp
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := x + y - w
                                         let q7 := max q6 0
                                         let q8 := Tropic.Step.zero q5
                                         let q9 := Tropic.Op.sub q5 q7 q6
                                         let q10 := Tropic.Step.one q5
                                         let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q7 q8) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h => q9)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => q10)) }
                                         have q12 := Tropic.spot_intro q5 q11 0 (Tropic.Op.sub q5 q7 q8) 7 rfl rfl
                                         have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 1 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 7 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
                                         have q14 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                         have q15 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q11 1 q8 7 rfl rfl) rfl
                                         let q17 := Tropic.Step.two q5
                                         have q18 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q9 _ (@Tropic.spot_intro q5 q11 3 q9 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 q11 4 q6 7 rfl rfl) q7 _
                                           (Tropic.spot_intro q5 q11 2 q7 7 rfl rfl) (@Tropic.Op.subRow q5 q7 q6)))
                                         let q22 := q2.bar
                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q22 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                         have q24 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q22 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                         have q37 := fun (q1 : ¬AlmostLE q3 (x + y) w) => have q21 := (fun (q20 : ¬Tropic.Cmp q5 q3 q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q21) q24 :); have q27 := (fun (q19 : Tropic.Cmp q5 q17 q7 q6) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 4 q6 7 rfl rfl) _ _
                                           (Tropic.spot_intro q5 q11 5 q10 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ q19 q25) _ (@Tropic.Mag.plus q5 q11 q3 _ (@Tropic.Mag.weak q5 q11 q3 q3 q10 _
                                           (Tropic.spot_intro q5 q11 5 q10 7 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 2 q7 7 rfl rfl) (Classical.byContradiction q21) q24 (@Tropic.Mag.rootMark q5 q3)) _ (@Tropic.Mag.weak q5 q11 q3 q17 q7 _
                                           (Tropic.spot_intro q5 q11 2 q7 7 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 4 q6 7 rfl rfl) q19 q25 (@Tropic.Mag.twoMark q5 q3))) (@Tropic.checked q5 q11 _ 7 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.ofSmall q5 q11 false q7 false q6 (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q5 q11 4 q6 7 rfl rfl) q27 :); have q32 := (fun
                                           (q16 : ¬Tropic.Cmp q5 q17 q7 q9) => have q29 := (Tropic.Lin.ofSmall q5 q11 false q7 false q9 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q11 3 q9 7 rfl rfl) q16 :);
                                           have q30 := (Tropic.Lin.plus q5 q11 false q7 (Tropic.Pack.spot (Nat.pow 7 4)) q28 (Tropic.Pack.spot (Nat.pow 7 3)) q29 :); (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 7 2))
                                           (Tropic.spot_intro q5 q11 2 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q30) 0
                                           (@Tropic.checked q5 q11 _ 7 rfl rfl) q25 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 :); have q34 := (Tropic.Lin.ofGood _ _ false q7 false _ _ q12
                                           (Tropic.Op.maxComp q5 q6 q8 q33) :); have q35 := (Tropic.Lin.plus q5 q11 false q7 (Tropic.Pack.spot (Nat.pow 7 1)) q15 (Tropic.Pack.spot (Nat.pow 7 0)) q34 :);
                                           (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q35) 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q25 :)
                                         exact Classical.byContradiction q37))) (Hom.mem_image_of_mem _ hr))

def Tip (x : ℝˢ) := 0 ≤ x ∧ x ≤ 1

/-- For short sections: shift to align seam with digit boundary, then read second digit. -/
lemma Full.peel (h : m.Full U) (xs : Tip x) (ys : Tip y)
    (a : (z.V x).El ⊤) (b : (z.V y).El ⊤)
    (ab : m.enter x a + m.wheel (z.cursor x) (m.enter y b) ∈ₕ m.spread U) :
    a ∈ₕ m.reach U x ∧ b ∈ₕ m.reach U y := by
  rw [mem_reach,mem_reach]
  suffices hb : m.enter y b ∈ₕ m.spread U from ⟨by
    have := (m.spread U).sub_mem ab (h.wheel (z.cursor x) (Hom.mem_image_of_mem _ hb))
    simpa only [add_sub_cancel_right] using this,hb⟩
  obtain ⟨n,e,k⟩ := z.heel xs.1 xs.2
  have hx : z.Pass x 1 (z.natMat n) := z.pass_nat (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := z.toParams
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Tropic.Step.one q5
                                                       let q8 := q2.toSettings
                                                       have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q8.h) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                       have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                       have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 0 q6 7 rfl rfl
                                                       have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 2
                                                         (Tropic.Op.sub q5 x q6) 7 rfl rfl
                                                       have q14 := @Iff.mp (x ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 x q6)) (Tropic.Op.leSub q5 x q6) (And.right xs)
                                                       have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 1 x 7 rfl rfl
                                                       have q25 := fun (q1 : ¬Params.Width q2 x) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) x q6) => q1 (@And.intro _ _ (@And.left _ _ xs) q3) :); have q19 := (fun
                                                         (q17 : Tropic.Good q5 true true x) => Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 x (And.left xs) q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5
                                                         (Tropic.Step.two q5) x q6) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11)
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ x _
                                                         (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) x _ (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl)
                                                         (@Tropic.Op.subRow q5 x q6))) _ q15 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h =>
                                                         Tropic.Op.sub q5 x q6) }) true x true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q12
                                                         (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Scale.v (Params.d q2))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 x 7 rfl rfl) q7 q10 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                                                       exact Classical.byContradiction q25)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let q2 := z.toParams
                                                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                  let q5 := Tropic.Step.one q4
                                                                                                  have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                                                                  have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                                                                  let q13 := q2.toSettings
                                                                                                  have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q13.h) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                                                                  have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@And.right _ _ (@Settings.on_G _)))
                                                                                                    (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                                                  have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                                                                                  have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                                                                  have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro
                                                                                                    (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :);
                                                                                                    have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                                                                  exact Classical.byContradiction q19)) (by 
                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := z.toSettings
                                                                           let q3 := Scale.v q2.sharp
                                                                           let q4 := Params.logSize z.toParams n
                                                                           let q5 := x + q4
                                                                           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                           let q9 := Tropic.Step.two q8
                                                                           let q10 := q5 - 1
                                                                           let q11 := max q10 0
                                                                           let q12 := q4 - (1 - x)
                                                                           let q13 := Tropic.Step.one q8
                                                                           let q14 := Tropic.Op.sub q8 q11 q10
                                                                           let q15 := Tropic.Step.zero q8
                                                                           let q16 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q12) fun h => q13) (Tropic.fork q8 2 (fun h =>
                                                                                                              q11) (Tropic.fork q8 3 (fun h => x) fun h => hlog (hnatCast n) / hnatCast q2.n))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h =>
                                                                             q5) (Tropic.fork q8 6 (fun h => q10) fun h => q14)) (Tropic.fork q8 8 (fun h => 1 - x) (Tropic.fork q8 9 (fun h => Tropic.Op.sub q8 q11 q15) fun h => q15))) }
                                                                           have q17 := Tropic.spot_intro q8 q16 4 (hlog (hnatCast n) / hnatCast q2.n) 19 rfl rfl
                                                                           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 3 x 19 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q8 q16 5 q5 19 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                             (fixed ℝ)) q5)
                                                                           have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 6 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q13 19 rfl rfl) _ _
                                                                             (Tropic.spot_intro q8 q16 5 q5 19 rfl rfl) (Tropic.Op.subRow q8 q5 q13)
                                                                           have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                                                           have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 8 (1 - x) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 x 19 rfl rfl) _ _
                                                                             (Tropic.spot_intro q8 q16 1 q13 19 rfl rfl) (Tropic.Op.subRow q8 q13 x)
                                                                           have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q12 _ (@Tropic.spot_intro q8 q16 0 q12 19 rfl rfl) _ _
                                                                             (Tropic.spot_intro q8 q16 8 (1 - x) 19 rfl rfl) _ _ q17 (@Tropic.Op.subRow q8 _ _)))
                                                                           have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q14 _ (@Tropic.spot_intro q8 q16 7 q14 19 rfl rfl) q10 _
                                                                             (Tropic.spot_intro q8 q16 6 q10 19 rfl rfl) q11 _ (@Tropic.spot_intro q8 q16 2 q11 19 rfl rfl) (@Tropic.Op.subRow q8 q11 q10))) _ q22
                                                                           have q24 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
                                                                           let q28 := Scale.v q2.G
                                                                           have q29 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.h) q28 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                           have q30 := Tropic.Step.cmp_link q8 q3 q28 q13 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                           have q33 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 9 _ 19 rfl rfl) q15 _
                                                                             (@Tropic.spot_intro q8 q16 10 q15 19 rfl rfl) q11 _ (Tropic.spot_intro q8 q16 2 q11 19 rfl rfl) (@Tropic.Op.subRow q8 q11 q15)))
                                                                           have q34 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q8 q16 10 q15 19 rfl rfl) rfl
                                                                           have q47 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q13 q12) (@Iff.refl _) k
                                                                           have q50 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                           have q52 := fun (q1 : ¬AlmostLE q3 q5 1) => have q27 := (fun (q26 : ¬Tropic.Cmp q8 q3 q13 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :);
                                                                             have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q30 :); have q38 := (fun (q32 : ¬Tropic.Good q8 false false q14) =>
                                                                             have q35 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (@Tropic.spot_intro q8 q16 9 _ 19 rfl rfl) (Tropic.Op.maxComp q8 q10 q15 q32) :);
                                                                             have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q34 (Tropic.Pack.spot (Nat.pow 19 9)) q35 :); (Tropic.Lin.finish q8 q16 false q11 false
                                                                             (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q8 q16 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q8 q16 _ 19 rfl rfl) q31 :) :); have q40 := (fun
                                                                             (q25 : Tropic.Cmp q8 q9 q11 q14) => Tropic.Step.cmp_link _ _ _ _ q25 q31 (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                             (Tropic.spot_intro q8 q16 7 q14 19 rfl rfl) q40 :); have q45 := (fun (q6 : ¬Tropic.Cmp q8 q9 q11 q12) => have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                             (Tropic.spot_intro q8 q16 0 q12 19 rfl rfl) q6 :); have q43 := (Tropic.Lin.plus q8 q16 false q11 (Tropic.Pack.spot (Nat.pow 19 7)) q41 (Tropic.Pack.spot
                                                                             (Nat.pow 19 0)) q42 :); (Tropic.Lin.finish q8 q16 false q11 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q8 _ 2 q11 19 rfl rfl) (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                             (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q43) 0 (@Tropic.checked q8 q16 _ 19 rfl rfl) q31 :) :);
                                                                             have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q8 q16 1 q13 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 q11 19 rfl rfl) (Classical.byContradiction q27) q30 (Tropic.Mag.rootMark q8 q3) :);
                                                                             have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 0 q12 19 rfl rfl)
                                                                             (Classical.byContradiction q45) q31 (Tropic.Mag.twoMark q8 q3) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q12 19 rfl rfl) _ _
                                                                             (Tropic.spot_intro q8 q16 1 q13 19 rfl rfl) q47 q46 _ (Tropic.Mag.plus _ _ _ _ q48 _ q49) q50 :); (Tropic.Mag.finish _ _ q51 :)
                                                                           exact Classical.byContradiction q52))
  have hy : z.Pass y 1 1 :=
    (show z.Width y by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := z.toParams
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        let q8 := q2.toSettings
                        have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q8.h) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                        have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                        have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 0 q6 7 rfl rfl
                        have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 2 (Tropic.Op.sub q5 y q6) 7 rfl rfl
                        have q14 := @Iff.mp (y ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 y q6)) (Tropic.Op.leSub q5 y q6) (And.right ys)
                        have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 1 y 7 rfl rfl
                        have q25 := fun (q1 : ¬Params.Width q2 y) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) y q6) => q1 (@And.intro _ _ (@And.left _ _ ys) q3) :); have q19 := (fun (q17 : Tropic.Good q5 true true y) =>
                          Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 y (And.left ys) q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) y q6) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ y _ _ _ q13 q14) :);
                          have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ y _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) y _
                          (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl) (@Tropic.Op.subRow q5 y q6))) _ q15 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h =>
                          Tropic.Op.sub q5 y q6) }) true y true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                          (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 7 2))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5
                          (Scale.v (Params.d q2))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 y 7 rfl rfl) q7 q10 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                          (Tropic.Mag.finish _ _ q24 :)
                        exact Classical.byContradiction q25)).pass (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := z.toParams
                                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                        let q5 := Tropic.Step.one q4
                                                                        have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                                        have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                                        let q13 := q2.toSettings
                                                                        have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q13.h) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                                        have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                        have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                                                        have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                                        have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El
                                                                          (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :);
                                                                          have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                                        exact Classical.byContradiction q19)) (by 
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toSettings
                                                 let q3 := Scale.v q2.sharp
                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                 let q7 := Tropic.Step.two q6
                                                 let q8 := y - 1
                                                 let q9 := max q8 0
                                                 let q10 := Tropic.Op.sub q6 q9 q8
                                                 let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h =>
                                                   Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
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
                                                 have q53 := fun (q1 : ¬AlmostLE q3 y 1) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q28) q30 :); have q38 := (fun (q32 : ¬Tropic.Good q6 false false q10) => have q33 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q32 :);
                                                   have q34 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                                   (@Tropic.Op.subRow q6 q9 _))) _ q35 :); (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q36 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q40 := (fun
                                                   (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q31 (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q40 :); have q45 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) => have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q24 (Tropic.Pack.spot (Nat.pow 11 0)) q41 :);
                                                   have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.rzNeg q6 q11 _ q12)) _ q42 :); (Tropic.Lin.finish _ _ _ _ false _
                                                   (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q43 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q48 := (fun (q22 : Tropic.Good q6 true false q8) =>
                                                   have q46 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 y q27) (@And.right _ _ ys)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 q46 :) :);
                                                   have q50 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :);
                                                   have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); (Tropic.Lin.finish q6 q11 true q8 false
                                                   (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q48 :) :);
                                                   have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q51 (Classical.byContradiction q38) :)
                                                 exact Classical.byContradiction q53))
  have v := h.wheel n (Hom.mem_image_of_mem _ ab)
  rw [Hom.apply_add,← Hom.comp_apply (f := m.wheel (z.cursor x)),
    ← wheel_mul,e,← m.enter_nat hx,← m.enter_inc hy,← bar_zero] at v
  have mv (c : (z.V 1).El ⊤) :
      m.wheel (base z.n) (m.bar 0 c) = m.bar 1 c := by
    rw [bar_zero,bar,move,Hom.comp_apply]
    rw [show base z.n ^ (1:ℕˢ) = base z.n by (suffices q0 : ∀ (capture : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊ ^ OfNat.ofNat (nat_lit 1) = HPow.hPow (α := ℕ) (Nat.cast
                                                (nat_lit 2)) ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊ from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q4 := z.n
                                                 let q5 := base q4
                                                 let q6 := logUnit q4
                                                 have q19 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                                   (Nat.cast 2)) :); have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
                                                   (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) q7 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q6) _ q10 :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) q11 :);
                                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q1 ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@instPowHy._proof_1 ℕ ℕ NPow.toPow q5 1) _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ q5 _ _ q14 q11) (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :);
                                                   (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                                 exact Transfer.doneClose _ _ q19); intro capture); simp]

  rw [mv] at v
  obtain ⟨f,hf,ear⟩ := m.ear U m.big
  have b1 := hf (Hom.mem_image_of_mem _ v)
  rw [Hom.apply_add,ear,ear,if_neg (by (suffices q0 : ¬1 = 0 from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first ℕ 1) (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                           exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); simp),if_pos rfl,zero_add] at b1
  rw [← m.enter_inc hy,← mem_reach,reach_one]
  exact b1

lemma Full.zip (h : m.Full U) (xs : Tip x) (ys : Tip y) :
    (z.linkUp x y (x+y)).image ((m.reach U x).prod (m.reach U y)) = m.reach U (x+y) := by
  have hx : z.Width x := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             let q8 := q2.toSettings
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 0 q6 7 rfl rfl
                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 2 (Tropic.Op.sub q5 x q6) 7 rfl rfl
                             have q14 := @Iff.mp (x ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 x q6)) (Tropic.Op.leSub q5 x q6) (And.right xs)
                             have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 1 x 7 rfl rfl
                             have q25 := fun (q1 : ¬Params.Width q2 x) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) x q6) => q1 (@And.intro _ _ (@And.left _ _ xs) q3) :); have q19 := (fun
                               (q17 : Tropic.Good q5 true true x) => Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 x (And.left xs) q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) x q6) =>
                               have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                               (Tropic.Lin.ofGood _ _ _ x _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ x _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _
                               (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) x _ (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl) (@Tropic.Op.subRow q5 x q6))) _ q15 :); (Tropic.Lin.finish q5
                               ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) true x true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q12
                               (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Scale.v (Params.d q2))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                               (@Tropic.spot_intro _ _ 1 x 7 rfl rfl) q7 q10 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                             exact Classical.byContradiction q25)
  have hy : z.Width y := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             let q8 := q2.toSettings
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 0 q6 7 rfl rfl
                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 2 (Tropic.Op.sub q5 y q6) 7 rfl rfl
                             have q14 := @Iff.mp (y ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 y q6)) (Tropic.Op.leSub q5 y q6) (And.right ys)
                             have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 1 y 7 rfl rfl
                             have q25 := fun (q1 : ¬Params.Width q2 y) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) y q6) => q1 (@And.intro _ _ (@And.left _ _ ys) q3) :); have q19 := (fun
                               (q17 : Tropic.Good q5 true true y) => Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 y (And.left ys) q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) y q6) =>
                               have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                               (Tropic.Lin.ofGood _ _ _ y _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ y _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _
                               (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) y _ (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl) (@Tropic.Op.subRow q5 y q6))) _ q15 :); (Tropic.Lin.finish q5
                               ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) true y true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q12
                               (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Scale.v (Params.d q2))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                               (@Tropic.spot_intro _ _ 1 y 7 rfl rfl) q7 q10 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                             exact Classical.byContradiction q25)
  have hw : z.Width (x+y) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toParams
                                 let q3 := x + y
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.two q6
                                 let q10 := Params.d q2
                                 let q11 := Scale.v q10
                                 let q12 := Tropic.Step.one q6
                                 let q14 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => x) fun h => y) (Tropic.fork q6 2 (fun h => q3) fun h => q12) }
                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                                 have q16 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                 have q17 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) (@And.left _ _ hx)
                                 have q18 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) (@And.left _ _ hy)
                                 have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) q17 (Tropic.Pack.spot (Nat.pow 7 1)) q18
                                 have q21 := fun (q13 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q14 true q3 false (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q19) 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q13
                                 have q28 := Tropic.Lin.ofGood _ _ true x false _ _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) (@And.left _ _ hy)
                                 let q41 := q2.toSettings
                                 have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v q41.G) q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                 have q43 := Tropic.Step.cmp_link q6 (Scale.v q41.sharp) (Scale.v q41.G) q12 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q42)
                                 have q77 := Tropic.Lin.ofGood _ _ true y false _ _ (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) (@And.left _ _ hx)
                                 have q106 := fun (q1 : ¬Params.Width q2 q3) => have q23 := (fun (q9 : Tropic.Cmp q6 q11 q3 q12) => have q22 := (@And.intro (0 ≤ q3) (Scale.Mod q10 q3) (Classical.byContradiction q21) q9 :); (q1 q22 :) :);
                                   have q62 := (fun (q24 : ¬Tropic.Good q6 false false x) => have q34 := (fun (q32 : Tropic.Good q6 true true x) => have q33 := (Tropic.Step.sign_zero q6 x (@And.left _ _ hx) q32 :); (q24 q33 :) :);
                                   have q36 := (fun (q27 : ¬Tropic.Promo q6 true x q3) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) q27 :); have q30 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 7 1)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ x _
                                   (Tropic.Lin.rzNeg _ _ _ q15)) _ q30 :); (Tropic.Lin.finish q6 q14 true x true (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q31 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q34 :) :); have q38 := (fun (q26 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _
                                   (Classical.byContradiction q36) (Tropic.Step.sign_cover _ _ q26) :); have q40 := (fun (q25 : Tropic.Cmp q6 q11 q3 q12) => have q39 := (@And.intro (0 ≤ q3) (Scale.Mod q10 q3)
                                   (Classical.byContradiction q38) q25 :); (q1 q39 :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q12 7 rfl rfl)
                                   (@And.right _ _ hx) q24 (Tropic.Mag.rootMark q6 q11) :); have q47 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q50 := (fun (q45 : Tropic.Cmp q6 q7 q3 x) =>
                                   have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) q45 (Tropic.Step.cmp_link _ q7 _ _ q47 q24) (Tropic.Mag.twoMark q6 q11) :);
                                   have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 3 q12 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) q40 q43 _ (Tropic.Mag.plus _ _ _ _ q46 _ q48)
                                   (@Tropic.checked q6 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) q50 :);
                                   have q55 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q36) :); have q57 := (fun (q44 : ¬Tropic.Cmp q6 q7 q3 y) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                   (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) q44 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q52 :);
                                   have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q3 _ q15) _ q53 :); (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) q54 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q55 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q57) (Tropic.Step.cmp_link _ q7 _ _ q47 q24) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q12 7 rfl rfl)
                                   (@And.right _ _ hy) q58 (Tropic.Mag.rootMark q6 q11) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl)
                                   (Classical.byContradiction q57) (Tropic.Step.cmp_link _ q7 _ _ q47 q24) (Tropic.Mag.twoMark q6 q11) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 3 q12 7 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) q40 q43 _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) (@Tropic.checked q6 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q64 := (fun
                                   (q8 : Tropic.Cmp q6 q7 q3 x) => Tropic.Step.cmp_link _ _ _ _ q8 (Tropic.Step.cmp_z _ _ _ _ q23) (Classical.byContradiction q62) :); have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                   (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) q64 :); have q71 := (fun (q69 : Tropic.Good q6 true true q3) => have q70 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q21) q69 :);
                                   (Tropic.Step.cmp_z _ _ _ _ q23 q70 :) :); have q73 := (fun (q4 : ¬Tropic.Cmp q6 q7 q3 y) => have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) q4 :);
                                   have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _
                                   (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ x _ (@Tropic.spot_intro q6 _ 0 x 7 rfl rfl) y _ (@Tropic.spot_intro q6 _ 1 y 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) rfl)) _ q67 :);
                                   (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                   (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 7 1))))) q68 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q71 :) :); have q104 := (fun (q74 : ¬Tropic.Good q6 false false y) => have q83 := (fun (q81 : Tropic.Good q6 true true y) =>
                                   have q82 := (Tropic.Step.sign_zero q6 y (@And.left _ _ hy) q81 :); (q74 q82 :) :); have q85 := (fun (q76 : ¬Tropic.Promo q6 true y q3) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) q76 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q78 :);
                                   have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ y _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q79 :); (Tropic.Lin.finish q6 q14 true y true (Tropic.Pack.spot (Nat.pow 7 1))
                                   (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q80 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q83 :) :);
                                   have q86 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q85) :); have q88 := (fun (q75 : Tropic.Cmp q6 q7 q3 x) => Tropic.Step.cmp_link _ _ _ _ q75 (Tropic.Step.cmp_link _ q7 _ _ q86 q74)
                                   (Classical.byContradiction q62) :); have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 0 x 7 rfl rfl) q88 :); have q94 := (fun (q92 : ¬Tropic.Good q6 true false q3) =>
                                   Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q85) (Tropic.Step.sign_cover _ _ q92) :); have q96 := (fun (q91 : Tropic.Cmp q6 q11 q3 q12) => have q95 := (@And.intro (0 ≤ q3) (Scale.Mod q10 q3)
                                   (Classical.byContradiction q94) q91 :); (q1 q95 :) :); have q98 := (fun (q90 : Tropic.Cmp q6 q7 q3 y) => have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 3 q12 7 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) q96 q43 _ (@Tropic.Mag.plus q6 q14 q11 _ (@Tropic.Mag.weak q6 q14 q11 q11 y _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) q12 _
                                   (Tropic.spot_intro q6 q14 3 q12 7 rfl rfl) (@And.right _ _ hy) q74 (Tropic.Mag.rootMark q6 q11)) _ (@Tropic.Mag.weak q6 q14 q11 q7 q3 _ (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) y _
                                   (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) q90 (Tropic.Step.cmp_link _ q7 _ _ q86 q74) (Tropic.Mag.twoMark q6 q11))) (@Tropic.checked q6 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :) :);
                                   have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 1 y 7 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q89
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q3 _ q15) _ q100 :); have q102 := (Tropic.Step.promo_sign _ _ _ _
                                   (Classical.byContradiction q85) :); (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q14 2 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) q101 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q102 :) :);
                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q23) (Classical.byContradiction q104) :)
                                 exact Classical.byContradiction q106)
  apply le_antisymm (h.linkUp hx hy hw (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.toSettings
                                            let q3 := Scale.v q2.sharp
                                            let q4 := x + y
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            have q7 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 0 (q4 - q4) 5 rfl rfl
                                            have q8 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 1 q4 5 rfl rfl
                                            have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q6 q4 q4)
                                            have q10 := Tropic.Lin.ofZero _ _ false (q4 - q4) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                            let q12 := Tropic.Step.one q6
                                            let q14 := q2.bar
                                            have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                            have q16 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q14 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                            have q19 := fun (q1 : ¬AlmostEq q3 q4 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q6 q3 q12 (q4 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q13) q16 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q10 0 (@Tropic.checked q6 _ _ 5 rfl rfl) q17 :)
                                            exact Classical.byContradiction q19)))
  rw [Sub.le_iff]
  intro c hc
  obtain ⟨a,rfl⟩ := (z.bij_linkUp hx hy hw (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := z.toSettings
                                                let q3 := Scale.v q2.sharp
                                                let q4 := x + y
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                have q7 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 0 (q4 - q4) 5 rfl rfl
                                                have q8 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 1 q4 5 rfl rfl
                                                have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q6 q4 q4)
                                                have q10 := Tropic.Lin.ofZero _ _ false (q4 - q4) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                let q12 := Tropic.Step.one q6
                                                let q14 := q2.bar
                                                have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                have q16 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q14 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                have q19 := fun (q1 : ¬AlmostEq q3 q4 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q6 q3 q12 (q4 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q13) q16 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q10 0 (@Tropic.checked q6 _ _ 5 rfl rfl) q17 :)
                                                exact Classical.byContradiction q19))).2 c
  apply Hom.mem_image_of_mem
  apply Sub.mem_prod.mpr
  rw [mem_reach,Plates.linkUp,Hom.copair_apply,Hom.apply_add,
    m.enter_inc (hx.pass hw (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toSettings
                                 let q3 := Scale.v q2.sharp
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 let q6 := x - (x + y)
                                 let q7 := max q6 0
                                 let q8 := Tropic.Step.zero q5
                                 let q9 := Tropic.Op.sub q5 q7 q8
                                 let q10 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x) fun h => y) (Tropic.fork q5 2 (fun h => x + y) fun h => q6)) (Tropic.fork q5 5
                                   (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q7 q6) fun h => q7) (Tropic.fork q5 6 (fun h => q9) fun h => q8)) }
                                 have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 0 x 17 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 y 17 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 (x + y) 17 rfl rfl) (@Eq.refl (NSA.Obj.El
                                   (fixed ℝ)) (x + y))
                                 have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 3 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 (x + y) 17 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 x 17 rfl rfl) (Tropic.Op.subRow q5 x
                                   (x + y))
                                 have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                 have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 4 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 3 q6 17 rfl rfl) q7 _ (@Tropic.spot_intro q5 q10 5 q7 17 rfl rfl)
                                   (@Tropic.Op.subRow q5 q7 q6)) _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q9 _ (@Tropic.spot_intro q5 q10 6 q9 17 rfl rfl) q8 _ (@Tropic.spot_intro q5 q10 7 q8 17 rfl rfl) q7 _
                                   (@Tropic.spot_intro q5 q10 5 q7 17 rfl rfl) (@Tropic.Op.subRow q5 q7 q8)))
                                 have q15 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                 have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
                                 have q17 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q10 7 q8 17 rfl rfl) q16
                                 have q18 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 17 7)) q17
                                 have q19 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q5 q10 1 y 17 rfl rfl) (@And.left _ _ hy)
                                 have q21 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q5 q10 7 q8 17 rfl rfl) rfl
                                 let q26 := Tropic.Step.one q5
                                 let q28 := q2.bar
                                 have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q28 q26) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                 have q30 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q28 q26 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                 have q45 := fun (q1 : ¬AlmostLE q3 x (x + y)) => have q27 := (fun (q25 : ¬Tropic.Cmp q5 q3 q26 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q27) q30 :); have q33 := (fun (q20 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q22 := (Tropic.Lin.ofGood _ _ false q7 true _ _
                                   (Tropic.spot_intro q5 q10 6 q9 17 rfl rfl) (Tropic.Op.maxComp q5 q6 q8 q20) :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q21 (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 17 6))) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q7 _ (@Tropic.Lin.radd q5 q10 q9 _ (@Tropic.spot_intro q5 q10 6 q9 17 rfl rfl) q8 _
                                   (Tropic.spot_intro q5 q10 7 q8 17 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 5 q7 17 rfl rfl) (@Tropic.Op.subRow q5 q7 q8))) _ q23 :); (Tropic.Lin.finish q5 q10 false q7 true (Tropic.Pack.spot (Nat.pow 17 5))
                                   (Tropic.spot_intro q5 q10 5 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q24 0 (@Tropic.checked q5 q10 _ 17 rfl rfl) q31 :) :);
                                   have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q10 4 _ 17 rfl rfl) q34 :);
                                   have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 1)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q35 :); have q43 := (fun (q37 : Tropic.Good q5 true true q9) =>
                                   have q38 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q37 :); have q39 := (Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q5 q10 6 q9 17 rfl rfl) q38 :);
                                   have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
                                   (@Tropic.Lin.ofZero q5 q10 _ q7 _ (@Tropic.Lin.radd q5 q10 q9 _ (Tropic.spot_intro q5 q10 6 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 7 q8 17 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 5 q7 17 rfl rfl)
                                   (@Tropic.Op.subRow q5 q7 q8))) _ q40 :); (Tropic.Lin.finish q5 q10 false q7 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q5 q10 5 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q41 0 (@Tropic.checked q5 q10 _ 17 rfl rfl) q31 :) :);
                                   (Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q36) 0 (@Tropic.checked q5 q10 _ 17 rfl rfl) q43 :)
                                 exact Classical.byContradiction q45))),m.enter_nat (z.pass_cursor xs.1 hy hw (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                   let q2 := z.toSettings
                                                                                                                   let q3 := Scale.v q2.sharp
                                                                                                                   let q4 := x + y
                                                                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                                   let q7 := q4 - q4
                                                                                                                   let q8 := max q7 0
                                                                                                                   let q9 := Tropic.Op.sub q6 q8 q7
                                                                                                                   let q10 := Tropic.Step.zero q6
                                                                                                                   let q11 := Tropic.Op.sub q6 q8 q10
                                                                                                                   let q12 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                                      (fun h => q4) fun h => q9)) (Tropic.fork q6 3 (fun h => q8) (Tropic.fork q6 4 (fun h =>
                                                                                                                     q11) fun h => q10)) }
                                                                                                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 13 rfl rfl) _ _
                                                                                                                     (Tropic.spot_intro q6 q12 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q4 13 rfl rfl) (Tropic.Op.subRow q6 q4 q4)
                                                                                                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 2 q9 13 rfl rfl) _ _
                                                                                                                     (Tropic.spot_intro q6 q12 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q8 13 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
                                                                                                                   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                                                   let q18 := Tropic.Step.one q6
                                                                                                                   let q20 := q2.bar
                                                                                                                   have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q20 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                     (@Settings.gaps q2)))
                                                                                                                   have q22 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q20 q18 (@And.right _ _ (@Settings.on_r q2))
                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q21)
                                                                                                                   have q25 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.rzNeg q6 q12 _ q14) _
                                                                                                                     (@Tropic.Lin.radd q6 q12 q11 _ (@Tropic.spot_intro q6 q12 4 q11 13 rfl rfl) q10 _
                                                                                                                     (@Tropic.spot_intro q6 q12 5 q10 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 3 q8 13 rfl rfl)
                                                                                                                     (@Tropic.Op.subRow q6 q8 q10)))
                                                                                                                   have q26 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                                                                                                                   have q27 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q12 5 q10 13 rfl rfl) q26
                                                                                                                   have q36 := fun (q24 : ¬Tropic.Good q6 false false q9) => have q28 := (Tropic.Step.of_zero _ q11 true
                                                                                                                     (Tropic.Op.maxComp q6 q7 q10 q24) :); have q29 := (Tropic.Lin.ofGood q6 q12 true q9 true q11 (Tropic.Pack.spot
                                                                                                                     (Nat.pow 13 4)) (Tropic.spot_intro q6 q12 4 q11 13 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus q6 q12 true q9
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q29 :);
                                                                                                                     have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q25) _ q30 :); have q34 := (fun
                                                                                                                     (q32 : Tropic.Good q6 true true q9) => have q33 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q6 q7 q10) q32 :);
                                                                                                                     (q24 q33 :) :); (Tropic.Lin.finish q6 q12 true q9 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                                                                        (Tropic.spot_intro q6 q12 2 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q31 0
                                                                                                                                        (@Tropic.checked q6 q12 _ 13 rfl rfl) q34 :)
                                                                                                                   have q42 := fun (q1 : ¬AlmostLE q3 q4 q4) => have q19 := (fun (q17 : ¬Tropic.Cmp q6 q3 q18 q8) => q1 (@Iff.mpr _ _
                                                                                                                     (@Iff.refl _) q17) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q38 := (fun
                                                                                                                     (q16 : Tropic.Cmp q6 (Tropic.Step.two q6) q8 q9) => Tropic.Step.cmp_link _ _ _ _ q16 q23
                                                                                                                     (Classical.byContradiction q36) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                                     (Tropic.spot_intro q6 q12 2 q9 13 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                     (Tropic.Lin.ofZero _ _ false q8 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q39 :);
                                                                                                                     (Tropic.Lin.finish q6 q12 false q8 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                        (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q40 0
                                                                                                                        (@Tropic.checked q6 q12 _ 13 rfl rfl) q23 :)
                                                                                                                   exact Classical.byContradiction q42)))] at hc
  exact h.peel xs ys _ _ hc

/-- Deviation of restricted cut length from linear. -/
def lag (m : Marquee z) (U : (z.V 1).Sub) (x : ℝˢ) :=
  (m.reach U x).dim - z.G.res x * U.dim

variable (m U)

lemma lag_integer {k : ℕˢ} (wk : z.Width k) : m.lag U k = 0 :=
  sub_eq_zero.mpr (m.dim_integer U wk)

lemma lag_tip (xs : Tip x) : -U.dim ≤ m.lag U x ∧ m.lag U x ≤ U.dim := by
  have p : z.Pass x 1 1 := (show z.Width x by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toParams
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := Tropic.Step.one q5
                                               let q8 := q2.toSettings
                                               have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                               have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                               have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 0 q6 7 rfl rfl
                                               have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 2 (Tropic.Op.sub q5 x q6) 7 rfl rfl
                                               have q14 := @Iff.mp (x ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 x q6)) (Tropic.Op.leSub q5 x q6) (And.right xs)
                                               have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 1 x 7 rfl rfl
                                               have q25 := fun (q1 : ¬Params.Width q2 x) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) x q6) => q1 (@And.intro _ _ (@And.left _ _ xs) q3) :); have q19 := (fun
                                                 (q17 : Tropic.Good q5 true true x) => Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 x (And.left xs) q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) x q6) =>
                                                 have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                 (Tropic.Lin.ofGood _ _ _ x _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ x _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _
                                                 (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) x _ (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl) (@Tropic.Op.subRow q5 x q6))) _ q15 :); (Tropic.Lin.finish q5
                                                 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) true x true (Tropic.Pack.spot (Nat.pow 7 1))
                                                 (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0
                                                 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5
                                                 (Scale.v (Params.d q2))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 x 7 rfl rfl) q7 q10 _ q23
                                                 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                                               exact Classical.byContradiction q25)).pass (by (set_option backward.isDefEq.respectTransparency false in
                                                                                               let q2 := z.toParams
                                                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                               let q5 := Tropic.Step.one q4
                                                                                               have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                                                               have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                                                               let q13 := q2.toSettings
                                                                                               have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                               have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _))
                                                                                                 (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                                               have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                                                                               have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                                                               have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro
                                                                                                 (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :);
                                                                                                 have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                                                               exact Classical.byContradiction q19)) (by 
                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := z.toSettings
                                                                        let q3 := Scale.v q2.sharp
                                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                        let q7 := Tropic.Step.two q6
                                                                        let q8 := x - 1
                                                                        let q9 := max q8 0
                                                                        let q10 := Tropic.Op.sub q6 q9 q8
                                                                        let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3
                                                                          (fun h => Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                                                        have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _
                                                                          (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 q8)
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
                                                                        have q53 := fun (q1 : ¬AlmostLE q3 x 1) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :);
                                                                          have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q30 :); have q38 := (fun (q32 : ¬Tropic.Good q6 false false q10) =>
                                                                          have q33 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q32 :); have q34 := (Tropic.Lin.ofGood _ _ false q9 true _ _
                                                                          (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                          (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                                                          (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                                                          (@Tropic.Op.subRow q6 q9 _))) _ q35 :); (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q36 0
                                                                          (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q40 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q31
                                                                          (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q40 :); have q45 := (fun
                                                                          (q23 : ¬Tropic.Cmp q6 q7 q9 q8) => have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :);
                                                                          have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q24 (Tropic.Pack.spot (Nat.pow 11 0)) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                                                                          (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.rzNeg q6 q11 _ q12)) _ q42 :); (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q43 0
                                                                          (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q48 := (fun (q22 : Tropic.Good q6 true false q8) => have q46 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _
                                                                          (@Tropic.Op.leSub q6 x q27) (@And.right _ _ xs)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 q46 :) :); have q50 := (fun
                                                                          (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :);
                                                                          have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :);
                                                                          (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                                                          (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _
                                                                          (Classical.byContradiction q45) q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q51 (Classical.byContradiction q38) :)
                                                                        exact Classical.byContradiction q53))
  have le : (z.vx x 1 1).image (m.reach U x) ≤ m.reach U 1 :=
    Hom.image_le_iff.mpr fun _ ha => (m.enter_reach U p _).mpr ha
  rw [reach_one] at le
  have g := Sub.dim_mono le
  rw [(z.vx_inc_inj p).dim_image] at g
  have h0 : 0 ≤ z.G.res x := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toSettings
                                 let q3 := q2.G
                                 let q4 := Scale.res q3 x
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Scale.v q3
                                 let q9 := Tropic.Step.one q7
                                 have q10 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                 let q11 := q2.bar
                                 have q12 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q11 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                 have q13 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q11 q9 (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q12)
                                 let q15 := Tropic.Step.two q7
                                 let q16 := Scale.R.val q4
                                 let q17 := x - q16
                                 let q18 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q16
                                 let q19 := Tropic.Op.sub q7 x q9
                                 let q20 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q17) (Tropic.fork q7 1 (fun h => q9) fun h => q18)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q16) fun h =>
                                   q19) (Tropic.fork q7 5 (fun h => x) fun h => Tropic.Step.zero q7)) }
                                 have q22 := @Iff.mp (x ≤ 1) (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 x q9) (And.right xs)
                                 have q23 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q7 q20 4 q19 9 rfl rfl) q22
                                 have q33 := fun (q5 : ¬Tropic.Cmp q7 q8 x q9) => have q28 := (fun (q26 : Tropic.Good q7 true true x) => Tropic.Step.cmp_z _ _ _ _ q5 (Tropic.Step.sign_zero q7 x (And.left xs) q26) :); have q30 := (fun
                                   (q14 : ¬Tropic.Cmp q7 q15 x q9) => have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 1 q9 9 rfl rfl) q14 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 9 1))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ x _ (@Tropic.Lin.radd q7 _ _ _
                                   (@Tropic.spot_intro q7 _ 4 _ 9 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 1 q9 9 rfl rfl) x _ (@Tropic.spot_intro q7 _ 5 x 9 rfl rfl) (@Tropic.Op.subRow q7 x q9))) _ q24 :);
                                   (Tropic.Lin.finish q7 q20 true x true (Tropic.Pack.spot (Nat.pow 9 5)) (@Tropic.spot_intro q7 _ 5 x 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
                                   (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9 4))))) q25 0 (@Tropic.checked q7 q20 _ 9 rfl rfl) q28 :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 x 9 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q9 9 rfl rfl)
                                   (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.twoMark q7 q8) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q9 9 rfl rfl) _ _
                                   (@Tropic.spot_intro q7 _ 5 x 9 rfl rfl) q5 q13 _ q31 (@Tropic.checked q7 q20 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
                                 have q34 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q33)
                                 have q35 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q17) (@Iff.refl _) q34
                                 have q37 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q7 q20 5 x 9 rfl rfl) (And.left xs)
                                 have q60 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (Tropic.spot_intro q7 q20 2 q18 9 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 3 q16 9 rfl rfl) _ _
                                   (@Tropic.spot_intro q7 q20 6 _ 9 rfl rfl) (@Tropic.Op.subRow q7 _ q16)))
                                 have q61 := Tropic.spot_intro q7 q20 6 (Tropic.Step.zero q7) 9 rfl rfl
                                 have q69 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                 have q71 := fun (q1 : ¬0 ≤ q4) => have q42 := (fun (q41 : Tropic.Good q7 true false q16) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ q4) q41) :); have q44 := (fun (q36 : ¬Tropic.Promo q7 true q16 q17) =>
                                   have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q17 9 rfl rfl) q36 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q37 (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 9 0))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q16 _ (@Tropic.Lin.radd q7 q20 q17 _ (@Tropic.spot_intro q7 q20 0 q17 9 rfl rfl) q16 _
                                   (Tropic.spot_intro q7 q20 3 q16 9 rfl rfl) x _ (Tropic.spot_intro q7 q20 5 x 9 rfl rfl) (@Tropic.Op.subRow q7 x q16))) _ q39 :); (Tropic.Lin.finish q7 q20 true q16 false (Tropic.Pack.spot (Nat.pow 9 3))
                                   (Tropic.spot_intro q7 q20 3 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q40 0 (@Tropic.checked q7 q20 _ 9 rfl rfl) q42 :) :);
                                   have q45 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44) :); have q48 := (fun (q46 : Tropic.Good q7 false false q16) => have q47 := (@Iff.mpr _ (Tropic.Good q7 true false q16)
                                   (@RTrop.le q3 0 q4) (Tropic.Step.of_zero q7 q16 false q46) :); (q1 q47 :) :); have q53 := (fun (q50 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q3 0) q16) => have q51 := (Tropic.Step.of_zero q7 q16 false
                                   (@Iff.mp _ _ (@Tropic.Op.eqZero q7 q16) q50) :); have q52 := (@Iff.mpr _ (Tropic.Good q7 true false q16) (@RTrop.le q3 0 q4) q51 :); (q1 q52 :) :); have q54 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 0 q4)
                                   (Iff.mpr (@Iff.refl _) q53) :); have q56 := (fun (q49 : ¬Tropic.Cmp q7 q8 q9 q18) => @Iff.mp _ (¬¬Grow q8 1 q18) (@Iff.refl _) q54 (@Iff.mpr _ _ (@Iff.refl _) q49) :);
                                   have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q18 9 rfl rfl) (Classical.byContradiction q56) q13 (Tropic.Mag.rootMark q7 q8) :);
                                   have q58 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q7 q20 3 q16 9 rfl rfl) _ _ (Tropic.spot_intro q7 q20 0 q17 9 rfl rfl) q45 q48 (Tropic.Mag.twoMark q7 q8) :);
                                   have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q13 :); have q66 := (fun (q59 : ¬Tropic.Cmp q7 q15 q18 q16) => have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                   (Tropic.spot_intro q7 q20 3 q16 9 rfl rfl) q59 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ false q18 true _ _ q61 rfl)
                                   (Tropic.Pack.spot (Nat.pow 9 3)) q62 :); (Tropic.Lin.finish q7 q20 false q18 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q7 q20 2 q18 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q63) 0 (@Tropic.checked q7 q20 _ 9 rfl rfl) q64 :) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q20 2 q18 9 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q16 9 rfl rfl) (Classical.byContradiction q66) q64 (Tropic.Mag.twoMark q7 q8) :); have q68 := (Tropic.Mag.plus _ _ _ _ q57 _
                                   (Tropic.Mag.plus _ _ _ _ q58 _ q67) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q9 9 rfl rfl) q35
                                   (Tropic.Step.cmp_link _ q15 _ _ q45 q48) _ q68 q69 :); (Tropic.Mag.finish _ _ q70 :)
                                 exact Classical.byContradiction q71)
  have h1 : z.G.res x ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toSettings
                                 let q3 := q2.G
                                 let q4 := Scale.res q3 x
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Scale.v q3
                                 let q9 := Tropic.Step.one q7
                                 let q11 := Scale.R.val q4
                                 let q12 := x - q11
                                 let q14 := Tropic.Op.sub q7 q11 q9
                                 let q15 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => x) fun h => q12)) (Tropic.fork q7 3 (fun h => q14) (Tropic.fork q7 4 (fun h =>
                                   q11) fun h => Tropic.Op.sub q7 x q9)) }
                                 have q16 := Tropic.spot_intro q7 q15 5 (Tropic.Op.sub q7 x q9) 13 rfl rfl
                                 have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 x 13 rfl rfl) (Tropic.Op.subRow q7 x q9)
                                 have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 x 13 rfl rfl) (Tropic.Op.subRow q7 x q11)
                                 have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                 have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q14 _ (@Tropic.spot_intro q7 _ 3 q14 13 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 0 q9 13 rfl rfl) q11 _
                                   (@Tropic.spot_intro q7 _ 4 q11 13 rfl rfl) (@Tropic.Op.subRow q7 q11 q9))) _ q19
                                 have q21 := @Iff.mp (x ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 x q9)) (Tropic.Op.leSub q7 x q9) (And.right xs)
                                 let q34 := Tropic.Step.two q7
                                 have q43 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                 let q44 := q2.bar
                                 have q45 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q44 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                 have q46 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q44 q9 (And.left q43) (Tropic.Step.cmp_z _ _ _ _ q45)
                                 have q60 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.times
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) 1))) 13 rfl rfl
                                 have q65 := fun (q1 : ¬q4 ≤ 1) => have q27 := (fun (q25 : Tropic.Good q7 true true q14) => q1 (@Iff.mpr _ _ (@RTrop.le q3 q4 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q11 q9) q25)) :); have q29 := (fun
                                   (q13 : ¬Tropic.Promo q7 false q14 q12) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 2 q12 13 rfl rfl) q13 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q16 q21) (Tropic.Pack.spot (Nat.pow 13 2)) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ true q14 _ q20) _ q23 :); (Tropic.Lin.finish q7 q15 true q14 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q7 _ 3 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 2)))) q24 0 (@Tropic.checked q7 q15 _ 13 rfl rfl) q27 :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q33 := (fun
                                   (q31 : Tropic.Good q7 false false q14) => have q32 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ q11 (@Scale.R.val q3 1)) (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 q11 q9)
                                   (Tropic.Step.of_zero _ _ true q31) :); (q1 (Iff.mpr (@RTrop.le q3 q4 1) q32) :) :); have q39 := (fun (q36 : @Eq (NSA.Obj.El (fixed ℝ)) q11 (@Scale.R.val q3 1)) => have q37 := (Tropic.Step.of_zero _ _ true
                                   (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q11 q9) q36) :); have q38 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ q11 (@Scale.R.val q3 1)) (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 q11 q9) q37 :); (q1
                                   (Iff.mpr (@RTrop.le q3 q4 1) q38) :) :); have q40 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 1) (Iff.mpr (@Iff.refl _) q39) :); have q42 := (fun (q35 : ¬Tropic.Cmp q7 q8 q9 q14) => @Iff.mp _ (@Not (@Not
                                   (@Grow (NSA.Obj.El (fixed ℝ)) _ _ q8 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q11 (@Scale.R.val q3 1))))) (@Iff.refl _) q40 (@Iff.mpr _ _ (@Iff.refl _) q35) :);
                                   have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q14 13 rfl rfl) (Classical.byContradiction q42) q46 (Tropic.Mag.rootMark q7 q8) :);
                                   have q48 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q15 3 q14 13 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q12 13 rfl rfl) q30 q33 (Tropic.Mag.twoMark q7 q8) :); have q50 := (fun
                                   (q10 : ¬Tropic.Cmp q7 q8 q9 q12) => have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 2 q12 13 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 q9 13 rfl rfl) q10
                                   (Tropic.Step.cmp_link _ q34 _ _ q30 q33) _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) (@Tropic.checked q7 q15 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q52 := (fun (q5 : Tropic.Cmp q7 q8 x q9) =>
                                   @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) q5) (Classical.byContradiction q50) :); have q56 := (fun (q54 : Tropic.Good q7 true true x) =>
                                   Tropic.Step.cmp_z _ _ _ _ q52 (Tropic.Step.sign_zero q7 x (And.left xs) q54) :); have q62 := (fun (q53 : ¬Tropic.Cmp q7 q34 x q9) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                   (Tropic.spot_intro q7 q15 0 q9 13 rfl rfl) q53 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                   (Tropic.Lin.ofGood _ _ _ x _ _ _ q16 q21) :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q15 _ x _ q17) _ q58 :); (Tropic.Lin.finish q7 q15 true x true (Tropic.Pack.spot (Nat.pow 13 1))
                                   (Tropic.spot_intro q7 q15 1 x 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q59 0 q60 q56 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q15 1 x 13 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q9 13 rfl rfl) (Classical.byContradiction q62) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q7 q8) :);
                                   have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 x 13 rfl rfl) q52 q46 _ q63 (@Tropic.checked q7 q15 _ 13 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q64 :)
                                 exact Classical.byContradiction q65)
  unfold lag
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h1 U.dim_nonneg,(m.reach U x).dim_nonneg]
  · exact (sub_le_self _ (mul_nonneg h0 U.dim_nonneg)).trans g

variable {m U}

namespace Full
variable (h : m.Full U)
include h

set_option maxHeartbeats 4000000 in
lemma lag_add (xs : Tip x) (ys : Tip y) :
    m.lag U (x+y) = m.lag U x + m.lag U y := by
  have zip := z.bij_linkUp (x := x) (y := y) (w := x+y)
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := z.toParams
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Tropic.Step.one q5
         let q8 := q2.toSettings
         have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
         have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
         have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 0 q6 7 rfl rfl
         have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 2 (Tropic.Op.sub q5 x q6) 7 rfl rfl
         have q14 := @Iff.mp (x ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 x q6)) (Tropic.Op.leSub q5 x q6) (And.right xs)
         have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) 1 x 7 rfl rfl
         have q25 := fun (q1 : ¬Params.Width q2 x) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) x q6) => q1 (@And.intro _ _ (@And.left _ _ xs) q3) :); have q19 := (fun (q17 : Tropic.Good q5 true true x) =>
           Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 x (And.left xs) q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) x q6) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _
           (@Tropic.Lin.ofZero q5 _ _ x _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) x _ (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl) (@Tropic.Op.subRow q5 x q6))) _ q15 :);
           (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Op.sub q5 x q6) }) true x true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 x 7 rfl rfl)
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q12 (Classical.byContradiction q21)
           (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Scale.v (Params.d q2))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 x 7 rfl rfl) q7 q10 _ q23
           (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
         exact Classical.byContradiction q25)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := z.toParams
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Tropic.Step.one q5
                                                    let q8 := q2.toSettings
                                                    have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                    have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                    have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 0 q6 7 rfl rfl
                                                    have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 2 (Tropic.Op.sub q5 y q6) 7 rfl rfl
                                                    have q14 := @Iff.mp (y ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 y q6)) (Tropic.Op.leSub q5 y q6) (And.right ys)
                                                    have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) 1 y 7 rfl rfl
                                                    have q25 := fun (q1 : ¬Params.Width q2 y) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) y q6) => q1 (@And.intro _ _ (@And.left _ _ ys) q3) :); have q19 := (fun
                                                      (q17 : Tropic.Good q5 true true y) => Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 y (And.left ys) q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) y q6) =>
                                                      have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ y _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ y _ (@Tropic.Lin.radd q5 _ _ _
                                                      (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) y _ (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl) (@Tropic.Op.subRow q5 y q6))) _ q15 :);
                                                      (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Op.sub q5 y q6) }) true y true (Tropic.Pack.spot (Nat.pow 7 1))
                                                      (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0
                                                      (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5
                                                      (Scale.v (Params.d q2))) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 y 7 rfl rfl) q7 q10 _ q23
                                                      (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                                                    exact Classical.byContradiction q25)) (by 
                            (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             let q3 := x + y
                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                             let q7 := Tropic.Step.one q6
                             let q9 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x)) (Tropic.fork q6 3 (fun h => y) (Tropic.fork q6 4 (fun h =>
                               Tropic.Op.sub q6 x q7) fun h => Tropic.Op.sub q6 y q7)) }
                             have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q9 3 y 15 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q3 15 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                             have q11 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q10)
                             have q12 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q9 2 x 15 rfl rfl) (And.left xs)
                             have q13 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q9 3 y 15 rfl rfl) (And.left ys)
                             have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q12 (Tropic.Pack.spot (Nat.pow 15 3)) q13
                             have q16 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q9 true q3 false (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q6 _ 1 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q14) 0 (@Tropic.checked q6 q9 _ 15 rfl rfl) q8
                             let q19 := q2.toSettings
                             have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Tropic.Step.two q6) (Scale.v q19.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q21 := Tropic.Step.cmp_link q6 (Scale.v q19.sharp) (Scale.v q19.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
                             have q23 := Tropic.Lin.rzPlus _ _ _ q10 _ (@Tropic.Lin.rzPlus q6 q9 _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 4 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q9 0 q7 15 rfl rfl) x _
                               (Tropic.spot_intro q6 q9 2 x 15 rfl rfl) (@Tropic.Op.subRow q6 x q7)) _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 5 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q9 0 q7 15 rfl rfl) y _
                               (Tropic.spot_intro q6 q9 3 y 15 rfl rfl) (@Tropic.Op.subRow q6 y q7)))
                             have q27 := Tropic.spot_intro q6 q9 4 (Tropic.Op.sub q6 x q7) 15 rfl rfl
                             have q28 := @Iff.mp (x ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 x q7)) (Tropic.Op.leSub q6 x q7) (And.right xs)
                             have q29 := Tropic.spot_intro q6 q9 5 (Tropic.Op.sub q6 y q7) 15 rfl rfl
                             have q30 := @Iff.mp (y ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 y q7)) (Tropic.Op.leSub q6 y q7) (And.right ys)
                             have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q27 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                               (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q29 q30)
                             have q39 := fun (q1 : ¬Params.Width q2 q3) => have q18 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q17 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                               (Classical.byContradiction q16) q4 :); (q1 q17 :) :); have q34 := (fun (q32 : Tropic.Good q6 true true q3) => have q33 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q16) q32 :);
                               (Tropic.Step.cmp_z _ _ _ _ q18 q33 :) :); have q36 := (fun (q22 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                               (Tropic.spot_intro q6 q9 0 q7 15 rfl rfl) q22 :); have q25 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q24 2 :); have q26 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.ofZero _ _ true q3 _ q23) _ q25 :); (Tropic.Lin.finish q6 q9 true q3 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q9 1 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q31) 0
                               (@Tropic.checked q6 q9 _ 15 rfl rfl) q34 :) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q9 1 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q9 0 q7 15 rfl rfl) (Classical.byContradiction q36)
                               (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2))) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
                               (@Tropic.spot_intro _ _ 1 q3 15 rfl rfl) q18 q21 _ q37 (@Tropic.checked q6 q9 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
                             exact Classical.byContradiction q39)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := z.toSettings
                                                                        let q3 := Scale.v q2.sharp
                                                                        let q4 := x + y
                                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                        have q7 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 0 (q4 - q4) 5 rfl rfl
                                                                        have q8 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 1 q4 5 rfl rfl
                                                                        have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q6 q4 q4)
                                                                        have q10 := Tropic.Lin.ofZero _ _ false (q4 - q4) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                                        let q12 := Tropic.Step.one q6
                                                                        have q14 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                        have q15 := Tropic.Step.cmp_link q6 q3 (Scale.v q2.G) q12 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                        have q18 := fun (q1 : ¬AlmostEq q3 q4 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q6 q3 q12 (q4 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :);
                                                                          have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) q15 :);
                                                                          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q10 0 (@Tropic.checked q6 _ _ 5 rfl rfl) q16 :)
                                                                        exact Classical.byContradiction q18))
  have rv : z.G.res (x+y) = z.G.res x + z.G.res y := by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := z.toSettings
                                                         let q3 := q2.G
                                                         let q4 := x + y
                                                         let q5 := Scale.res q3 q4
                                                         let q6 := Scale.res q3 x
                                                         let q7 := Scale.res q3 y
                                                         let q8 := q6 + q7
                                                         have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                         let q12 := Scale.v q3
                                                         let q13 := Tropic.Step.one q11
                                                         let q15 := Scale.R.val q7
                                                         let q16 := y - q15
                                                         let q18 := Tropic.Step.two q11
                                                         let q19 := Scale.R.val q5
                                                         let q20 := Scale.R.val q6
                                                         let q21 := q20 + q15
                                                         let q22 := Tropic.Op.sub q11 q19 q21
                                                         let q23 := q4 - q19
                                                         let q24 := x - q20
                                                         let q25 := Tropic.Op.sub q11 y q13
                                                         let q26 := Tropic.Op.sub q11 x q13
                                                         let q27 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q13) (Tropic.fork q11 1 (fun h => y) fun h => q16))
                                                                                             (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q22) fun h => q20) (Tropic.fork q11 5 (fun h => q15) fun h => q21))) (Tropic.fork q11 9
                                                           (Tropic.fork q11 7 (fun h => q19) (Tropic.fork q11 8 (fun h => x) fun h => q4)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q23) fun h => q24) (Tropic.fork q11 12 (fun h =>
                                                           q25) fun h => q26))) }
                                                         have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q27 3 q22 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 6 q21 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 7 q19 23 rfl rfl)
                                                           (Tropic.Op.subRow q11 q19 q21)
                                                         have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 9 q4 23 rfl rfl) rfl
                                                         have q30 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q29)
                                                         have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 _ q20 _ (@Tropic.spot_intro q11 _ 4 q20 23 rfl rfl) q15 _ (@Tropic.spot_intro q11 _ 5 q15 23 rfl rfl) q21 _
                                                           (@Tropic.spot_intro q11 _ 6 q21 23 rfl rfl) rfl) _ q30
                                                         have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q27 10 q23 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 7 q19 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 9 q4 23 rfl rfl)
                                                           (Tropic.Op.subRow q11 q4 q19)
                                                         have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q27 _ (@Tropic.Lin.radd q11 q27 q24 _ (@Tropic.spot_intro q11 q27 11 q24 23 rfl rfl) q20 _
                                                           (@Tropic.spot_intro q11 q27 4 q20 23 rfl rfl) x _ (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) (@Tropic.Op.subRow q11 x q20))) _ (@Tropic.Lin.rzNeg q11 q27 _
                                                           (@Tropic.Lin.radd q11 q27 q16 _ (@Tropic.spot_intro q11 q27 2 q16 23 rfl rfl) q15 _ (@Tropic.spot_intro q11 q27 5 q15 23 rfl rfl) y _ (Tropic.spot_intro q11 q27 1 y 23 rfl rfl)
                                                           (@Tropic.Op.subRow q11 y q15)))
                                                         have q34 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                                                         have q37 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                         let q38 := q2.bar
                                                         have q39 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q38 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                         have q40 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q38 q13 (And.left q37) (Tropic.Step.cmp_z _ _ _ _ q39)
                                                         have q47 := @Iff.mp (y ≤ 1) (Tropic.Good q11 true true q25) (Tropic.Op.leSub q11 y q13) (And.right ys)
                                                         have q48 := Tropic.Lin.ofGood _ _ _ y _ _ _ (Tropic.spot_intro q11 q27 12 q25 23 rfl rfl) q47
                                                         have q68 := @Iff.mp (x ≤ 1) (Tropic.Good q11 true true q26) (Tropic.Op.leSub q11 x q13) (And.right xs)
                                                         have q69 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q11 q27 13 q26 23 rfl rfl) q68
                                                         have q80 := fun (q36 : ¬Tropic.Cmp q11 q12 q4 q13) => have q59 := (fun (q43 : Tropic.Cmp q11 q18 q4 y) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q11 q27 9 q4 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) q43 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q11 q12) :); have q53 := (fun
                                                           (q51 : Tropic.Good q11 true true y) => Tropic.Step.cmp_link _ _ _ _ q43 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Step.sign_zero q11 y (And.left ys) q51) :); have q55 := (fun
                                                           (q45 : ¬Tropic.Cmp q11 q18 y q13) => have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) q45 :); have q49 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _
                                                           (@Tropic.Lin.ofZero q11 q27 _ y _ (@Tropic.Lin.radd q11 q27 q25 _ (@Tropic.spot_intro q11 q27 12 q25 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) y _
                                                           (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) (@Tropic.Op.subRow q11 y q13))) _ q49 :); (Tropic.Lin.finish q11 q27 true y true (Tropic.Pack.spot (Nat.pow 23 1))
                                                           (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 12))))) q50 0 (@Tropic.checked q11 q27 _ 23 rfl rfl) q53 :) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ q43 (Tropic.Step.cmp_z _ _ _ _ q36) :);
                                                           have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) (Classical.byContradiction q55) q56
                                                           (Tropic.Mag.twoMark q11 q12) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 9 q4 23 rfl rfl) q36 q40 _
                                                           (Tropic.Mag.plus _ _ _ _ q44 _ q57) (@Tropic.checked q11 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                           (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) q59 :); have q64 := (fun (q41 : ¬Tropic.Cmp q11 q18 q4 x) => have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                           (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) q41 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q42 (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 1))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q27 _ q4 _ q29) _ q61 :); (Tropic.Lin.finish q11 q27 false q4 true (Tropic.Pack.spot
                                                           (Nat.pow 23 9)) (Tropic.spot_intro q11 q27 9 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
                                                           (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 1))))) q62 0 (@Tropic.checked q11 q27 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q36) :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q11 q27 9 q4 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                           (Tropic.Mag.twoMark q11 q12) :); have q74 := (fun (q72 : Tropic.Good q11 true true x) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                           (Tropic.Step.sign_zero q11 x (And.left xs) q72) :); have q76 := (fun (q66 : ¬Tropic.Cmp q11 q18 x q13) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) q66 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q67 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 23 13))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q27 _ x _ (@Tropic.Lin.radd q11 q27 q26 _
                                                           (@Tropic.spot_intro q11 q27 13 q26 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) x _ (Tropic.spot_intro q11 q27 8 x 23 rfl rfl)
                                                           (@Tropic.Op.subRow q11 x q13))) _ q70 :); (Tropic.Lin.finish q11 q27 true x true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q71 0 (@Tropic.checked q11 q27 _ 23 rfl rfl) q74 :) :);
                                                           have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) (Classical.byContradiction q76) q77 (Tropic.Mag.twoMark q11 q12) :);
                                                           have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 9 q4 23 rfl rfl) q36 q40 _
                                                           (Tropic.Mag.plus _ _ _ _ q65 _ q78) (@Tropic.checked q11 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                                         have q81 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q80)
                                                         have q82 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q23) (@Iff.refl _) q81
                                                         let q88 := Scale.R.val q8
                                                         have q112 := fun (q100 : ¬Tropic.Cmp q11 q12 x q13) => have q107 := (fun (q105 : Tropic.Good q11 true true x) => Tropic.Step.cmp_z _ _ _ _ q100 (Tropic.Step.sign_zero q11 x
                                                           (And.left xs) q105) :); have q109 := (fun (q101 : ¬Tropic.Cmp q11 q18 x q13) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q102 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 23 13))) q69 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q27 _ x _ (@Tropic.Lin.radd q11 q27 q26 _
                                                           (Tropic.spot_intro q11 q27 13 q26 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) x _ (Tropic.spot_intro q11 q27 8 x 23 rfl rfl)
                                                           (@Tropic.Op.subRow q11 x q13))) _ q103 :); (Tropic.Lin.finish q11 q27 true x true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q104 0 (@Tropic.checked q11 q27 _ 23 rfl rfl) q107 :) :);
                                                           have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) (Classical.byContradiction q109)
                                                           (Tropic.Step.cmp_z _ _ _ _ q100) (Tropic.Mag.twoMark q11 q12) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q11 q27 8 x 23 rfl rfl) q100 q40 _ q110 (@Tropic.checked q11 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :)
                                                         have q113 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q112)
                                                         have q114 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q24) (@Iff.refl _) q113
                                                         have q138 := fun (q1 : ¬q5 = q8) => have q85 := (fun (q83 : Tropic.Good q11 false false q22) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q5 q8) (@Iff.mpr _ _
                                                           (@Tropic.Op.eqSub q11 q19 q21) q83)) :); have q89 := (fun (q87 : q19 = q88) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q5 q8) q87) :); have q90 := (Tropic.Op.impApp _ _
                                                           (@Scale.R.gap q3 q5 q8) (Iff.mpr (@Iff.refl _) q89) :); have q92 := (fun (q86 : ¬Tropic.Cmp q11 q12 q13 q22) => @Iff.mp _ (¬¬Grow q12 1 (q19 - q88)) (@Iff.refl _) q90 (@Iff.mpr _ _
                                                           (@Iff.refl _) q86) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 3 q22 23 rfl rfl)
                                                           (Classical.byContradiction q92) q40 (Tropic.Mag.rootMark q11 q12) :); have q96 := (fun (q35 : Tropic.Cmp q11 q18 q22 q23) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q11 q27 3 q22 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 10 q23 23 rfl rfl) q35 q85 (Tropic.Mag.twoMark q11 q12) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q11 q27 10 q23 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) q82 (Tropic.Step.cmp_link _ _ _ _ q35 q85) _ (Tropic.Mag.plus _ _ _ _ q93 _ q94)
                                                           (@Tropic.checked q11 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :); have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                           (Tropic.spot_intro q11 q27 10 q23 23 rfl rfl) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q22 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 10))) q97 :); have q116 := (fun (q99 : Tropic.Cmp q11 q18 q22 q24) => have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q27 11 q24 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) q114 (Tropic.Step.cmp_link _ _ _ _ q99 q85) _ (@Tropic.Mag.plus q11 q27 q12 _ q93 _ (@Tropic.Mag.weak q11 q27 q12 q18 q22 _
                                                           (Tropic.spot_intro q11 q27 3 q22 23 rfl rfl) q24 _ (Tropic.spot_intro q11 q27 11 q24 23 rfl rfl) q99 q85 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q27 _ 23 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q115 :) :); have q117 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q27 11 q24 23 rfl rfl) q116 :); have q121 := (fun
                                                           (q17 : ¬Tropic.Cmp q11 q18 q22 q16) => have q118 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q27 2 q16 23 rfl rfl) q17 :);
                                                           have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q117 (Tropic.Pack.spot (Nat.pow 23 2)) q118 :); (Tropic.Lin.finish q11 q27 false q22 false (Tropic.Pack.spot
                                                           (Nat.pow 23 3)) (@Tropic.spot_intro q11 _ 3 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q119) 0
                                                           (@Tropic.checked q11 q27 _ 23 rfl rfl) q85 :) :); have q122 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q121) q85 :); have q124 := (fun
                                                           (q14 : ¬Tropic.Cmp q11 q12 q13 q16) => have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 2 q16 23 rfl rfl) _ _
                                                           (@Tropic.spot_intro q11 _ 0 q13 23 rfl rfl) q14 q122 _ (@Tropic.Mag.plus q11 q27 q12 _ q93 _ (@Tropic.Mag.weak q11 q27 q12 q18 q22 _
                                                           (Tropic.spot_intro q11 q27 3 q22 23 rfl rfl) q16 _ (Tropic.spot_intro q11 q27 2 q16 23 rfl rfl) (Classical.byContradiction q121) q85 (Tropic.Mag.twoMark q11 q12)))
                                                           (@Tropic.checked q11 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :) :); have q126 := (fun (q9 : Tropic.Cmp q11 q12 y q13) => @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q16)
                                                           (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) q9) (Classical.byContradiction q124) :); have q133 := (fun (q131 : Tropic.Good q11 true true y) =>
                                                           Tropic.Step.cmp_z _ _ _ _ q126 (Tropic.Step.sign_zero q11 y (And.left ys) q131) :); have q135 := (fun (q127 : ¬Tropic.Cmp q11 q18 y q13) =>
                                                           have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 0))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q48 :); have q130 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q27 _ y _
                                                           (@Tropic.Lin.radd q11 q27 q25 _ (Tropic.spot_intro q11 q27 12 q25 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) y _ (Tropic.spot_intro q11 q27 1 y 23 rfl rfl)
                                                           (@Tropic.Op.subRow q11 y q13))) _ q129 :); (Tropic.Lin.finish q11 q27 true y true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) q130 0 (@Tropic.checked q11 q27 _ 23 rfl rfl) q133 :) :);
                                                           have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q27 1 y 23 rfl rfl) _ _ (Tropic.spot_intro q11 q27 0 q13 23 rfl rfl) (Classical.byContradiction q135)
                                                           (Tropic.Step.cmp_z _ _ _ _ q126) (Tropic.Mag.twoMark q11 q12) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                                                           (@Tropic.spot_intro _ _ 1 y 23 rfl rfl) q126 q40 _ q136 (@Tropic.checked q11 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :)
                                                         exact Classical.byContradiction q138)
  rw [lag, ← h.zip xs ys,zip.1.dim_image,Sub.dim_prod,lag,lag,rv]; ring

lemma lag_super (hx : z.Width x) (hy : z.Width y) :
    m.lag U x + m.lag U y ≤ m.lag U (x+y) := by
  have hw : z.Width (x+y) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toParams
                                 let q3 := x + y
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.one q6
                                 let q9 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => y) fun h => x) }
                                 have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 3 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q9 2 y 7 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q3 7 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                                 have q11 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                 have q12 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q9 3 x 7 rfl rfl) (@And.left _ _ hx)
                                 have q13 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q9 2 y 7 rfl rfl) (@And.left _ _ hy)
                                 have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q12 (Tropic.Pack.spot (Nat.pow 7 2)) q13
                                 have q16 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q9 true q3 false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q14) 0 (@Tropic.checked q6 q9 _ 7 rfl rfl) q8
                                 let q19 := Tropic.Step.two q6
                                 let q20 := q2.toSettings
                                 have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q19 (Scale.v q20.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                 have q22 := Tropic.Step.cmp_link q6 (Scale.v q20.sharp) (Scale.v q20.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q21)
                                 have q41 := fun (q1 : ¬Params.Width q2 q3) => have q18 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q17 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                   (Classical.byContradiction q16) q4 :); (q1 q17 :) :); have q27 := (fun (q24 : Tropic.Cmp q6 q19 q3 x) => have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q9 _ _ x _
                                   (Tropic.spot_intro q6 q9 3 x 7 rfl rfl) q7 _ (Tropic.spot_intro q6 q9 0 q7 7 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_link q6 q19 q3 x q24 (@Tropic.Step.cmp_z q6 _ q3 q7 q18))
                                   (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q9 _ q19 q3 _ (Tropic.spot_intro q6 q9 1 q3 7 rfl rfl) x _ (Tropic.spot_intro q6 q9 3 x 7 rfl rfl) q24 (@Tropic.Step.cmp_z q6 _ q3 q7 q18)
                                   (@Tropic.Mag.twoMark q6 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q9 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q3 7 rfl rfl) q18 q22 _ q25
                                   (@Tropic.checked q6 q9 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q9 3 x 7 rfl rfl) q27 :); have q34 := (fun
                                   (q32 : Tropic.Good q6 true true q3) => have q33 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q16) q32 :); (Tropic.Step.cmp_z _ _ _ _ q18 q33 :) :); have q36 := (fun
                                   (q23 : ¬Tropic.Cmp q6 q19 q3 y) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q9 2 y 7 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 3))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q9 _ q3 _ q10) _ q30 :);
                                   (Tropic.Lin.finish q6 q9 true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q6 q9 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                   (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 7 2))))) q31 0 (@Tropic.checked q6 q9 _ 7 rfl rfl) q34 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (@Tropic.Step.cmp_z q6 _ q3 q7 q18) :);
                                   have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q9 2 y 7 rfl rfl) _ _ (Tropic.spot_intro q6 q9 0 q7 7 rfl rfl) (@And.right _ _ hy) q37 (@Tropic.Mag.rootMark q6 _) :);
                                   have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q6 q9 _ q19 q3 _ (Tropic.spot_intro q6 q9 1 q3 7 rfl rfl) y _ (Tropic.spot_intro q6 q9 2 y 7 rfl rfl) (Classical.byContradiction q36)
                                   (@Tropic.Step.cmp_z q6 _ q3 q7 q18) (@Tropic.Mag.twoMark q6 _)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                   (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) q18 q22 _ q39 (@Tropic.checked q6 q9 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :)
                                 exact Classical.byContradiction q41)
  have rv : z.G.res (x+y) = z.G.res x + z.G.res y := by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := z.toSettings
                                                         let q3 := q2.G
                                                         let q4 := x + y
                                                         let q5 := Scale.res q3 q4
                                                         let q6 := Scale.res q3 x
                                                         let q7 := Scale.res q3 y
                                                         let q8 := q6 + q7
                                                         have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                         let q12 := Scale.v q3
                                                         let q13 := Tropic.Step.one q11
                                                         let q14 := q2.bar
                                                         have q15 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q14 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                         let q16 := Scale.v q2.r
                                                         have q17 := Tropic.Step.cmp_link q11 q16 q14 q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                         let q18 := Scale.v q2.h
                                                         let q19 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v (Params.d z.toParams)) q16) q18) q12
                                                         have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q19)
                                                         have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                         let q22 := Scale.R.val q7
                                                         let q23 := y - q22
                                                         let q24 := Scale.R.val q5
                                                         let q25 := Scale.R.val q6
                                                         let q26 := q25 + q22
                                                         let q27 := Tropic.Op.sub q11 q24 q26
                                                         let q28 := q4 - q24
                                                         let q29 := x - q25
                                                         let q30 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q23) fun h => q13) (Tropic.fork q11 2
                                                                                             (fun h => q27) fun h => q14)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => q18) fun h => Tropic.Step.cost q11 q18) (Tropic.fork q11 6 (fun h =>
                                                                                             q12) fun h => Tropic.Step.cost q11 q12))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => y) fun h => q25) (Tropic.fork q11 10
                                                           (fun h => q22) fun h => q26)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => q24) fun h => x) (Tropic.fork q11 14 (fun h => q4) (Tropic.fork q11 15 (fun h => q28) fun h =>
                                                           q29)))) }
                                                         have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q30 3 q14 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) (And.right (Settings.on_r q2))
                                                           (Tropic.Step.cmp_z _ _ _ _ q15) q21
                                                         have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 1 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 3 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                           (@Params.gaps_d _))) q17 _ q31 (@Tropic.checked q11 q30 _ 23 rfl rfl)
                                                         have q33 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                         have q34 := @Iff.mp _ (¬Tropic.Cmp q11 q16 q18 q13) (@Iff.refl _) (And.left (And.right q33))
                                                         have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl)
                                                         have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q35) _ (@Tropic.Mag.plus q11 q30 q19 _ (@Tropic.Mag.marked q11 q30 q19 q18 _
                                                           (@Tropic.spot_intro q11 q30 5 _ 23 rfl rfl) (@Tropic.Mag.rightMark q11 q19 _ q18 q20)) _ (@Tropic.Mag.weak q11 q30 q19 _ q18 _ (Tropic.spot_intro q11 q30 4 q18 23 rfl rfl) _ _
                                                           (@Tropic.spot_intro q11 q30 5 _ 23 rfl rfl) (@Tropic.Step.cost_lb q11 q18) (@Tropic.Step.cmp_z q11 q16 q18 q13 q34) (@Tropic.Mag.twoMark q11 q19)))
                                                         have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 4 q18 23 rfl rfl) q34 q17 _ q36
                                                           (@Tropic.checked q11 q30 _ 23 rfl rfl)
                                                         have q38 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q30 7 _ 23 rfl rfl) (@Tropic.Mag.rightMark q11 q19 _ q12 (Tropic.Mag.rootMark q11 q19))
                                                         have q39 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q12 q13) (@Iff.refl _) (@And.right _ _ (And.right q33))
                                                         have q40 := Tropic.spot_intro q11 q30 7 (Tropic.Step.cost q11 q12) 23 rfl rfl
                                                         let q41 := Tropic.Step.two q11
                                                         have q42 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q11 q30 6 q12 23 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q39)
                                                           (Tropic.Mag.twoMark q11 q19)
                                                         have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q35) _ (Tropic.Mag.plus _ _ _ _ q38 _ q42)
                                                         have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 6 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                           (And.right q33))) q17 _ q43 (@Tropic.checked q11 q30 _ 23 rfl rfl)
                                                         have q45 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q37) q44
                                                         have q47 := fun (q9 : ¬Tropic.Cmp q11 q12 y q13) => have q46 := (Tropic.Mag.joinOut _ _ _ _ q45 (@Tropic.Mag.forceOut q11 q30 q19 q12 q13 _
                                                           (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) y _ (@Tropic.spot_intro q11 q30 8 y 23 rfl rfl) q9 q17 _ (@Tropic.Mag.weak q11 q30 q19 _ y _
                                                           (@Tropic.spot_intro q11 q30 8 y 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) (@And.right _ _ hy) (@Tropic.Step.cmp_z q11 q12 y q13 q9)
                                                           (@Tropic.Mag.leftMark q11 q19 _ q16 (Tropic.Mag.leftMark _ _ _ _ q20))) (@Tropic.checked q11 q30 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q46 :)
                                                         have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) (Classical.byContradiction q47)
                                                         have q49 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q23) (@Iff.refl _) q48
                                                         have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q30 9 q25 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 10 q22 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q11 q30 11 q26 23 rfl rfl) rfl
                                                         have q52 := Tropic.Lin.radd q11 q30 q27 (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q11 q30 2 q27 23 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 23 11))
                                                           (Tropic.spot_intro q11 q30 11 q26 23 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q11 q30 12 q24 23 rfl rfl) (Tropic.Op.subRow q11 q24 q26)
                                                         have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q30 13 x 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 8 y 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 14 q4 23 rfl rfl)
                                                           (@Eq.refl (Hy ℝ) q4)
                                                         have q54 := Tropic.Lin.rzNeg q11 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 14)))) q53
                                                         have q55 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54)
                                                         have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q30 15 q28 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 12 q24 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 14 q4 23 rfl rfl)
                                                           (Tropic.Op.subRow q11 q4 q24)
                                                         have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q30 _ (@Tropic.Lin.radd q11 q30 q29 _ (@Tropic.spot_intro q11 q30 16 q29 23 rfl rfl) q25 _
                                                           (Tropic.spot_intro q11 q30 9 q25 23 rfl rfl) x _ (Tropic.spot_intro q11 q30 13 x 23 rfl rfl) (@Tropic.Op.subRow q11 x q25))) _ (@Tropic.Lin.rzNeg q11 q30 _
                                                           (@Tropic.Lin.radd q11 q30 q23 _ (@Tropic.spot_intro q11 q30 0 q23 23 rfl rfl) q22 _ (Tropic.spot_intro q11 q30 10 q22 23 rfl rfl) y _ (Tropic.spot_intro q11 q30 8 y 23 rfl rfl)
                                                           (@Tropic.Op.subRow q11 y q22)))
                                                         have q58 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57)
                                                         have q62 := fun (q60 : ¬Tropic.Cmp q11 q12 q4 q13) => have q61 := (Tropic.Mag.joinOut _ _ _ _ q45 (@Tropic.Mag.forceOut q11 q30 q19 q12 q13 _
                                                           (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) q4 _ (Tropic.spot_intro q11 q30 14 q4 23 rfl rfl) q60 q17 _ (@Tropic.Mag.weak q11 q30 q19 _ q4 _
                                                           (Tropic.spot_intro q11 q30 14 q4 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) (@And.right _ _ hw) (@Tropic.Step.cmp_z q11 q12 q4 q13 q60)
                                                           (@Tropic.Mag.leftMark q11 q19 _ q16 (Tropic.Mag.leftMark _ _ _ _ q20))) (@Tropic.checked q11 q30 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q61 :)
                                                         have q63 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q62)
                                                         have q64 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q28) (@Iff.refl _) q63
                                                         let q70 := Scale.R.val q8
                                                         have q84 := fun (q82 : ¬Tropic.Cmp q11 q12 x q13) => have q83 := (Tropic.Mag.joinOut _ _ _ _ q45 (@Tropic.Mag.forceOut q11 q30 q19 q12 q13 _
                                                           (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) x _ (Tropic.spot_intro q11 q30 13 x 23 rfl rfl) q82 q17 _ (@Tropic.Mag.weak q11 q30 q19 _ x _
                                                           (Tropic.spot_intro q11 q30 13 x 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_z q11 q12 x q13 q82)
                                                           (@Tropic.Mag.leftMark q11 q19 _ q16 (Tropic.Mag.leftMark _ _ _ _ q20))) (@Tropic.checked q11 q30 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q83 :)
                                                         have q85 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q84)
                                                         have q86 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q29) (@Iff.refl _) q85
                                                         have q96 := fun (q1 : ¬q5 = q8) => have q67 := (fun (q65 : Tropic.Good q11 false false q27) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q5 q8) (@Iff.mpr _ _
                                                           (@Tropic.Op.eqSub q11 q24 q26) q65)) :); have q71 := (fun (q69 : q24 = q70) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q5 q8) q69) :); have q72 := (Tropic.Op.impApp _ _
                                                           (@Scale.R.gap q3 q5 q8) (Iff.mpr (@Iff.refl _) q71) :); have q74 := (fun (q68 : ¬Tropic.Cmp q11 q12 q13 q27) => @Iff.mp _ (¬¬Grow q12 1 (q24 - q70)) (@Iff.refl _) q72 (@Iff.mpr _ _
                                                           (@Iff.refl _) q68) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 2 q27 23 rfl rfl)
                                                           (Classical.byContradiction q74) q17 (Tropic.Mag.rootMark q11 q12) :); have q78 := (fun (q59 : Tropic.Cmp q11 q41 q27 q28) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q11 q30 2 q27 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 15 q28 23 rfl rfl) q59 q67 (Tropic.Mag.twoMark q11 q12) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q11 q30 15 q28 23 rfl rfl) _ _ (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) q64 (Tropic.Step.cmp_link _ _ _ _ q59 q67) _ (Tropic.Mag.plus _ _ _ _ q75 _ q76)
                                                           (@Tropic.checked q11 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall q11 q30 false q27 true q28 (Tropic.Pack.spot (Nat.pow 23 15))
                                                           (Tropic.spot_intro q11 q30 15 q28 23 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q27 _ q58) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 15))) q79 :); have q88 := (fun (q81 : Tropic.Cmp q11 q41 q27 q29) => have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q30 16 q29 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q11 q30 1 q13 23 rfl rfl) q86 (Tropic.Step.cmp_link _ _ _ _ q81 q67) _ (@Tropic.Mag.plus q11 q30 q12 _ q75 _ (@Tropic.Mag.weak q11 q30 q12 q41 q27 _
                                                           (Tropic.spot_intro q11 q30 2 q27 23 rfl rfl) q29 _ (Tropic.spot_intro q11 q30 16 q29 23 rfl rfl) q81 q67 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q30 _ 23 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q87 :) :); have q89 := (Tropic.Lin.ofSmall q11 q30 false q27 false q29 (Tropic.Pack.spot (Nat.pow 23 16))
                                                           (Tropic.spot_intro q11 q30 16 q29 23 rfl rfl) q88 :); have q93 := (fun (q50 : ¬Tropic.Cmp q11 q41 q27 q23) => have q90 := (Tropic.Lin.ofSmall q11 q30 false q27 false q23
                                                           (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q11 q30 0 q23 23 rfl rfl) q50 :); have q91 := (Tropic.Lin.plus q11 q30 false q27 (Tropic.Pack.spot (Nat.pow 23 16)) q89
                                                           (Tropic.Pack.spot (Nat.pow 23 0)) q90 :); (Tropic.Lin.finish q11 q30 false q27 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q11 q30 2 q27 23 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 23 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 12)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
                                                           (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                           (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q91) 0 (@Tropic.checked q11 q30 _ 23 rfl rfl) q67 :) :);
                                                           have q94 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q93) q67 :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                                                           (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q49 q94 _ (@Tropic.Mag.plus q11 q30 q12 _ q75 _ (@Tropic.Mag.weak q11 q30 q12 q41 q27 _ (Tropic.spot_intro q11 q30 2 q27 23 rfl rfl) q23 _
                                                           (Tropic.spot_intro q11 q30 0 q23 23 rfl rfl) (Classical.byContradiction q93) q67 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q30 _ 23 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q95 :)
                                                         exact Classical.byContradiction q96)
  have le := Sub.dim_mono (h.linkUp hx hy hw (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := z.toSettings
                                                  let q3 := Scale.v q2.sharp
                                                  let q4 := x + y
                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                  have q7 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 0 (q4 - q4) 5 rfl rfl
                                                  have q8 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 1 q4 5 rfl rfl
                                                  have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q6 q4 q4)
                                                  have q10 := Tropic.Lin.ofZero _ _ false (q4 - q4) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                  let q12 := Tropic.Step.one q6
                                                  let q14 := q2.bar
                                                  have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                  have q16 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q14 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                  have q19 := fun (q1 : ¬AlmostEq q3 q4 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q6 q3 q12 (q4 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q13) q16 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q10 0 (@Tropic.checked q6 _ _ 5 rfl rfl) q17 :)
                                                  exact Classical.byContradiction q19)))
  rw [(z.bij_linkUp hx hy hw (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toSettings
                                  let q3 := Scale.v q2.sharp
                                  let q4 := x + y
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  have q7 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 0 (q4 - q4) 5 rfl rfl
                                  have q8 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 1 q4 5 rfl rfl
                                  have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q6 q4 q4)
                                  have q10 := Tropic.Lin.ofZero _ _ false (q4 - q4) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                  let q12 := Tropic.Step.one q6
                                  let q14 := q2.bar
                                  have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q16 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q14 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                  have q19 := fun (q1 : ¬AlmostEq q3 q4 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q6 q3 q12 (q4 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q13) q16 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q10 0 (@Tropic.checked q6 _ _ 5 rfl rfl) q17 :)
                                  exact Classical.byContradiction q19))).1.dim_image,Sub.dim_prod] at le
  unfold lag; rw [rv]; linarith only [le]

omit h in
private lemma pathAux (xs : Tip x) :
    ∃ f : fixed ℕ ⟶ᵢ fixed ℝ, f 0 = 0 ∧ ∀ i, Tip (f i) ∧
      (f i + x = f (i+1) ∨ f i + x = f (i+1) + 1) := by
  unfold Tip at *
  (suffices q0 : ∀ {x : ℝ}, OfNat.ofNat (nat_lit 0) ≤ x ∧ x ≤ OfNat.ofNat (nat_lit 1) → ∃ (f : ℕ → ℝ), f (OfNat.ofNat (nat_lit 0)) = OfNat.ofNat (nat_lit 0) ∧ ∀ (i : ℕ), (OfNat.ofNat (nat_lit 0) ≤ f i ∧ f i ≤ OfNat.ofNat
     (nat_lit 1)) ∧ (f i + x = f (i + OfNat.ofNat (nat_lit 1)) ∨ f i + x = f (i + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q17 := Arr (fixed ℕ) q4
      have q65 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q63 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℝ 1) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q9 :); have q61 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q11.run i) ∧ q2 (q11.run i) ≤ 1) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage Type ℕ) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q13
        (@Transfer.tr_std q11.stage Type ℝ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q57 := (fun (q16 : NSA.Obj.El q17) (q18 : Reidx q11.stage) (q19 : ShelfModel.Sample → ℕ → ℝ)
        (q20 : Rep q18.stage q16 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type ℕ) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q21 (@Transfer.tr_std q18.stage Type ℝ) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q17 _ q16 _ q19 q22 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ 0 _ (fun i => 0) q23 (@Transfer.tr_std q18.stage ℕ 0) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 (fixed ℕ) q4 q16 0) _ q24 :); have q26 := (Transfer.tr_eq _ _ (ieval q16 0) _ _ _ q25 (@Transfer.tr_std q18.stage ℝ 0) :); have q55 := (fun (q27 : NSA.Obj.El (fixed ℕ)) (q28 : Reidx q18.stage)
        (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage ℝ 0) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type ℕ) :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q32 (@Transfer.tr_std q28.stage Type ℝ) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ q16 _ (fun i => q19 (q28.run i)) q33
        (Rep.reidx q20 q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q27 _ q29 q34 q30 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q4 q16 q27) _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ieval q16 q27) _ (fun i => q19 (q28.run i) (q29 i)) q31 q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ieval q16 q27) _ (fun i => q19 (q28.run i) (q29 i)) (@Transfer.Prog.models_empty q28.stage) q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i =>
        1) q39 (@Transfer.tr_std q28.stage ℝ 1) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q42 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval q16 q27) x :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q11.run (q18.run (q28.run i)))) q39 (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q28) :); let q44 := (q27 + 1 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ q29
        (@Transfer.Prog.models_empty q28.stage) q30 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q45 (@Transfer.tr_std q28.stage ℕ 1) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q27 1) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q44 _ (fun i => q29 i + 1) q34 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
        (fixed ℕ) q4 q16 q44) _ q48 :); have q50 := (Transfer.tr_eq _ _ _ (ieval q16 q44) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q43) q49 :); have q51 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval q16 q44) 1 :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ q51 _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q28.stage) q49)
        (@Transfer.tr_std q28.stage ℝ 1)) :); have q53 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q43) q52 :); (Transfer.tr_and _ _ _ _ (Transfer.tr_and _ _ _ _ q38 q41) (Transfer.tr_or _ _ _ _ q50 q53) :) :);
        have q56 := (Transfer.tr_all _ _ (fun i => (0 ≤ ieval q16 i ∧ ieval q16 i ≤ 1) ∧ (ieval q16 i + x = ieval q16 (i + 1) ∨ ieval q16 i + x = ieval q16 (i + 1) + 1)) (fun i i_1 => (0 ≤ q19 i i_1 ∧ q19 i i_1 ≤ 1) ∧ (q19 i i_1 + q2
        (q11.run (q18.run i)) = q19 i (i_1 + 1) ∨ q19 i i_1 + q2 (q11.run (q18.run i)) = q19 i (i_1 + 1) + 1)) (@Transfer.tr_std q18.stage Type ℕ) q55 :); (Transfer.tr_and _ _ _ _ q26 q56 :) :); have q58 := (@Transfer.tr_ex q11.stage q17
        (fun i => ℕ → ℝ) (fun f => ieval f 0 = 0 ∧ ∀ (i : NSA.Obj.El (fixed ℕ)), (0 ≤ ieval f i ∧ ieval f i ≤ 1) ∧ (ieval f i + x = ieval f (i + 1) ∨ ieval f i + x = ieval f (i + 1) + 1)) (fun i f =>
        f 0 = 0 ∧ ∀ (i_1 : ℕ), (0 ≤ f i_1 ∧ f i_1 ≤ 1) ∧ (f i_1 + q2 (q11.run i) = f (i_1 + 1) ∨ f i_1 + q2 (q11.run i) = f (i_1 + 1) + 1)) q15 q57 :); have q60 := (Transfer.finish _ _ q58 (fun (q59 : ShelfModel.Sample) => q0 (q12 q59)) :);
        (Transfer.doneBase q11.stage _ q60 :) :); (Transfer.dischargeProof _ _ _ xs _ (Transfer.tr_and _ _ _ _ q7 q10) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q63 :)
      exact Transfer.doneClose _ _ q65); clear x pathAux xs; intro x xs)
  let f := Nat.rec (motive := fun _ => ℝ) 0
    (fun _ y => if y+x ≤ 1 then y+x else y+x-1)
  have e i : f (i+1) = if f i+x ≤ 1 then f i+x else f i+x-1 := rfl

  refine ⟨f,rfl,fun i => ⟨?_,?_⟩⟩
  · induction i with
    | zero => exact ⟨le_rfl,zero_le_one⟩
    | succ i ih => rw [e]; split <;> constructor <;> linarith
  · change f i + x = f (i+1) ∨ f i + x = f (i+1)+1
    rw [e]; split <;> simp

/-- Lag adds on rotation orbits, is bounded, hence zero for short sections. -/
lemma no_lag_tip (xs : Tip x) : m.lag U x = 0 := by
  have l0 : m.lag U 0 = 0 := by
    simpa using m.lag_integer U (k := 0) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := z.toParams
                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                         have q5 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                         have q7 := fun (q6 : ¬Tropic.Cmp q4 (Scale.v (Params.d q2)) (Tropic.Step.zero q4) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q6 rfl
                                                         have q8 := @And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 0) (Scale.Mod (Params.d q2) 0) (Tropic.Step.of_zero _ _ true q5) (Classical.byContradiction q7)
                                                         exact Classical.byContradiction (fun (q1 : ¬Params.Width q2 0) => q1 q8)))
  have l1 : m.lag U 1 = 0 := by
    simpa using m.lag_integer U (k := 1) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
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
                                                         have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1)
                                                           (Scale.Mod (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :);
                                                           (Tropic.Mag.finish _ _ q18 :)
                                                         exact Classical.byContradiction q19))
  obtain ⟨f,z0,orbit⟩ := pathAux xs
  have step i : m.lag U (f (i+1)) = m.lag U (f i) + m.lag U x := by
    rw [← h.lag_add (orbit i).1 xs]
    rcases (orbit i).2 with e|e
    · rw [e]
    · rw [e,h.lag_add (orbit _).1 (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                       let q4 := Tropic.Step.one q3
                                       let q5 := Tropic.Op.sub q3 q4 q4
                                       have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 0 q5 5 rfl rfl
                                       have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) 1 q4 5 rfl rfl
                                       have q8 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 (Tropic.Op.subRow q3 q4 q4)
                                       have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                       have q13 := fun (q11 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q11)
                                       have q18 := fun (q1 : ¬Tip 1) => have q16 := (fun (q10 : Tropic.Good q3 true true q5) => have q14 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 1) (Tropic.Good q3 true true q5)
                                         (Tropic.Op.leSub q3 q4 q4) q10 :); have q15 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) _ (Classical.byContradiction q13) q14 :); (q1 q15 :) :);
                                         (Tropic.Lin.finish q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q5) fun h => q4 }) true q5 true (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q9 0
                                            (@Tropic.checked q3 _ _ 5 rfl rfl) q16 :)
                                       exact Classical.byContradiction q18)),l1,add_zero]
  have mf i : z.G.Mod (f i) := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toSettings
                                   let q3 := q2.G
                                   let q4 := ieval f i
                                   have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                   let q8 := q2.bar
                                   let q9 := Tropic.Step.one q7
                                   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                   have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                   have q13 := @Iff.mp (q4 ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 q9)) (Tropic.Op.leSub q7 q4 q9) (And.right (And.left (orbit i)))
                                   have q14 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) 2 (Tropic.Op.sub q7 q4 q9) 7 rfl rfl
                                   have q15 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) 0 q9 7 rfl rfl
                                   have q23 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) 1 q4 7 rfl rfl
                                   have q25 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                   have q27 := fun (q1 : ¬Scale.Mod q3 q4) => have q20 := (fun (q18 : Tropic.Good q7 true true q4) => have q19 := (Tropic.Step.sign_zero q7 q4 (And.left (And.left (orbit i))) q18 :); (Tropic.Step.cmp_z q7
                                     (Scale.v q3) q4 q9 q1 q19 :) :); have q22 := (fun (q12 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q4 q9) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q13) :); have q17 := (Tropic.Lin.plus _ _ _ _ _
                                     (@Tropic.Lin.ofZero q7 _ _ q4 _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 2 _ 7 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 0 q9 7 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 1 q4 7 rfl rfl)
                                     (@Tropic.Op.subRow q7 q4 q9))) _ q16 :); (Tropic.Lin.finish q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) true q4 true
                                     (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q7 _ 1 q4 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q17 0
                                     (@Tropic.checked q7 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q15 (Classical.byContradiction q22) (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q9 q1) (Tropic.Mag.twoMark q7
                                     (Scale.v q3)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q23 q1 q11 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                   exact Classical.byContradiction q27)
  have lf : Legal (fun i => m.lag U (f i)) := by
    change Legal (fun i => (m.reach U (f i)).dim - z.G.res' (f i) (mf i) * U.dim)
    exact fun I =>
            plot_fun fun J r x a =>
              Plot.app
                (Plot.app (Scale.legal_sub J)
                  (Plot.app
                    (Plot.app (Sub.legal_dim J)
                      (Plot.app (Sheets.legal_V z.toSheets J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))
                    (Plot.app (Plot.app (legal_reach m J) (legal_auto U J))
                      (Plot.app (legal_ieval_const f J) ‹Plot x›))))
                (Plot.app
                  (Plot.app (Scale.legal_mul J)
                    (Plot.app (Plot.app (Scale.legal_res' J) (Plot.app (legal_ieval_const f J) ‹Plot x›))
                      (plot_proof fun i => mf (x i))))
                  (legal_auto (Sub.dim U) J))

  have t := slope_sandwich (a := 0) (b := 0) (c := U.dim) (d := U.dim)
    (x := m.lag U x) le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := fun (q1 : ¬Scale.Mod z.G (Scale.R.val (Sub.dim U))) => q1 (@Scale.R.mod _ _)
                                 exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           have q2 := fun (q1 : ¬Scale.Mod z.G (Scale.R.val (Sub.dim U))) => q1 (@Scale.R.mod _ _)
                                                                           exact Classical.byContradiction q2))
    (by rw [z0,l0])
    (fun i _ => by simpa using m.lag_tip U (orbit i).1)
    (fun i _ => by rw [step]; (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toSettings
                               let q3 := Scale.v q2.G
                               let q4 := Scale.R.val (lag m U (ieval f i) + lag m U x)
                               let q5 := q4 - q4
                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                               have q8 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => q5) fun h => Scale.R.val (lag m U (ieval f i)) + Scale.R.val (lag m U x) }) 0 q5 5 rfl rfl
                               have q9 := Tropic.spot_intro q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => q5) fun h => Scale.R.val (lag m U (ieval f i)) + Scale.R.val (lag m U x) }) 1 (Scale.R.val (lag m U (ieval f i)) + Scale.R.val
                                 (lag m U x)) 5 rfl rfl
                               have q10 := Tropic.Op.subRow q7 (Scale.R.val (lag m U (ieval f i)) + Scale.R.val (lag m U x)) (Scale.R.val (lag m U (ieval f i)) + Scale.R.val (lag m U x))
                               have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q9 q10)
                               let q13 := Tropic.Step.one q7
                               have q15 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                               let q16 := q2.bar
                               have q17 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q16 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                               have q18 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q16 q13 (And.left q15) (Tropic.Step.cmp_z _ _ _ _ q17)
                               have q20 := Tropic.checked q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => q5) fun h => Scale.R.val (lag m U (ieval f i)) + Scale.R.val (lag m U x) }) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 5 0))) 1))) 5 rfl rfl
                               have q22 := fun (q1 : ¬AlmostEq q3 q4 q4) => have q14 := (fun (q12 : ¬Tropic.Cmp q7 q3 q13 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q19 := (Tropic.Step.cmp_link _ _ _ _
                                 (Classical.byContradiction q14) q18 :); (Tropic.Lin.finish q7 ({ base := 5, env := Tropic.fork q7 0 (fun h => q5) fun h => Scale.R.val (lag m U (ieval f i)) + Scale.R.val (lag m U x) }) false q5 true
                                                                            (Tropic.Pack.spot (Nat.pow 5 0)) q8 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) (Tropic.Lin.ofZero _ _ false q5 _ q11) 0 q20 q19 :)
                               exact Classical.byContradiction q22)) lf
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val (lag m U x)
   let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q2.G 0) q6
   let q8 := max q7 0
   let q9 := Tropic.Op.sub q5 q8 q7
   let q10 := @max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val q2.G 0)) 0
   let q11 := Tropic.Step.zero q5
   let q12 := Tropic.Step.one q5
   let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val q2.G 0)
   let q14 := Tropic.Op.sub q5 q8 q11
   let q15 : (Tropic.Basis q5) := { base := nat_lit 21, env := Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q10) fun (h : ℕ) => q12) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q13)
                                      (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q6) fun (h : ℕ) => q9))) (Tropic.fork q5 (nat_lit 6) (Tropic.fork q5 (nat_lit 5) (fun (h : ℕ) => q11) fun (h : ℕ) => q7) (Tropic.fork q5 (nat_lit 7) (fun
     (h : ℕ) => q8) (Tropic.fork q5 (nat_lit 8) (fun (h : ℕ) => q14) fun (h : ℕ) => Tropic.Op.sub q5 q10 q13))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 8 q14 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q8 21 rfl rfl) (Tropic.Op.subRow q5 q8 q11)
   have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 21 rfl rfl) q13 _ (@Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) q10 _ (@Tropic.spot_intro q5 q15 0 q10 21 rfl rfl)
     (@Tropic.Op.subRow q5 q10 q13))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q9 _ (@Tropic.spot_intro q5 _ 4 q9 21 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 6 q7 21 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 7 q8 21 rfl rfl)
     (@Tropic.Op.subRow q5 q8 q7))) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 21 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 3 q6 21 rfl rfl)
     (@Tropic.Op.subRow q5 q6 _)) _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 6 q7 21 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 3 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ q6))) _ q18
   have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q11)
   have q21 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q15 5 q11 21 rfl rfl) q20
   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q21
   let q24 := Tropic.Step.two q5
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 6 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q11 21 rfl rfl) (Tropic.Op.subRow q5 q11 q6)
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q9 _ (@Tropic.spot_intro q5 q15 4 q9 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q15 6 q7 21 rfl rfl) q8 _
     (Tropic.spot_intro q5 q15 7 q8 21 rfl rfl) (@Tropic.Op.subRow q5 q8 q7)))
   have q27 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q5 q15 5 q11 21 rfl rfl) rfl
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q26) (Tropic.Pack.spot (Nat.pow 21 5)) q27
   let q33 := Scale.v q2.G
   have q36 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   let q37 := q2.bar
   have q38 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q37 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q39 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q37 q12 (And.left q36) (Tropic.Step.cmp_z _ _ _ _ q38)
   have q43 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _ (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 5 q11 21 rfl rfl) q6 _
     (Tropic.spot_intro q5 q15 3 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 q11)))
   have q44 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q5 q15 5 q11 21 rfl rfl) rfl
   have q63 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q15 9 _ 21 rfl rfl) (Tropic.Op.maxX q5 q13 q11)
   have q73 := @Iff.mp _ (¬Tropic.Cmp q5 q33 q12 q10) (@Iff.refl _) (@And.right _ _ t)
   have q75 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) 21 rfl rfl
   have q77 := fun (q1 : ¬lag m U x = 0) => have q31 := (fun (q30 : Tropic.Good q5 false false q6) => q1 (@Iff.mpr _ _ (@RTrop.eq _ _ _) q30) :); have q35 := (fun (q32 : ¬Tropic.Cmp q5 q33 q12 q13) => @Iff.mp _ (¬¬Grow q33 1 q13)
     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _) (@Iff.mpr _ _ (@Iff.refl _) q31)) (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) (Classical.byContradiction q35) q39 (Tropic.Mag.rootMark q5 q33) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q39 :); have q49 := (fun
     (q42 : ¬Tropic.Cmp q5 q24 q13 q6) => have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 3 q6 21 rfl rfl) q42 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q44 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3))) q45 :); (Tropic.Lin.finish q5 q15 false q13 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))
     (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q47 :) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q13 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q6 21 rfl rfl)
     (Classical.byContradiction q49) q47 (Tropic.Mag.twoMark q5 q33) :); have q53 := (fun (q29 : Tropic.Cmp q5 q24 q6 q8) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q6 21 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 7 q8 21 rfl rfl) q29 q31 (Tropic.Mag.twoMark q5 q33) :); have q51 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q41 _ q50) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 7 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ t)) (Tropic.Step.cmp_link _ _ _ _ q29 q31) _ q51 (@Tropic.checked q5 q15 _ 21 rfl rfl) :);
     (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 7 q8 21 rfl rfl) q53 :); have q58 := (fun (q23 : ¬Tropic.Cmp q5 q24 q6 q9) =>
     have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 4 q9 21 rfl rfl) q23 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q54 (Tropic.Pack.spot
     (Nat.pow 21 4)) q55 :); (Tropic.Lin.finish q5 q15 false q6 false (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q5 q15 3 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot
     (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.spot (Nat.pow 21 4))))
     (Tropic.Lin.plus _ _ _ _ _ q28 _ q56) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q31 :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q31 :); have q60 := (Tropic.Step.of_zero _ q14 true
     (Tropic.Op.maxComp q5 q7 q11 q59) :); have q61 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q15 8 q14 21 rfl rfl) q60 :); have q69 := (fun (q66 : Tropic.Good q5 true true q9) => have q67 := (Tropic.Step.sign_zero _ q9
     (Tropic.Op.maxX q5 q7 q11) q66 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q31 q67 :) :); have q71 := (fun (q3 : ¬Tropic.Promo q5 true q9 q10) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 0 q10 21 rfl rfl) q3 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q62 (Tropic.Pack.spot (Nat.pow 21 9)) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q61 _ q64 :); (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 21 4)) (@Tropic.spot_intro q5 _ 4 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot
     (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q22 _ q65) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q74 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q15 q33 _ q40 _ (@Tropic.Mag.weak q5 q15 q33 q24 q6 _ (Tropic.spot_intro q5 q15 3 q6 21 rfl rfl) q9 _ (Tropic.spot_intro q5 q15 4 q9 21 rfl rfl) (Classical.byContradiction q58) q31 (Tropic.Mag.twoMark q5 q33))) _
     (@Tropic.Mag.plus q5 q15 q33 _ q50 _ (@Tropic.Mag.weak q5 q15 q33 q24 q9 _ (Tropic.spot_intro q5 q15 4 q9 21 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 0 q10 21 rfl rfl) q72 q59 (Tropic.Mag.twoMark q5 q33))) :);
     have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q12 21 rfl rfl) q73 (Tropic.Step.cmp_link _ q24 _ _ q72 q59) _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
   exact Classical.byContradiction q77)

lemma no_lag (hx : z.Width x) : m.lag U x = 0 := by
  obtain ⟨k,lo,hi⟩ : ∃ k : ℕˢ, (k:ℝˢ) ≤ x ∧ x ≤ ((k+1:ℕˢ):ℝˢ) := by
    have p := hx.1
    (suffices q0 : ∀ {x : ℝ}, 0 ≤ x → ∃ k, Nat.cast k ≤ x ∧ x ≤ Nat.cast (k + 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q32 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q30 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q29 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q25 := (fun (q9 : NSA.Obj.El (fixed ℕ)) (q10 : Reidx q7.stage) (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) =>
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ q11 (@Transfer.Prog.models_empty q10.stage) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q9) _ (fun i => Nat.cast (q11 i)) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _
          (fun i => q2 (q7.run (q10.run i))) q15 (Rep.reidx (Rep.reidx q3 q7) q10) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _
          (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13
          (@Transfer.tr_std q10.stage ℕ 1) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q9 1) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 + 1) _ (fun i => q11 i + 1)
          (@Transfer.Prog.models_empty q10.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (q9 + 1)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
          (q9 + 1)) _ (fun i => Nat.cast (q11 i + 1)) q18 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); (Transfer.tr_and _ _ _ _ q17 q24 :) :); have q26 := (@Transfer.tr_ex q7.stage (fixed ℕ) (fun i =>
          ℕ) (fun k => hnatCast k ≤ x ∧ x ≤ hnatCast (k + 1)) (fun i k => Nat.cast k ≤ q2 (q7.run i) ∧ q2 (q7.run i) ≤ Nat.cast (k + 1)) (@Transfer.tr_std q7.stage Type ℕ) q25 :); have q28 := (Transfer.finish _ _ q26 (fun
          (q27 : ShelfModel.Sample) => q0 (q8 q27)) :); (Transfer.doneBase q7.stage _ q28 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :)
        exact Transfer.doneClose _ _ q32); clear x no_lag hx p; intro x p); push_cast
    exact ⟨_,Nat.floor_le p,(Nat.lt_floor_add_one _).le⟩
  push_cast at hi
  have wk : z.Width k := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             let q8 := q2.toSettings
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast k) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5
                               (hnatCast k) x) }) 2 x 7 rfl rfl
                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast k) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 (hnatCast k) x) }) 3
                               (Tropic.Op.sub q5 (hnatCast k) x) 7 rfl rfl
                             have q14 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hnatCast k) x)) (Tropic.Op.leSub q5 (hnatCast k) x) lo
                             have q15 := Tropic.Lin.ofGood _ _ _ (hnatCast k) _ _ _ q13 q14
                             have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast k) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5
                               (hnatCast k) x) }) 0 q6 7 rfl rfl
                             have q28 := fun (q1 : ¬Params.Width q2 (hnatCast k)) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) (hnatCast k) q6) => q1 (@And.intro _ _ (@trop_hnatCast k) q3) :); have q20 := (fun
                               (q18 : Tropic.Good q5 true true (hnatCast k)) => have q19 := (Tropic.Step.sign_zero q5 (hnatCast k) (trop_hnatCast k) q18 :); (Tropic.Step.cmp_z _ _ _ _ q7 q19 :) :); have q22 := (fun (q11 : ¬Tropic.Cmp q5
                               (Tropic.Step.two q5) (hnatCast k) x) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 7 3))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) x _
                               (@Tropic.spot_intro q5 _ 2 x 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (@Tropic.Op.subRow q5 _ x))) _ q16 :); (Tropic.Lin.finish q5
                               ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast k) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 (hnatCast k) x) }) true (hnatCast k) true (Tropic.Pack.spot
                               (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0
                               (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (@Tropic.Step.cmp_z q5 _ _ q6 q7) :);
                               have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q24 (And.right hx) q23 (Tropic.Mag.rootMark q5 (Scale.v (Params.d q2))) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q5 _ _ _ _ _
                               (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) x _ q12 (Classical.byContradiction q22) (@Tropic.Step.cmp_z q5 _ _ q6 q7) (@Tropic.Mag.twoMark q5 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q7 q10 _ q26 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :)
                             exact Classical.byContradiction q28)
  have a := h.lag_super wk (y := x-k) (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := z.toParams
                                           let q3 := x - hnatCast k
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Tropic.Step.one q6
                                           let q9 := Tropic.Op.sub q6 (hnatCast k) x
                                           let q10 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => x) (Tropic.fork q6 3 (fun h => hnatCast k) fun h =>
                                             q9)) }
                                           have q11 := Tropic.spot_intro q6 q10 3 (hnatCast k) 9 rfl rfl
                                           have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 9 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q6 q10 2 x 9 rfl rfl) (Tropic.Op.subRow q6 x (hnatCast k))
                                           have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 4 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 x 9 rfl rfl) _ _ q11 (Tropic.Op.subRow q6 (hnatCast k) x)
                                           have q14 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                           have q15 := @Iff.mp _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 (hnatCast k) x) lo
                                           have q16 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q10 4 q9 9 rfl rfl) q15
                                           have q17 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q16
                                           have q19 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q10 true q3 false (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 4)))) q17 0 (@Tropic.checked q6 q10 _ 9 rfl rfl) q8
                                           let q22 := Tropic.Step.two q6
                                           let q23 := q2.toSettings
                                           let q24 := Scale.v q23.G
                                           have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q24 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                           have q26 := Tropic.Step.cmp_link q6 (Scale.v q23.sharp) q24 q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q25)
                                           have q29 := Tropic.Lin.ofGood _ _ true q3 false _ _ q11 (trop_hnatCast k)
                                           have q41 := fun (q1 : ¬Params.Width q2 q3) => have q21 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q20 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                             (Classical.byContradiction q19) q4 :); (q1 q20 :) :); have q34 := (fun (q32 : Tropic.Good q6 true true q3) => have q33 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q19) q32 :);
                                             (Tropic.Step.cmp_z _ _ _ _ q21 q33 :) :); have q36 := (fun (q27 : ¬Tropic.Cmp q6 q22 q3 x) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 2 x 9 rfl rfl) q27 :);
                                             have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q28 (Tropic.Pack.spot (Nat.pow 9 3)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
                                             (@Tropic.Lin.ofZero q6 q10 _ q3 _ (@Tropic.Lin.rzNeg q6 q10 _ q12)) _ q30 :); (Tropic.Lin.finish q6 q10 true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q10 1 q3 9 rfl rfl)
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.spot (Nat.pow 9 3)))) q31 0 (@Tropic.checked q6 q10 _ 9 rfl rfl) q34 :) :);
                                             have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (@Tropic.Step.cmp_z q6 _ q3 q7 q21) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q6 q10 2 x 9 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q7 9 rfl rfl) (@And.right _ _ hx) q37 (@Tropic.Mag.rootMark q6 _) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _
                                             (@Tropic.Mag.weak q6 q10 _ q22 q3 _ (Tropic.spot_intro q6 q10 1 q3 9 rfl rfl) x _ (Tropic.spot_intro q6 q10 2 x 9 rfl rfl) (Classical.byContradiction q36) (@Tropic.Step.cmp_z q6 _ q3 q7 q21)
                                             (@Tropic.Mag.twoMark q6 _)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 9 rfl rfl) q21 q26 _ q39
                                             (@Tropic.checked q6 q10 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :)
                                           exact Classical.byContradiction q41))
  rw [m.lag_integer U wk,h.no_lag_tip (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := x - hnatCast k
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Tropic.Step.one q4
                                           let q6 := Tropic.Op.sub q4 q2 q5
                                           let q7 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => hnatCast k) (Tropic.fork q4 2 (fun h => x) fun h => Tropic.Op.sub q4
                                                                             (hnatCast k) x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q6) fun h => q5) (Tropic.fork q4 6 (fun h => hnatCast k + 1) fun h => Tropic.Op.sub q4 x
                                             (hnatCast k + 1))) }
                                           have q8 := Tropic.spot_intro q4 q7 1 (hnatCast k) 15 rfl rfl
                                           have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 q2 15 rfl rfl) _ _ q8 _ _ (Tropic.spot_intro q4 q7 2 x 15 rfl rfl) (Tropic.Op.subRow q4 x (hnatCast k))
                                           have q10 := Tropic.spot_intro q4 q7 3 (Tropic.Op.sub q4 (hnatCast k) x) 15 rfl rfl
                                           have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q7 2 x 15 rfl rfl) _ _ q8 (Tropic.Op.subRow q4 (hnatCast k) x)
                                           have q12 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q11)
                                           have q13 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hnatCast k) x)) (Tropic.Op.leSub q4 (hnatCast k) x) lo
                                           have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q13)
                                           have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ q9) _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 4 q6 15 rfl rfl) q5 _
                                             (@Tropic.spot_intro q4 q7 5 q5 15 rfl rfl) q2 _ (Tropic.spot_intro q4 q7 0 q2 15 rfl rfl) (@Tropic.Op.subRow q4 q2 q5)))
                                           have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q4 q7 _ (@Tropic.Lin.radd q4 q7 _ _ q8 q5 _ (@Tropic.spot_intro q4 q7 5 q5 15 rfl rfl) _ _
                                             (@Tropic.spot_intro q4 q7 6 _ 15 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 6 _ 15 rfl rfl) x _
                                             (Tropic.spot_intro q4 q7 2 x 15 rfl rfl) (@Tropic.Op.subRow q4 x _)))
                                           have q19 := Tropic.spot_intro q4 q7 7 (Tropic.Op.sub q4 x (hnatCast k + 1)) 15 rfl rfl
                                           have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x (hnatCast k + 1))) (Tropic.Op.leSub q4 x (hnatCast k + 1)) hi
                                           have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q20)
                                           have q23 := fun (q16 : ¬Tropic.Good q4 true true q6) => Tropic.Lin.finish q4 q7 true q6 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q7 4 q6 15 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 15 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) q21 0 (@Tropic.checked q4 q7 _ 15 rfl rfl) q16
                                           have q24 := @Iff.mpr (q2 ≤ 1) (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 q2 q5) (Classical.byContradiction q23)
                                           have q26 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1))) 15 rfl rfl
                                           have q28 := fun (q1 : ¬Tip q2) => have q25 := (fun (q15 : Tropic.Good q4 true false q2) => q1 (@And.intro (0 ≤ q2) _ q15 q24) :);
                                             (Tropic.Lin.finish q4 q7 true q2 false (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q7 0 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) q14 0 q26 q25 :)
                                           exact Classical.byContradiction q28)),add_zero,
    show (k:ℝˢ) + (x-k) = x by ring] at a
  have b := h.lag_super hx (y := k+1-x) (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toParams
                                             let q3 := hnatCast k + 1 - x
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 := Tropic.Step.one q6
                                             let q9 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast k)) (Tropic.fork q6 3 (fun h => x)
                                               (Tropic.fork q6 4 (fun h => hnatCast k + 1) fun h => Tropic.Op.sub q6 x (hnatCast k + 1))) }
                                             have q10 := Tropic.spot_intro q6 q9 4 (hnatCast k + 1) 11 rfl rfl
                                             have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 3 x 11 rfl rfl) _ _ q10 (Tropic.Op.subRow q6 (hnatCast k + 1) x)
                                             have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q9 5 _ 11 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q6 q9 3 x 11 rfl rfl) (Tropic.Op.subRow q6 x (hnatCast k + 1))
                                             have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                             have q14 := Tropic.spot_intro q6 q9 5 (Tropic.Op.sub q6 x (hnatCast k + 1)) 11 rfl rfl
                                             have q15 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 x (hnatCast k + 1))) (Tropic.Op.leSub q6 x (hnatCast k + 1)) hi
                                             have q16 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q14 q15)
                                             have q18 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q9 true q3 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 11 5)))) q16 0 (@Tropic.checked q6 q9 _ 11 rfl rfl) q8
                                             let q21 := Tropic.Step.two q6
                                             let q22 := q2.toSettings
                                             have q23 := @Iff.mp _ (¬Tropic.Cmp q6 q21 (Scale.v q22.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                             have q24 := Tropic.Step.cmp_link q6 (Scale.v q22.sharp) (Scale.v q22.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                             have q25 := Tropic.spot_intro q6 q9 2 (hnatCast k) 11 rfl rfl
                                             have q32 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q9 3 x 11 rfl rfl) (@And.left _ _ hx)
                                             have q43 := fun (q1 : ¬Params.Width q2 q3) => have q20 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q19 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                               (Classical.byContradiction q18) q4 :); (q1 q19 :) :); have q29 := (fun (q27 : Tropic.Cmp q6 q21 q3 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q9 _ _ q7 _
                                               (Tropic.spot_intro q6 q9 0 q7 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) q20 q24 _ (@Tropic.Mag.weak q6 q9 _ q21 q3 _ (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) q7 _
                                               (Tropic.spot_intro q6 q9 0 q7 11 rfl rfl) q27 (@Tropic.Step.cmp_z q6 _ q3 q7 q20) (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 q9 _ 11 rfl rfl)) :);
                                               have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q9 0 q7 11 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q9 _ q3 _
                                               (@Tropic.Lin.rzPlus q6 q9 _ (@Tropic.Lin.radd q6 q9 _ _ q25 q7 _ (Tropic.spot_intro q6 q9 0 q7 11 rfl rfl) _ _ q10 rfl) _ (@Tropic.Lin.rzNeg q6 q9 _ q11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 0))) q30 :); have q36 := (fun (q34 : Tropic.Good q6 true true q3) => have q35 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q18) q34 :);
                                               (Tropic.Step.cmp_z _ _ _ _ q20 q35 :) :); have q38 := (fun (q26 : ¬Tropic.Cmp q6 q21 q3 (hnatCast k)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q26) (Tropic.Pack.spot (Nat.pow 11 3)) q32 :); (Tropic.Lin.finish q6 q9 true q3 true (Tropic.Pack.spot (Nat.pow 11 1))
                                               (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                               (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                               (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q33) 0 (@Tropic.checked q6 q9 _ 11 rfl rfl) q36 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q38) (@Tropic.Step.cmp_z q6 _ q3 q7 q20) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q9 0 q7 11 rfl rfl) (@And.right _ _ wk) q39
                                               (@Tropic.Mag.rootMark q6 _) :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.weak q6 q9 _ q21 q3 _ (Tropic.spot_intro q6 q9 1 q3 11 rfl rfl) _ _ q25 (Classical.byContradiction q38)
                                               (@Tropic.Step.cmp_z q6 _ q3 q7 q20) (@Tropic.Mag.twoMark q6 _)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                               (@Tropic.spot_intro _ _ 1 q3 11 rfl rfl) q20 q24 _ q41 (@Tropic.checked q6 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
                                             exact Classical.byContradiction q43))
  rw [h.no_lag_tip (x := k+1-x) (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := hnatCast k + 1 - x
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q5 := Tropic.Step.one q4
                                     let q6 := Tropic.Op.sub q4 q2 q5
                                     let q7 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => x) (Tropic.fork q4 2 (fun h => hnatCast k + 1) fun h => Tropic.Op.sub q4 x
                                                                       (hnatCast k + 1))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => hnatCast k) fun h => q5) (Tropic.fork q4 6 (fun h => q6) fun h => Tropic.Op.sub q4 (hnatCast k) x)) }
                                     have q8 := Tropic.spot_intro q4 q7 2 (hnatCast k + 1) 15 rfl rfl
                                     have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q7 1 x 15 rfl rfl) _ _ q8 (Tropic.Op.subRow q4 (hnatCast k + 1) x)
                                     have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q7 3 _ 15 rfl rfl) _ _ q8 _ _ (Tropic.spot_intro q4 q7 1 x 15 rfl rfl) (Tropic.Op.subRow q4 x (hnatCast k + 1))
                                     have q11 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                     have q12 := Tropic.spot_intro q4 q7 3 (Tropic.Op.sub q4 x (hnatCast k + 1)) 15 rfl rfl
                                     have q13 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x (hnatCast k + 1))) (Tropic.Op.leSub q4 x (hnatCast k + 1)) hi
                                     have q14 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q13)
                                     have q17 := Tropic.spot_intro q4 q7 7 (Tropic.Op.sub q4 (hnatCast k) x) 15 rfl rfl
                                     have q18 := Tropic.spot_intro q4 q7 4 (hnatCast k) 15 rfl rfl
                                     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q4 q7 1 x 15 rfl rfl) _ _ q18 (Tropic.Op.subRow q4 (hnatCast k) x)
                                     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 6 q6 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 q7 5 q5 15 rfl rfl) q2 _
                                       (Tropic.spot_intro q4 q7 0 q2 15 rfl rfl) (@Tropic.Op.subRow q4 q2 q5))) _ q19
                                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q7 _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 4 _ 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 q7 5 q5 15 rfl rfl) _ _ q8 rfl) _
                                       (@Tropic.Lin.rzNeg q4 q7 _ q9)) _ q20
                                     have q22 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hnatCast k) x)) (Tropic.Op.leSub q4 (hnatCast k) x) lo
                                     have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 q22)
                                     have q25 := fun (q16 : ¬Tropic.Good q4 true true q6) => Tropic.Lin.finish q4 q7 true q6 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q7 6 q6 15 rfl rfl) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 15 7)))) q23 0 (@Tropic.checked q4 q7 _ 15 rfl rfl) q16
                                     have q26 := @Iff.mpr (q2 ≤ 1) (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 q2 q5) (Classical.byContradiction q25)
                                     have q28 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1))) 15 rfl rfl
                                     have q30 := fun (q1 : ¬Tip q2) => have q27 := (fun (q15 : Tropic.Good q4 true false q2) => q1 (@And.intro (0 ≤ q2) _ q15 q26) :);
                                       (Tropic.Lin.finish q4 q7 true q2 false (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q7 0 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                          (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) q14 0 q28 q27 :)
                                     exact Classical.byContradiction q30)),add_zero,
    show x + (k+1-x) = ((k+1:ℕˢ):ℝˢ) by push_cast; ring,
    m.lag_integer U (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toParams
                                    let q3 : (Hy ℝ) := hnatCast k + 1
                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                    let q7 := Tropic.Step.one q6
                                    have q10 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast k) }) 2 (hnatCast k) 7 rfl rfl
                                    have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast k) }) 0 q7 7 rfl rfl
                                    have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast k) }) 1 q3 7 rfl rfl
                                    have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                                    have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                    have q15 := Tropic.Lin.ofGood _ _ true q7 false _ _ q10 (trop_hnatCast k)
                                    have q18 := fun (q9 : ¬Tropic.Promo q6 true q7 q3) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q16) 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                                        (Tropic.Step.pos_one q6) :)
                                    have q20 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.sign_cover _ _ q8)
                                    let q23 := Tropic.Step.two q6
                                    let q24 := q2.toSettings
                                    have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q23 (Scale.v q24.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                    have q26 := Tropic.Step.cmp_link q6 (Scale.v q24.sharp) (Scale.v q24.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q25)
                                    have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
                                    have q31 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast k) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                    have q36 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q18)
                                    have q43 := fun (q1 : ¬Params.Width q2 q3) => have q22 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q21 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                      (Classical.byContradiction q20) q4 :); (q1 q21 :) :); have q33 := (fun (q28 : Tropic.Cmp q6 q23 q3 q7) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 q28
                                      (Tropic.Step.cmp_link _ q23 _ _ q29 q26) (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2))) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q22 q26 _ q30 q31 :);
                                      (Tropic.Mag.finish _ _ q32 :) :); have q38 := (fun (q27 : ¬Tropic.Cmp q6 q23 q3 (hnatCast k)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q27) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q6 _ _ q3 _ q13) _ q34 :); (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast k) }) true q3 true
                                      (Tropic.Pack.spot (Nat.pow 7 1)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q35 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q36 :) :);
                                      have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_link _ q23 _ _ q29 q26) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (@And.right _ _ wk) q39
                                      (@Tropic.Mag.rootMark q6 _) :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.weak q6 _ _ q23 q3 _ q12 _ _ q10 (Classical.byContradiction q38) (Tropic.Step.cmp_link _ q23 _ _ q29 q26)
                                      (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2)))) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) q22 q26 _ q41
                                      (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
                                    exact Classical.byContradiction q43))] at b
  exact le_antisymm b a

/-- Exact linearity at all widths. -/
lemma length (hx : z.Width x) : (m.reach U x).dim = z.G.res x * U.dim :=
  sub_eq_zero.mp (h.no_lag hx)

/-- Width split of cuts. -/
lemma splice (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (e : x + y =ₐ[z.sharp.v] w) :
    (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y)) = m.reach U w := by
  apply Sub.eq_of_le_of_dim_ge (h.linkUp hx hy hw e)
  have eq : z.G.res w = z.G.res x + z.G.res y := by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := z.toSettings
                                                     let q3 := q2.G
                                                     let q4 := Scale.res q3 w
                                                     let q5 := Scale.res q3 x
                                                     let q6 := Scale.res q3 y
                                                     let q7 := q5 + q6
                                                     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                     let q11 := Scale.v q3
                                                     let q12 := Tropic.Step.one q10
                                                     let q13 := q2.bar
                                                     have q14 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q13 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     let q15 := Scale.v q2.r
                                                     have q16 := Tropic.Step.cmp_link q10 q15 q13 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                     let q17 := Scale.v q2.h
                                                     let q18 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q15) q17) q11
                                                     have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q18)
                                                     have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                                     let q21 := Scale.R.val q6
                                                     let q22 := y - q21
                                                     let q23 := Scale.R.val q4
                                                     let q24 := Scale.R.val q5
                                                     let q25 := q24 + q21
                                                     let q26 := Tropic.Op.sub q10 q23 q25
                                                     let q27 := Tropic.Step.cost q10 q11
                                                     let q28 := w - q23
                                                     let q29 := x - q24
                                                     let q30 : (Tropic.Basis q10) := { base := 27, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q22) fun h => q12) (Tropic.fork q10 2 (fun h =>
                                                                                         q26) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q17) fun h => Tropic.Step.cost q10 q17) (Tropic.fork q10 6 (fun h => q11)
                                                                                         (Tropic.fork q10 7 (fun h => q27) fun h => y)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q24) fun h => q21)
                                                       (Tropic.fork q10 11 (fun h => q25) (Tropic.fork q10 12 (fun h => q23) fun h => x))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => x + y) fun h => x + y - w) (Tropic.fork q10 16
                                                       (fun h => w) (Tropic.fork q10 17 (fun h => q28) fun h => q29)))) }
                                                     have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 3 q13 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) (And.right (Settings.on_r q2))
                                                       (Tropic.Step.cmp_z _ _ _ _ q14) q20
                                                     have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                       (@Params.gaps_d _))) q16 _ q31 (@Tropic.checked q10 q30 _ 27 rfl rfl)
                                                     have q33 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q10 q15 q17 q12) (@Iff.refl _) (And.left (And.right q33))
                                                     have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl)
                                                     have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q35) _ (@Tropic.Mag.plus q10 q30 q18 _ (@Tropic.Mag.marked q10 q30 q18 q17 _ (@Tropic.spot_intro q10 q30 5 _ 27 rfl rfl)
                                                       (@Tropic.Mag.rightMark q10 q18 _ q17 q19)) _ (@Tropic.Mag.weak q10 q30 q18 _ q17 _ (Tropic.spot_intro q10 q30 4 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q30 5 _ 27 rfl rfl)
                                                       (@Tropic.Step.cost_lb q10 q17) (@Tropic.Step.cmp_z q10 q15 q17 q12 q34) (@Tropic.Mag.twoMark q10 q18)))
                                                     have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 4 q17 27 rfl rfl) q34 q16 _ q36
                                                       (@Tropic.checked q10 q30 _ 27 rfl rfl)
                                                     have q38 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) (@Tropic.Mag.rightMark q10 q18 _ q11 (Tropic.Mag.rootMark q10 q18))
                                                     have q39 := @Iff.mp _ (¬Tropic.Cmp q10 q17 q11 q12) (@Iff.refl _) (@And.right _ _ (And.right q33))
                                                     let q40 := Tropic.Step.two q10
                                                     have q41 := Tropic.Mag.weak q10 q30 q18 q40 q11 (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q10 q30 6 q11 27 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 27 7))
                                                       (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q10 q18)
                                                     have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q35) _ (Tropic.Mag.plus _ _ _ _ q38 _ q41)
                                                     have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 6 q11 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                       (And.right q33))) q16 _ q42 (@Tropic.checked q10 q30 _ 27 rfl rfl)
                                                     have q44 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q37) q43
                                                     have q46 := fun (q8 : ¬Tropic.Cmp q10 q11 y q12) => have q45 := (Tropic.Mag.joinOut _ _ _ _ q44 (@Tropic.Mag.forceOut q10 q30 q18 q11 q12 _
                                                       (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) y _ (@Tropic.spot_intro q10 q30 8 y 27 rfl rfl) q8 q16 _ (@Tropic.Mag.weak q10 q30 q18 _ y _
                                                       (@Tropic.spot_intro q10 q30 8 y 27 rfl rfl) q12 _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) (@And.right _ _ hy) (@Tropic.Step.cmp_z q10 q11 y q12 q8)
                                                       (@Tropic.Mag.leftMark q10 q18 _ q15 (Tropic.Mag.leftMark _ _ _ _ q19))) (@Tropic.checked q10 q30 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q45 :)
                                                     have q47 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) (Classical.byContradiction q46)
                                                     have q48 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q22) (@Iff.refl _) q47
                                                     have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q30 9 q24 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 10 q21 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 11 q25 27 rfl rfl) rfl
                                                     have q51 := Tropic.Lin.radd q10 q30 q26 (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) q25 (Tropic.Pack.spot (Nat.pow 27 11))
                                                       (Tropic.spot_intro q10 q30 11 q25 27 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q10 q30 12 q23 27 rfl rfl) (Tropic.Op.subRow q10 q23 q25)
                                                     have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q30 13 x 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 8 y 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 14 (x + y) 27 rfl rfl)
                                                       (@Eq.refl (Hy ℝ) (x + y))
                                                     have q53 := Tropic.Lin.rzNeg q10 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 27 14)))) q52
                                                     have q54 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q53)
                                                     have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q30 _ (@Tropic.Lin.radd q10 q30 q29 _ (@Tropic.spot_intro q10 q30 18 q29 27 rfl rfl) q24 _
                                                       (Tropic.spot_intro q10 q30 9 q24 27 rfl rfl) x _ (Tropic.spot_intro q10 q30 13 x 27 rfl rfl) (@Tropic.Op.subRow q10 x q24))) _ (@Tropic.Lin.rzNeg q10 q30 _
                                                       (@Tropic.Lin.radd q10 q30 q22 _ (@Tropic.spot_intro q10 q30 0 q22 27 rfl rfl) q21 _ (Tropic.spot_intro q10 q30 10 q21 27 rfl rfl) y _ (Tropic.spot_intro q10 q30 8 y 27 rfl rfl)
                                                       (@Tropic.Op.subRow q10 y q21)))
                                                     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q30 _ (@Tropic.Lin.radd q10 q30 _ _ (@Tropic.spot_intro q10 q30 15 _ 27 rfl rfl) w _
                                                       (@Tropic.spot_intro q10 q30 16 w 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 14 (x + y) 27 rfl rfl) (@Tropic.Op.subRow q10 _ w)) _ (@Tropic.Lin.radd q10 q30 q28 _
                                                       (@Tropic.spot_intro q10 q30 17 q28 27 rfl rfl) q23 _ (Tropic.spot_intro q10 q30 12 q23 27 rfl rfl) w _ (@Tropic.spot_intro q10 q30 16 w 27 rfl rfl) (@Tropic.Op.subRow q10 w q23))) _ q55
                                                     have q57 := Tropic.Lin.ofZero _ _ false q26 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q56)
                                                     have q58 := Tropic.spot_intro q10 q30 15 (x + y - w) 27 rfl rfl
                                                     let q65 := Scale.R.val q7
                                                     have q73 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q10 q30 6 q11 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) (Tropic.Step.cost_lb q10 q11)
                                                       (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q10 q40)
                                                     have q75 := @Iff.mp _ (¬Tropic.Cmp q10 q40 q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                     have q76 := Tropic.checked q10 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 27 6))))))) 27 rfl rfl
                                                     have q78 := fun (q70 : Tropic.Cmp q10 q40 q27 q12) => have q71 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) _ (@Tropic.Mag.plus q10 q30 q40 _
                                                       (@Tropic.Mag.ofUnit q10 q30 q40 _ (@Tropic.Mag.negUnit q10 q30 _ q35)) _ (@Tropic.Mag.weak q10 q30 q40 q40 q27 _ (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) q12 _
                                                       (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) q70 (@Tropic.Step.cmp_link q10 q40 q11 q27 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q39)) (@Tropic.Mag.rootMark q10 q40)))
                                                       (@Tropic.checked q10 q30 _ 27 rfl rfl) :); have q72 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) q71 :); have q74 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.ofUnit _ _ q40 _ q35) _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) _ _
                                                       (Tropic.spot_intro q10 q30 6 q11 27 rfl rfl) q75 q16 _ q74 q76 :); (Tropic.Mag.finish _ _ q77 :)
                                                     have q79 := Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q39)
                                                     have q80 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 6 q11 27 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q79
                                                       (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))
                                                     have q81 := Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q10 q30 _ _ q11 _ (Tropic.spot_intro q10 q30 6 q11 27 rfl rfl) q12 _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl)
                                                       (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.rootMark q10 _))
                                                     have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q30 _ _ (@Tropic.Mag.negUnit q10 q30 _ q35)) _ q81
                                                     have q83 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q30 7 q27 27 rfl rfl) _ q82 (@Tropic.checked q10 q30 _ 27 rfl rfl)
                                                     have q93 := fun (q91 : ¬Tropic.Cmp q10 q11 w q12) => have q92 := (Tropic.Mag.joinOut _ _ _ _ q44 (@Tropic.Mag.forceOut q10 q30 q18 q11 q12 _
                                                       (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) w _ (@Tropic.spot_intro q10 q30 16 w 27 rfl rfl) q91 q16 _ (@Tropic.Mag.weak q10 q30 q18 _ w _
                                                       (@Tropic.spot_intro q10 q30 16 w 27 rfl rfl) q12 _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) (@And.right _ _ hw) (@Tropic.Step.cmp_z q10 q11 w q12 q91)
                                                       (@Tropic.Mag.leftMark q10 q18 _ q15 (Tropic.Mag.leftMark _ _ _ _ q19))) (@Tropic.checked q10 q30 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q92 :)
                                                     have q94 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 w) (Classical.byContradiction q93)
                                                     have q95 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q28) (@Iff.refl _) q94
                                                     have q102 := fun (q100 : ¬Tropic.Cmp q10 q11 x q12) => have q101 := (Tropic.Mag.joinOut _ _ _ _ q44 (@Tropic.Mag.forceOut q10 q30 q18 q11 q12 _
                                                       (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) x _ (Tropic.spot_intro q10 q30 13 x 27 rfl rfl) q100 q16 _ (@Tropic.Mag.weak q10 q30 q18 _ x _
                                                       (Tropic.spot_intro q10 q30 13 x 27 rfl rfl) q12 _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_z q10 q11 x q12 q100)
                                                       (@Tropic.Mag.leftMark q10 q18 _ q15 (Tropic.Mag.leftMark _ _ _ _ q19))) (@Tropic.checked q10 q30 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q101 :)
                                                     have q103 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q102)
                                                     have q104 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q29) (@Iff.refl _) q103
                                                     have q115 := fun (q1 : ¬q4 = q7) => have q62 := (fun (q60 : Tropic.Good q10 false false q26) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q4 q7) (@Iff.mpr _ _
                                                       (@Tropic.Op.eqSub q10 q23 q25) q60)) :); have q66 := (fun (q64 : q23 = q65) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q4 q7) q64) :); have q67 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 q7)
                                                       (Iff.mpr (@Iff.refl _) q66) :); have q69 := (fun (q63 : ¬Tropic.Cmp q10 q11 q12 q26) => @Iff.mp _ (¬¬Grow q11 1 (q23 - q65)) (@Iff.refl _) q67 (@Iff.mpr _ _ (@Iff.refl _) q63) :);
                                                       have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) (Classical.byContradiction q69) q16 q83 :);
                                                       have q87 := (fun (q59 : Tropic.Cmp q10 q40 q26 (x + y - w)) => have q85 := (Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.weak q10 q30 _ q40 q26 _
                                                       (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) _ _ q58 q59 q62 (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _
                                                       (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ q59 q62) _ q85 (@Tropic.checked q10 q30 _ 27 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Lin.ofSmall q10 q30 false q26 true (x + y - w) (Tropic.Pack.spot (Nat.pow 27 15)) q58 q87 :);
                                                       have q89 := (Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q88 :); have q97 := (fun (q90 : Tropic.Cmp q10 q40 q26 q28) =>
                                                       have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 17 q28 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) q95 (Tropic.Step.cmp_link _ _ _ _ q90 q62) _
                                                       (@Tropic.Mag.plus q10 q30 q11 _ (@Tropic.Mag.weak q10 q30 q11 q11 q12 _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) q26 _ (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl)
                                                       (Classical.byContradiction q69) q16 (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q30 q11 q40 q26 _ (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) q28 _
                                                       (Tropic.spot_intro q10 q30 17 q28 27 rfl rfl) q90 q62 (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q30 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :);
                                                       have q98 := (Tropic.Lin.ofSmall q10 q30 false q26 true q28 (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.spot_intro q10 q30 17 q28 27 rfl rfl) q97 :); have q106 := (fun
                                                       (q99 : Tropic.Cmp q10 q40 q26 q29) => have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 18 q29 27 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) q104
                                                       (Tropic.Step.cmp_link _ _ _ _ q99 q62) _ (@Tropic.Mag.plus q10 q30 q11 _ (@Tropic.Mag.weak q10 q30 q11 q11 q12 _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) q26 _
                                                       (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) (Classical.byContradiction q69) q16 (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q30 q11 q40 q26 _
                                                       (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) q29 _ (Tropic.spot_intro q10 q30 18 q29 27 rfl rfl) q99 q62 (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q30 _ 27 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Lin.ofSmall q10 q30 false q26 false q29 (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.spot_intro q10 q30 18 q29 27 rfl rfl) q106 :);
                                                       have q112 := (fun (q49 : ¬Tropic.Cmp q10 q40 q26 q22) => have q108 := (Tropic.Lin.ofSmall q10 q30 false q26 false q22 (Tropic.Pack.spot (Nat.pow 27 0))
                                                       (Tropic.spot_intro q10 q30 0 q22 27 rfl rfl) q49 :); have q109 := (Tropic.Lin.plus q10 q30 false q26 (Tropic.Pack.spot (Nat.pow 27 18)) q107 (Tropic.Pack.spot (Nat.pow 27 0)) q108 :);
                                                       have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) q98 _ q109 :); (Tropic.Lin.finish q10 q30 false q26 false (Tropic.Pack.spot (Nat.pow 27 2))
                                                       (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 0)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q89 _ q110) 0 (@Tropic.checked q10 q30 _ 27 rfl rfl) q62 :) :); have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q62 :);
                                                       have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q48 q113 _ (@Tropic.Mag.plus q10 q30 q11 _
                                                       (@Tropic.Mag.weak q10 q30 q11 q11 q12 _ (Tropic.spot_intro q10 q30 1 q12 27 rfl rfl) q26 _ (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) (Classical.byContradiction q69) q16
                                                       (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q30 q11 q40 q26 _ (Tropic.spot_intro q10 q30 2 q26 27 rfl rfl) q22 _ (Tropic.spot_intro q10 q30 0 q22 27 rfl rfl)
                                                       (Classical.byContradiction q112) q62 (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q30 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
                                                     exact Classical.byContradiction q115)
  rw [(z.bij_linkUp hx hy hw e).1.dim_image,Sub.dim_prod,h.length hx,
    h.length hy,h.length hw,eq,add_mul]

end Full
end Marquee
end OAI.NumberTheory.RankCircuits.Square
