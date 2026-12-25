-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Carry
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Bisect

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
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma vol_stern (a) :
    z.vol (z.stern (p := p) s a) (z.bowtop s a) =ₐ[z.G.v] z.bar * s.mu := by
  rw [stern,bowtop, ← stroke_four_two, Wind.swap, Wind.vol]
  exact z.vol_gust hp hs (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _
                              let q2 := z.toSettings
                              let q3 := q2.bar
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d z.toParams)) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
                              have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q3 (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                              have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                   (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 2 (Tropic.Step.cost q5 (Scale.v q2.h)) 7 rfl rfl
                              have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                              have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                              have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                              let q12 := Tropic.Step.two q5
                              have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                    (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 1 (Scale.v q2.h) 7 rfl rfl
                              have q14 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                              have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q8 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                              have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                              have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q16
                              have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q7 _ q17
                                (@Tropic.checked q5 _ _ 7 rfl rfl)
                              have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                              have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                    (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 3 (Scale.v q2.G) 7 rfl rfl
                              have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                    (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 4 (Tropic.Step.cost q5 (Scale.v q2.G)) 7 rfl rfl
                              have q22 := Tropic.Mag.weak _ _ _ q12 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q14
                              have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _ q22
                              have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q23
                              have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                    (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                              have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                 (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                              have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q20 q19 q7 _ q24 q26
                              have q30 := fun (q1 : ¬Scale.Mod q2.G q3) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) q1 q7 _ (@Tropic.Mag.weak q5 _ _ _ q3 _
                                (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) _ _ q25 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)))
                                (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q29 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                              exact Classical.byContradiction q30)) (z.beats_bar p) a

omit hp hs in
lemma payload {w} (h : z.G.Mod w) : z.B * z.G.res w = z.G.res (z.bar * w) :=
  (Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 _
                      let q2 := z.toSettings
                      let q3 := q2.bar
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                      have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q3 (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                      have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                           (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 2 (Tropic.Step.cost q5 (Scale.v q2.h)) 7 rfl rfl
                      have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                      have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                      have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                      let q12 := Tropic.Step.two q5
                      have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                            (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 1 (Scale.v q2.h) 7 rfl rfl
                      have q14 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                      have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q8 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                      have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                      have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q16
                      have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q7 _ q17
                        (@Tropic.checked q5 _ _ 7 rfl rfl)
                      have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                      have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                            (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 3 (Scale.v q2.G) 7 rfl rfl
                      have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                            (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 4 (Tropic.Step.cost q5 (Scale.v q2.G)) 7 rfl rfl
                      have q22 := Tropic.Mag.weak _ _ _ q12 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q14
                      have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _ q22
                      have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q23
                      have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                            (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                      have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                         (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                      have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q20 q19 q7 _ q24 q26
                      have q30 := fun (q1 : ¬Scale.Mod q2.G q3) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) q1 q7 _ (@Tropic.Mag.weak q5 _ _ _ q3 _
                        (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) _ _ q25 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)))
                        (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q29 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                      exact Classical.byContradiction q30)) h).symm

lemma free_hull₂ :
    (z.hull₂ s p).obj.Free (2*z.B) (z.unit * z.G.res s.mu) :=
  (z.model_hull₂ hp hs).free_eight rfl (by
    have e := (z.model_hull₂ hp hs).size.trans
      (z.vol_gust hp hs (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             let q2 := z.toSettings
                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q4 := q2.bar
                             let q5 := 2 * q4
                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                             have q8 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z.toParams)) q4 (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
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
                             exact Classical.byContradiction q43)) (z.beats_full p) _)
    rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
    rw [show 2*z.B = z.G.res (2*z.bar) by (set_option backward.isDefEq.respectTransparency false in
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
                                           have q13 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (d z.toParams)) q7 q12) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
                                           have q14 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q7 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                           let q15 := Scale.v q3
                                           let q16 := q7 - Scale.R.val (Scale.res q3 q7)
                                           let q17 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 2) (Scale.R.val q5)
                                           let q18 := Scale.R.val q9
                                           let q19 := Tropic.Op.sub q11 q17 q18
                                           let q20 := q8 - q18
                                           let q21 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q12) (Tropic.fork q11 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q11
                                                                               (Scale.v q2.h))) (Tropic.fork q11 3 (fun h => q15) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 q15) fun h => q7))) (Tropic.fork q11 8 (Tropic.fork q11 6
                                             (fun h => q16) (Tropic.fork q11 7 (fun h => q17) fun h => Scale.R.val q5)) (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q19) fun h => q18) (Tropic.fork q11 11 (fun h => q8) fun h => q20))) }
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
                                             (@Tropic.Op.scaleMul q11 _ _ q17 1 2 rfl (@Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.radd q11 q21 q16 _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 _)) 2)
                                           have q48 := Tropic.Op.scaleMul q11 2 q7 q8 1 2 rfl (Tropic.Op.castRow q11 2)
                                           have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) _ _ q48
                                           have q50 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q49)
                                           have q54 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                           have q55 := @Iff.mp (0 < q7) (¬Tropic.Good q11 true true q7) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q7) q54
                                           have q57 := fun (q53 : ¬Tropic.Promo q11 true q7 q8) => Tropic.Lin.finish q11 q21 true q7 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 11)))) (@Tropic.Lin.plus q11 q21 _ q7 _ (@Tropic.Lin.ofZero q11 q21 _ q7 _ q49) _ (@Tropic.Lin.ofNotPromo q11 q21 q7 _ q8 _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) q53)) 1
                                             (@Tropic.checked q11 q21 _ 23 rfl rfl) q55
                                           have q58 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
                                           have q60 := fun (q47 : ¬Tropic.Cmp q11 q26 q8 q7) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q47 :); have q52 := (Tropic.Lin.times _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q51 2 :); (Tropic.Lin.finish q11 q21 true q8 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 5))) 2)) (Tropic.Lin.plus _ _ _ _ _ q50 _ q52) 0 (@Tropic.checked q11 q21 _ 23 rfl rfl) q58 :)
                                           have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                           have q62 := Tropic.Step.cmp_link _ q26 _ _ q61 (Tropic.Step.cmp_z _ _ _ _ q13)
                                           have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (Classical.byContradiction q60) q62 (Tropic.Mag.twoMark q11 q15)
                                           have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.radd q11 q21 q16 _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) q7 _
                                             (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 _)) 2) _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 q20 _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) q18 _
                                             (@Tropic.spot_intro q11 q21 10 q18 23 rfl rfl) q8 _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) (@Tropic.Op.subRow q11 q8 q18)))
                                           have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ q70
                                           have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q21 _ (@Tropic.Lin.rscale q11 q21 q17 _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) 1 2
                                             (@Tropic.Op.scaleMul q11 _ _ q17 1 2 rfl (Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.radd q11 q21 q19 _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) q18 _
                                             (@Tropic.spot_intro q11 q21 10 q18 23 rfl rfl) q17 _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) (@Tropic.Op.subRow q11 q17 q18))) _ q71
                                           let q84 := Scale.R.val q6
                                           have q112 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@Settings.on_u q2))) q14
                                           have q120 := fun (q1 : ¬q6 = q9) => have q81 := (fun (q79 : Tropic.Good q11 false false q19) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) (@Iff.mpr _ _ (@Tropic.Op.eqSub q11 q17 q18) q79)) :);
                                             have q85 := (fun (q83 : q84 = q18) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) q83) :); have q86 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q6 q9) (Iff.mpr (@Iff.refl _) q85) :); have q88 := (fun
                                             (q82 : ¬Tropic.Cmp q11 q15 q12 q19) => @Iff.mp _ (¬¬Grow q15 1 (q84 - q18)) (@Iff.refl _) q86 (@Iff.mpr _ _ (@Iff.refl _) q82) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) (Classical.byContradiction q88) q14 (Tropic.Mag.rootMark q11 q15) :); have q102 := (fun
                                             (q42 : Tropic.Promo q11 true q7 q17) => have q44 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q13) :);
                                             have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) (@Scale.R.mod q3 q6) q44 (Tropic.Mag.rootMark q11 q15) :);
                                             have q46 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42)
                                             (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q11 q15) :); have q64 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q46 _ q63) :); have q66 := (fun
                                             (q43 : ¬Tropic.Cmp q11 q15 q8 q12) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) q43 q14 _ q64
                                             (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) (Classical.byContradiction q66) :); have q68 := (@Iff.mp _
                                             (¬Tropic.Cmp q11 q15 q12 q20) (@Iff.refl _) q67 :); have q76 := (fun (q74 : ¬Tropic.Cmp q11 q15 q7 q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q11 q21 q15 q15 q12 _
                                             (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q74 q14 _ (@Tropic.Mag.plus q11 q21 q15 _ q45 _ q46) (@Tropic.checked q11 q21 _ 23 rfl rfl)) :);
                                             have q77 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) (Classical.byContradiction q76) :); have q78 := (@Iff.mp _ (¬Tropic.Cmp q11 q15 q12 q16) (@Iff.refl _) q77 :); have q92 := (fun
                                             (q73 : Tropic.Cmp q11 q26 q19 q16) => have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q73 q81
                                             (Tropic.Mag.twoMark q11 q15) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q78
                                             (Tropic.Step.cmp_link _ _ _ _ q73 q81) _ (Tropic.Mag.plus _ _ _ _ q89 _ q90) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :);
                                             have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q92 :); have q94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 6))) q93 2 :); have q99 := (fun (q69 : ¬Tropic.Cmp q11 q26 q19 q20) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) q69 :);
                                             have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot (Nat.pow 23 12)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q72) _ q96 :);
                                             (Tropic.Lin.finish q11 q21 false q19 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 23 6))) 2) (Tropic.Pack.spot (Nat.pow 23 12)))) q97 0 (@Tropic.checked q11 q21 _ 23 rfl rfl) q81 :) :); have q100 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q99) q81 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q68 q100 _
                                             (@Tropic.Mag.plus q11 q21 q15 _ q89 _ (@Tropic.Mag.weak q11 q21 q15 q26 q19 _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) q20 _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl)
                                             (Classical.byContradiction q99) q81 (Tropic.Mag.twoMark q11 q15))) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                             (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) q102 :); have q109 := (fun (q40 : ¬Tropic.Promo q11 true q7 q16) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                             (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q40 :); have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q104 2 :); have q106 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q103 _ q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q41) _ q106 :);
                                             (Tropic.Lin.finish q11 q21 true q7 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 23 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2))) q107 1 (@Tropic.checked q11 q21 _ 23 rfl rfl) q55 :) :); have q110 := (Tropic.Step.promo_cmp _ _ _ _
                                             (Classical.byContradiction q109) :); have q111 := (Tropic.Step.cmp_link _ q26 _ _ q110 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q113 := (Tropic.Mag.weak _ _ _ q26 _ _
                                             (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q110 (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q11 q15) :); have q115 := (fun
                                             (q39 : ¬Tropic.Cmp q11 q15 q12 q16) => have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q39 q111 _
                                             (Tropic.Mag.plus _ _ _ _ q112 _ q113) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :) :); have q117 := (fun (q38 : Tropic.Cmp q11 q15 q7 q12) => @Iff.mp _
                                             (¬Tropic.Cmp q11 q15 q12 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) q38) (Classical.byContradiction q115) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q117 q14 _ (@Tropic.Mag.weak q11 q21 _ _ q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q12 _
                                             (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)))
                                             (@Tropic.checked q11 q21 _ 23 rfl rfl) :); have q119 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q37) q118 :); (Tropic.Mag.finish _ _ q119 :)
                                           exact Classical.byContradiction q120),←Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     rename_i qi1 _
                                                                                                     let q2 := z.toSettings
                                                                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                     let q4 := q2.bar
                                                                                                     let q5 := 2 * q4
                                                                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z.toParams)) q4 (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
                                                                                                     have q9 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q4 (Tropic.Step.one q7) (@And.right _ _ (@Settings.on_r q2))
                                                                                                       (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                                     have q10 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                           (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7
                                                                                                       (Scale.v q2.G))) }) 2 q4 7 rfl rfl
                                                                                                     have q11 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                           (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 0
                                                                                                       (Tropic.Step.one q7) 7 rfl rfl
                                                                                                     have q12 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                                     have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                                                                     have q14 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8) q13
                                                                                                     let q16 := Tropic.Step.two q7
                                                                                                     have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 _ q5 _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) q4 _ q10 1 2
                                                                                                       (@Tropic.Op.scaleMul q7 _ q4 q5 1 2 rfl (@Tropic.Op.castRow q7 2)))
                                                                                                     have q22 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                           (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7
                                                                                                       (Scale.v q2.G))) }) 1 q5 7 rfl rfl
                                                                                                     have q24 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                                     have q26 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                        (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) })
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                                                     have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _
                                                                                                       (@Settings.on_h q2))
                                                                                                     have q29 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                           (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 3
                                                                                                       (Scale.v q2.h) 7 rfl rfl
                                                                                                     have q30 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                           (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 4
                                                                                                       (Tropic.Step.cost q7 (Scale.v q2.h)) 7 rfl rfl
                                                                                                     have q31 := Tropic.Mag.weak _ _ _ q16 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q28) q24
                                                                                                     have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 4 _ 7 rfl rfl)
                                                                                                       (@Tropic.Mag.rightMark q7 _ _ _ q12)) _ q31
                                                                                                     have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q32
                                                                                                     have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                                       (@Settings.on_h q2))) q9 _ q33 (@Tropic.checked q7 _ _ 7 rfl rfl)
                                                                                                     have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                                                     have q36 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                           (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 5
                                                                                                       (Scale.v q2.G) 7 rfl rfl
                                                                                                     have q37 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1
                                                                                                                                           (fun h => q5) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h =>
                                                                                                       Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 6
                                                                                                       (Tropic.Step.cost q7 (Scale.v q2.G)) 7 rfl rfl
                                                                                                     have q38 := Tropic.Mag.weak _ _ _ q16 _ _ q36 _ _ q37 (Tropic.Step.cost_lb q7 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q35) q24
                                                                                                     have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _
                                                                                                       (Tropic.Mag.leftMark _ _ _ _ q12))) _ q38
                                                                                                     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q39
                                                                                                     have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                                       (@Settings.on_h q2))) q9 _ q40 (@Tropic.checked q7 _ _ 7 rfl rfl)
                                                                                                     have q43 := fun (q1 : ¬Scale.Mod q2.G q5) => have q21 := (fun (q15 : ¬Tropic.Cmp q7 q16 q5 q4) => have q18 := (Tropic.Lin.times _ _ _ _
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q15) 2 :);
                                                                                                       have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q17) _ q18 :); (Tropic.Lin.finish _ _ _ _ true _
                                                                                                       (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) _ q19 0 (@Tropic.checked q7 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q7 _ q5 _ q1) :) :);
                                                                                                       have q23 := (Tropic.Step.cmp_z q7 (Scale.v q2.G) q5 (Tropic.Step.one q7) q1 :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q10
                                                                                                       (Classical.byContradiction q21) q23 q24 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q22 q1 q9 _
                                                                                                       (Tropic.Mag.plus _ _ _ _ q14 _ q25) q26 :); have q42 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q34) q41 :);
                                                                                                       (Tropic.Mag.finish _ _ q42 :)
                                                                                                     exact Classical.byContradiction q43)) (by 
                                                                             (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1 _
                                                                              let q2 := z.toParams
                                                                              let q3 := q2.toSettings
                                                                              let q4 := q3.G
                                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                              let q7 := Scale.v (d q2)
                                                                              let q8 := Tropic.Step.one q6
                                                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                                              let q10 := Scale.v q3.r
                                                                              have q11 := Tropic.Step.cmp_link q6 q10 q3.bar q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                              let q13 := Tropic.Step.zero q6
                                                                              have q15 := fun (q12 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s))
                                                                                (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q12)
                                                                              let q17 := HB.ell (Slot.I s)
                                                                              have q19 := fun (q16 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))
                                                                                (Tropic.Step.of_zero q6 q17 true q16)
                                                                              have q20 := Tropic.Step.prod_nz q6 (Slot.t s) q17 (Slot.t s * Slot.ell s) rfl q15 q19
                                                                              let q21 := slotCap q2
                                                                              let q22 := floorWide q2
                                                                              let q23 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h =>
                                                                                                                 Slot.t s * Slot.ell s) (Tropic.fork q6 2 (fun h => Slot.t s) fun h => q17)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q21) fun h => q21) (Tropic.fork q6 6 (fun h => q22) fun h => Tropic.Step.cost q6 q22))) (Tropic.fork q6 11
                                                                                (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 10 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                                                (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6
                                                                                (Scale.v q4)) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 (Slot.t s) q21) fun h => Tropic.Op.sub q6 q8 q17)))) }
                                                                              have q24 := Tropic.spot_intro q6 q23 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                                                                              have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                                                                              have q26 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q23 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q23 3 q17 13 rfl rfl) _ _ q24 q25 q20
                                                                              have q27 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                (Scale.v q4) q21) q22) q7) q10) (Scale.v q3.h)) _ q26
                                                                              have q28 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                (Scale.v q4) q21) q22) q7) q10) (Scale.v q3.h))
                                                                              have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                                                                              have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                                                                              have q31 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q23 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q30)
                                                                              let q32 := Scale.v q3.u
                                                                              have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q32 q21 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                              let q34 := Tropic.Step.two q6
                                                                              have q35 := Tropic.spot_intro q6 q23 4 (Tropic.Step.cost q6 q21) 13 rfl rfl
                                                                              have q36 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                (Scale.v q4) q21) q22) q7) q10) (Scale.v q3.h))
                                                                              have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q23 5 q21 13 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q21) (Tropic.Step.cmp_z _ _ _ _ q33) q36
                                                                              have q40 := Tropic.spot_intro q6 q23 15 (Tropic.Op.sub q6 (Slot.t s) q21) 13 rfl rfl
                                                                              have q41 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q21)) (Tropic.Op.leSub q6 (Slot.t s) q21) (@And.right _ _ (@And.right _ _ hs))
                                                                              have q45 := fun (q38 : ¬Tropic.Promo q6 true (Slot.t s) q21) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q23 5 q21 13 rfl rfl) q38 :);
                                                                                have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15)))
                                                                                (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q40 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q23 _ _ _ (@Tropic.Lin.radd q6 q23 _ _
                                                                                (@Tropic.spot_intro q6 q23 15 _ 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q23 5 q21 13 rfl rfl) _ _ (Tropic.spot_intro q6 q23 2 (Slot.t s) 13 rfl rfl)
                                                                                (@Tropic.Op.subRow q6 _ q21))) _ q42 :); (Tropic.Lin.finish q6 q23 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q23 2
                                                                                                                            (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15))
                                                                                                                            (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q43 0
                                                                                                                            (@Tropic.checked q6 q23 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                                                              have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                                                              have q47 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q23 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q23 5 q21 13 rfl rfl) q46 q15 q36
                                                                              have q49 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 _ _ (@Tropic.spot_intro q6 q23 16 _ 13 rfl rfl) q17 _
                                                                                (Tropic.spot_intro q6 q23 3 q17 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) (@Tropic.Op.subRow q6 q8 q17)))
                                                                              have q53 := fun (q51 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q6 q17 q8) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                (@Tropic.Op.leSub q6 q8 q17) (@Tropic.Step.sign_cover q6 _ q51))
                                                                              have q54 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q23 16 _ 13 rfl rfl) (Classical.byContradiction q53)
                                                                              have q57 := fun (q48 : ¬Tropic.Cmp q6 q34 q17 q8) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) q48 :);
                                                                                have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q50 (Tropic.Pack.spot (Nat.pow 13 16)) q54 :);
                                                                                (Tropic.Lin.finish q6 q23 true q17 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q23 3 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16))))
                                                                                   (Tropic.Lin.plus _ _ _ _ _ q49 _ q55) 0 (@Tropic.checked q6 q23 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))) :)
                                                                              have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 3 q17 13 rfl rfl) _ _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl)
                                                                                (Classical.byContradiction q57) q19 q36
                                                                              have q59 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q47 _ q58)
                                                                              have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q27 _ q31) _ q59
                                                                              have q61 := Tropic.checked q6 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                                              have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q22 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                              have q64 := @Iff.mp _ (¬Tropic.Cmp q6 q32 q22 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                              have q65 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q23 6 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q22)
                                                                                (Tropic.Step.cmp_z _ _ _ _ q64) q36
                                                                              have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q23 _ q22 _ (@Tropic.spot_intro q6 q23 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q22
                                                                                (Tropic.Mag.leftMark _ _ _ _ q29))) _ q65
                                                                              have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ (@Tropic.Mag.ofOne q6 q23 _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl))) _ q66
                                                                              have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q23 6 q22 13 rfl rfl) q63 q11 _ q67
                                                                                (@Tropic.checked q6 q23 _ 13 rfl rfl)
                                                                              have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                              have q70 := @Iff.mp _ (¬Tropic.Cmp q6 q32 q7 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                              have q71 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q23 8 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                                                (Tropic.Step.cmp_z _ _ _ _ q70) q36
                                                                              have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q23 _ q7 _ (@Tropic.spot_intro q6 q23 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q7 q29)) _ q71
                                                                              have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ (@Tropic.Mag.ofOne q6 q23 _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl))) _ q72
                                                                              have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q23 8 q7 13 rfl rfl) q69 q11 _ q73
                                                                                (@Tropic.checked q6 q23 _ 13 rfl rfl)
                                                                              have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 10 _ 13 rfl rfl) q9 q11 _
                                                                                (@Tropic.Mag.weak q6 q23 _ q10 _ _ (@Tropic.spot_intro q6 q23 10 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) (@And.right _ _
                                                                                (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q28))) (@Tropic.checked q6 q23 _ 13 rfl rfl)
                                                                              have q77 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Scale.v q3.h) q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                                              have q78 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q6 q23 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                                                (Tropic.Step.cmp_z _ _ _ _ q77) q36
                                                                              have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q23 _ _ _ (@Tropic.spot_intro q6 q23 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q28)) _ q78
                                                                              have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ (@Tropic.Mag.ofOne q6 q23 _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl))) _ q79
                                                                              have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                (@And.right _ _ (@Settings.on_h q3))) q11 _ q80 (@Tropic.checked q6 q23 _ 13 rfl rfl)
                                                                              have q83 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q4) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                                              have q84 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q6 q23 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                                                (Tropic.Step.cmp_z _ _ _ _ q83) q36
                                                                              have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q23 _ _ _ (@Tropic.spot_intro q6 q23 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q21 q30)) _ q84
                                                                              have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ (@Tropic.Mag.ofOne q6 q23 _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl))) _ q85
                                                                              have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                (@And.left _ _ (@Settings.on_h q3))) q11 _ q86 (@Tropic.checked q6 q23 _ 13 rfl rfl)
                                                                              have q89 := fun (q1 : ¬Scale.Mod q4 (Slot.mu s)) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                (Tropic.spot_intro q6 q23 0 q8 13 rfl rfl) _ _ q24 q1 q11 _ q60 q61 :); have q75 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q68) q74 :);
                                                                                have q82 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q76) q81 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q87) :)
                                                                              exact Classical.byContradiction q89))]
    exact (Scale.res_eq e.symm).symm)

lemma free_hull (a) :
    (z.hull s p a).obj.Free z.B (z.unit * z.G.res s.mu) :=
  (z.model_hull_any hp hs a).free_four (z.stroke_four_two _) (by
    rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
    rw [z.payload (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 _
                       let q2 := z.toParams
                       let q3 := q2.toSettings
                       let q4 := q3.G
                       have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                       let q8 := Scale.v (d q2)
                       let q9 := Tropic.Step.one q7
                       have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3.bar q9) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                       let q11 := Scale.v q3.r
                       have q12 := Tropic.Step.cmp_link q7 q11 q3.bar q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                       let q14 := Tropic.Step.zero q7
                       have q16 := fun (q13 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                         (Slot.t s) true q13)
                       let q18 := HB.ell (Slot.I s)
                       have q20 := fun (q17 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q18 true q17)
                       have q21 := Tropic.Step.prod_nz q7 (Slot.t s) q18 (Slot.t s * Slot.ell s) rfl q16 q20
                       let q22 := slotCap q2
                       let q23 := floorWide q2
                       let q24 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => Slot.t s * Slot.ell s) (Tropic.fork q7 2 (fun h => Slot.t s) fun h =>
                                                          q18)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q22) fun h => q22) (Tropic.fork q7 6 (fun h => q23) fun h => Tropic.Step.cost q7 q23))) (Tropic.fork q7 11
                         (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q8) fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7
                         (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Scale.v q4)) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q22) fun h => Tropic.Op.sub q7 q9 q18)))) }
                       have q25 := Tropic.spot_intro q7 q24 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                       have q26 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                       have q27 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) _ _ q25 q26 q21
                       have q28 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11) (Scale.v q3.h)) _ q27
                       have q29 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11) (Scale.v q3.h))
                       have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                       have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                       have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q31)
                       let q33 := Scale.v q3.u
                       have q34 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                       let q35 := Tropic.Step.two q7
                       have q36 := Tropic.spot_intro q7 q24 4 (Tropic.Step.cost q7 q22) 13 rfl rfl
                       have q37 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11) (Scale.v q3.h))
                       have q38 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q34) q37
                       have q41 := Tropic.spot_intro q7 q24 15 (Tropic.Op.sub q7 (Slot.t s) q22) 13 rfl rfl
                       have q42 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q22)) (Tropic.Op.leSub q7 (Slot.t s) q22) (@And.right _ _ (@And.right _ _ hs))
                       have q46 := fun (q39 : ¬Tropic.Promo q7 true (Slot.t s) q22) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q41 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _
                         (@Tropic.Lin.ofZero q7 q24 _ _ _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 15 _ 13 rfl rfl) q22 _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl)
                         (@Tropic.Op.subRow q7 _ q22))) _ q43 :); (Tropic.Lin.finish q7 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q44 0 (@Tropic.checked q7 q24 _ 13 rfl rfl) (@Iff.mp _ _
                         (Tropic.Op.ltNot q7 q14 (Slot.t s)) (Slot.t_pos s)) :)
                       have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                       have q48 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) q47 q16 q37
                       have q50 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 13 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) q9 _
                         (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (@Tropic.Op.subRow q7 q9 q18)))
                       have q54 := fun (q52 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q9 q18)
                         (@Tropic.Step.sign_cover q7 _ q52))
                       have q55 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q24 16 _ 13 rfl rfl) (Classical.byContradiction q54)
                       have q58 := fun (q49 : ¬Tropic.Cmp q7 q35 q18 q9) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) q49 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 16)) q55 :);
                         (Tropic.Lin.finish q7 q24 true q18 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot
                            (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0 (@Tropic.checked q7 q24 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I s))) :)
                       have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (Classical.byContradiction q58) q20 q37
                       have q60 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
                       have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q32) _ q60
                       have q62 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                       have q64 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                       have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                       have q66 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 6 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q23) (Tropic.Step.cmp_z _ _ _ _ q65) q37
                       have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q23 _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q30))) _ q66
                       have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q67
                       have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q23 13 rfl rfl) q64 q12 _ q68 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q70 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q8 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                       have q71 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q8 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                       have q72 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q71) q37
                       have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q8 _ (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q8 q30)) _ q72
                       have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q73
                       have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) q70 q12 _ q74 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q78 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Scale.v q3.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                       have q79 := Tropic.Mag.weak _ _ _ q35 _ _ (@Tropic.spot_intro q7 q24 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q78) q37
                       have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ _ _ (@Tropic.spot_intro q7 q24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q29)) _ q79
                       have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q80
                       have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q12 _ q81
                         (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q4) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                       have q84 := Tropic.Mag.weak _ _ _ q35 _ _ (@Tropic.spot_intro q7 q24 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q83) q37
                       have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ _ _ (@Tropic.spot_intro q7 q24 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q22 q31)) _ q84
                       have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q85
                       have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q12 _ q86
                         (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q89 := fun (q1 : ¬Scale.Mod q4 (Slot.mu s)) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ q25 q1 q12 _ q61 q62 :); have q76 := (Tropic.Mag.joinOut _ _ _ _
                         (Tropic.Mag.joinOut _ _ _ _ q63 q69) q75 :); have q77 := (Tropic.Mag.joinOut _ _ _ _ q76 (@Tropic.Mag.forceOut q7 q24 _ q8 q9 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _
                         (@Tropic.spot_intro q7 q24 10 _ 13 rfl rfl) q10 q12 _ (@Tropic.Mag.weak q7 q24 _ q11 _ _ (@Tropic.spot_intro q7 q24 10 _ 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (And.left q5)
                         (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q7 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q29))) (@Tropic.checked q7 q24 _ 13 rfl rfl)) :); have q88 := (Tropic.Mag.joinOut _ _ _ _
                         (Tropic.Mag.joinOut _ _ _ _ q77 q82) q87 :); (Tropic.Mag.finish _ _ q88 :)
                       exact Classical.byContradiction q89))]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := z.toParams
     let q3 := q2.toSettings
     let q4 := q3.G
     let q5 := Stage.dim (hull z s p a)
     let q6 := Chassis.unit z.toChassis
     let q7 := q5 / q6
     let q8 := q3.bar
     let q9 := q8 * Slot.mu s
     let q10 := Scale.res q4 q9
     have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
     let q14 := Scale.v q4
     let q15 := Tropic.Step.one q13
     let q17 := Scale.R.val q10
     let q18 := q9 - q17
     let q20 := Tropic.Step.two q13
     let q21 := Tropic.Op.sub q13 (Scale.R.val q5 / Scale.R.val q6) q17
     let q22 := HB.ell (Slot.I s)
     let q23 := Scale.R.val (q5 / q6) - q9
     have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q25 := slotCap q2
     let q26 := floorWide q2
     let q27 : (Tropic.Basis q13) := { base := 23, env := Tropic.fork q13 13 (Tropic.fork q13 6 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q15) (Tropic.fork q13 1 (fun h => q9) fun h => Tropic.Step.cost q13 q14)) (Tropic.fork q13 4
                                         (Tropic.fork q13 3 (fun h => q14) fun h => Slot.t s) (Tropic.fork q13 5 (fun h => q22) fun h => Slot.t s * Slot.ell s))) (Tropic.fork q13 9 (Tropic.fork q13 7 (fun h => q8) (Tropic.fork q13 8
                                         (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => Scale.v q3.h)) (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Tropic.Step.cost q13 (Scale.v q3.h)) fun h => q18) (Tropic.fork q13 12
                                         (fun h => q21) fun h => q17)))) (Tropic.fork q13 20 (Tropic.fork q13 16 (Tropic.fork q13 14 (fun h => Scale.R.val q5 / Scale.R.val q6) (Tropic.fork q13 15 (fun h => q23) fun h => 2))
       (Tropic.fork q13 18 (Tropic.fork q13 17 (fun h => Tropic.Op.sub q13 q15 q22) fun h => Tropic.Op.sub q13 (Scale.v ⊥) 2) (Tropic.fork q13 19 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v
       (Scale.of 2 Scale.instBot._proof_1))))) (Tropic.fork q13 23 (Tropic.fork q13 21 (fun h => Tropic.Op.sub q13 (Slot.t s) q25) (Tropic.fork q13 22 (fun h => q25) fun h => Tropic.Step.cost q13 q25)) (Tropic.fork q13 25
       (Tropic.fork q13 24 (fun h => q26) fun h => Tropic.Step.cost q13 q26) (Tropic.fork q13 26 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q13 (Scale.v (d q2)))))) }
     have q28 := Tropic.spot_intro q13 q27 14 (Scale.R.val q5 / Scale.R.val q6) 23 rfl rfl
     have q29 := Tropic.Op.subRow q13 (Scale.R.val q5 / Scale.R.val q6) q9
     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q27 15 q23 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 1 q9 23 rfl rfl) _ _ q28 q29
     have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q27 11 q18 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 13 q17 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 1 q9 23 rfl rfl) (Tropic.Op.subRow q13 q9 q17)
     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (Tropic.Lin.rzNeg _ _ _ q31)
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 _ q21 _ (@Tropic.spot_intro q13 _ 12 q21 23 rfl rfl) q17 _ (@Tropic.spot_intro q13 _ 13 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 14 _ 23 rfl rfl)
       (@Tropic.Op.subRow q13 _ q17)) _ q32
     have q35 := @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q23) (@Iff.refl _) (@AlmostEq.trans _ _ _ q12 q14 _ _ q9 (@Model.size qi1 z qi2 p _ _ _ (@model_hull_any qi1 z qi2 p s hp hs a)) (@vol_stern qi1 z qi2 p s hp hs _))
     let q41 := Scale.R.val q7
     have q46 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v (d q2)) q8 q15) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
     let q47 := Scale.v q3.r
     have q48 := Tropic.Step.cmp_link q13 q47 q8 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q46)
     have q64 := Tropic.spot_intro q13 q27 2 (Tropic.Step.cost q13 q14) 23 rfl rfl
     let q65 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q47) (Scale.v q3.h)
     have q66 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q65)
     have q67 := Tropic.Mag.marked _ _ _ _ _ q64 (Tropic.Mag.leftMark _ _ _ _ q66)
     have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q27 _ _ (@Tropic.Mag.negUnit q13 q27 _ (@Tropic.Mag.ofOne q13 q27 _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl)))) _ q67
     have q69 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q3.h) q14 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
     have q70 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q27 3 q14 23 rfl rfl) _ _ q64 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q13 q65)
     have q71 := Tropic.spot_intro q13 q27 4 (Slot.t s) 23 rfl rfl
     have q72 := Tropic.spot_intro q13 q27 6 (Slot.t s * Slot.ell s) 23 rfl rfl
     let q74 := Tropic.Step.zero q13
     have q76 := fun (q73 : Tropic.Good q13 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q74 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q13 (Slot.t s) true q73)
     have q79 := fun (q77 : Tropic.Good q13 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q13 true true q22) (Tropic.Op.ltNot q13 q74 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q13 q22 true q77)
     have q80 := Tropic.Step.prod_nz q13 (Slot.t s) q22 (Slot.t s * Slot.ell s) rfl q76 q79
     have q81 := Tropic.Mag.ofMul _ _ _ _ q71 _ _ (Tropic.spot_intro q13 q27 5 q22 23 rfl rfl) _ _ q72 rfl q80
     have q82 := Tropic.Mag.plus _ _ _ _ q70 _ (Tropic.Mag.ofUnit _ _ q65 _ q81)
     have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q27 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q46)
       (Tropic.Mag.rightMark _ _ _ _ q66)
     have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q27 q65 _ (@Tropic.Mag.ofMul q13 q27 q8 _ (@Tropic.spot_intro q13 q27 7 q8 23 rfl rfl) _ _ q72 q9 _ (Tropic.spot_intro q13 q27 1 q9 23 rfl rfl) rfl
       (@Tropic.Step.prod_nz q13 q8 _ q9 rfl (Tropic.Step.cmp_z _ _ _ _ q46) q80))) _ q83
     have q85 := Tropic.spot_intro q13 q27 8 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
     have q87 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q27 16 2 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _ (Tropic.Op.castRow q13 2)
     have q88 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 q27 _ (@Tropic.Lin.radd q13 q27 _ _ (@Tropic.spot_intro q13 q27 17 _ 23 rfl rfl) q22 _ (Tropic.spot_intro q13 q27 5 q22 23 rfl rfl) q15 _
       (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) (@Tropic.Op.subRow q13 q15 q22))) 2
     have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q27 _ (@Tropic.Lin.radd q13 q27 _ _ (@Tropic.spot_intro q13 q27 18 _ 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 16 2 23 rfl rfl) _ _
       (@Tropic.spot_intro q13 q27 19 _ 23 rfl rfl) (@Tropic.Op.subRow q13 _ _))) _ (@Tropic.Lin.radd q13 q27 _ _ (@Tropic.spot_intro q13 q27 20 _ 23 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q13 q27 19 _ 23 rfl rfl)
       (@Tropic.Op.subRow q13 _ _))
     have q90 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q87 _ q88) _ q89
     have q93 := fun (q91 : ¬Tropic.Good q13 true false (Tropic.Op.sub q13 q15 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q13 q22 q15) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q15 q22) (@Tropic.Step.sign_cover q13 _ q91))
     have q94 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q13 q27 17 _ 23 rfl rfl) (Classical.byContradiction q93)
     have q95 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 17)) q94 2
     have q96 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q90) _ q95
     have q97 := Tropic.spot_intro q13 q27 18 (Tropic.Op.sub q13 (Scale.v ⊥) 2) 23 rfl rfl
     have q98 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 _ _) Scale.v_bot)
     have q99 := Tropic.spot_intro q13 q27 20 (Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
     have q100 := Tropic.Op.eqSub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
     have q101 := @Iff.mp _ (Tropic.Good q13 false false (Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q100 rfl
     have q102 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ q99 (Tropic.Step.of_zero _ _ true q101)
     have q106 := fun (q86 : ¬Tropic.Promo q13 true q22 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q86)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q97 q98) _ q103 :);
       (Tropic.Lin.finish q13 q27 true q22 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q13 q27 5 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17))
          (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot
          (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 19)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 20)))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q104) 1 (@Tropic.checked q13 q27 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q74 q22) (HB.ell_pos (Slot.I s))) :)
     have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
     have q108 := Tropic.Mag.weak _ _ _ q20 _ _ q85 _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q20 _ _ q107 q79) (Tropic.Mag.twoMark q13 q65)
     have q109 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q27 5 q22 23 rfl rfl) _ _ q85 q107 q79 (Tropic.Mag.twoMark q13 q65)
     have q111 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Scale.v q3.h) q25) q26) (Scale.v (d q2))) q47)
     have q112 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q111)
     have q113 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q112)
     have q114 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q27 23 _ 23 rfl rfl) q113
     have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q27 _ _ (@Tropic.Mag.ofOne q13 q27 _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl))) _ q114
     let q116 := Scale.v q3.u
     have q117 := @Iff.mp _ (¬Tropic.Cmp q13 q116 q25 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
     have q118 := Tropic.spot_intro q13 q27 23 (Tropic.Step.cost q13 q25) 23 rfl rfl
     have q119 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Scale.v q3.h) q25) q26) (Scale.v (d q2))) q47)
     have q120 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q27 22 q25 23 rfl rfl) _ _ q118 (Tropic.Step.cost_lb q13 q25) (Tropic.Step.cmp_z _ _ _ _ q117) q119
     have q123 := Tropic.spot_intro q13 q27 21 (Tropic.Op.sub q13 (Slot.t s) q25) 23 rfl rfl
     have q124 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t s) q25)) (Tropic.Op.leSub q13 (Slot.t s) q25) (@And.right _ _ (@And.right _ _ hs))
     have q125 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q123 q124
     have q129 := fun (q121 : ¬Tropic.Promo q13 true (Slot.t s) q25) => have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q27 22 q25 23 rfl rfl) q121 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 22))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q27 _ _ _ (@Tropic.Lin.radd q13 q27 _ _
       (@Tropic.spot_intro q13 q27 21 _ 23 rfl rfl) q25 _ (Tropic.spot_intro q13 q27 22 q25 23 rfl rfl) _ _ q71 (@Tropic.Op.subRow q13 _ q25))) _ q126 :);
       (Tropic.Lin.finish q13 q27 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 4)) q71 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) q127 0 (@Tropic.checked q13 q27 _ 23 rfl rfl) (@Iff.mp _ _
       (Tropic.Op.ltNot q13 q74 (Slot.t s)) (Slot.t_pos s)) :)
     have q130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129)
     have q131 := Tropic.Mag.weak _ _ _ q20 _ _ q71 _ _ (Tropic.spot_intro q13 q27 22 q25 23 rfl rfl) q130 q76 q119
     have q135 := @Iff.mp _ (¬Tropic.Cmp q13 q25 q26 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
     have q136 := @Iff.mp _ (¬Tropic.Cmp q13 q116 q26 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
     have q137 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q27 24 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q27 25 _ 23 rfl rfl) (Tropic.Step.cost_lb q13 q26) (Tropic.Step.cmp_z _ _ _ _ q136) q119
     have q138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q27 _ q26 _ (@Tropic.spot_intro q13 q27 25 _ 23 rfl rfl) (@Tropic.Mag.rightMark q13 _ _ q26 q112)) _ q137
     have q139 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q27 _ _ (@Tropic.Mag.ofOne q13 q27 _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl))) _ q138
     have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 24 q26 23 rfl rfl) q135 q48 _ q139 (@Tropic.checked q13 q27 _ 23 rfl rfl)
     have q141 := @Iff.mp _ (¬Tropic.Cmp q13 q26 (Scale.v (d q2)) q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
     have q142 := @Iff.mp _ (¬Tropic.Cmp q13 q116 (Scale.v (d q2)) q15) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
     have q143 := Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q13 q27 26 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q27 27 _ 23 rfl rfl) (@Tropic.Step.cost_lb q13 _) (Tropic.Step.cmp_z _ _ _ _ q142) q119
     have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q27 _ _ _ (@Tropic.spot_intro q13 q27 27 _ 23 rfl rfl) (@Tropic.Mag.rightMark q13 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q111))) _ q143
     have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q27 _ _ (@Tropic.Mag.ofOne q13 q27 _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl))) _ q144
     have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q27 26 _ 23 rfl rfl) q141 q48 _ q145 (@Tropic.checked q13 q27 _ 23 rfl rfl)
     have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 7 q8 23 rfl rfl) q46 q48 _ (@Tropic.Mag.weak q13 q27 _ q47 q8 _ (Tropic.spot_intro q13 q27 7 q8 23 rfl rfl) q15 _
       (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.rightMark q13 _ _ q47 q111)) (@Tropic.checked q13 q27 _ 23 rfl rfl)
     have q149 := @Iff.mp _ (¬Tropic.Cmp q13 q47 (Scale.v q3.h) q15) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
     have q150 := Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q13 q27 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q27 10 _ 23 rfl rfl) (@Tropic.Step.cost_lb q13 _) (Tropic.Step.cmp_z _ _ _ _ q149) q119
     have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q27 _ _ _ (@Tropic.spot_intro q13 q27 10 _ 23 rfl rfl) (@Tropic.Mag.leftMark q13 _ _ q25 (Tropic.Mag.leftMark _ _ _ _ q112))) _ q150
     have q152 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q27 _ _ (@Tropic.Mag.ofOne q13 q27 _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl))) _ q151
     have q153 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q27 9 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q48 _ q152
       (@Tropic.checked q13 q27 _ 23 rfl rfl)
     have q155 := fun (q110 : Tropic.Cmp q13 q20 q14 (Slot.t s)) => have q132 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q27 _ q20 q14 _ (Tropic.spot_intro q13 q27 3 q14 23 rfl rfl) _ _ q71 q110
       (Tropic.Step.cmp_z _ _ _ _ q69) q119) _ q131 :); have q133 := (Tropic.Mag.plus _ _ _ _ q115 _ (Tropic.Mag.plus _ _ _ _ q120 _ q132) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _
       (Tropic.spot_intro q13 q27 3 q14 23 rfl rfl) q69 q48 _ q133 (@Tropic.checked q13 q27 _ 23 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q134 q140) q146 :); have q154 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q147 q148) q153 :); (Tropic.Mag.finish _ _ q154 :)
     have q156 := Tropic.Mag.strong _ _ q65 _ _ _ q71 _ _ (Tropic.spot_intro q13 q27 3 q14 23 rfl rfl) q155 q76
     have q157 := Tropic.Mag.plus _ _ _ _ q108 _ (Tropic.Mag.plus _ _ _ _ q109 _ q156)
     have q158 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q82) _ (Tropic.Mag.plus _ _ _ _ q84 _ q157)
     have q160 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl)
     have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q160) _ (@Tropic.Mag.plus q13 q27 q65 _ (@Tropic.Mag.marked q13 q27 q65 _ _ (@Tropic.spot_intro q13 q27 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q13 q65 _ _
       (Tropic.Mag.rootMark q13 q65))) _ (@Tropic.Mag.weak q13 q27 q65 q20 _ _ (@Tropic.spot_intro q13 q27 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q27 10 _ 23 rfl rfl) (@Tropic.Step.cost_lb q13 _) (Tropic.Step.cmp_z _ _ _ _ q149)
       (Tropic.Mag.twoMark q13 q65)))
     have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q27 9 _ 23 rfl rfl) q149 q48 _ q161 (@Tropic.checked q13 q27 _ 23 rfl rfl)
     have q164 := fun (q1 : ¬q7 = q10) => have q38 := (fun (q36 : Tropic.Good q13 false false q21) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q7 q10) (@Iff.mpr _ _ (@Tropic.Op.eqSub q13 _ q17) q36)) :); have q42 := (fun (q40 : q41 = q17) => q1
       (@Iff.mpr _ _ (@RTrop.eq q4 q7 q10) q40) :); have q43 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q7 q10) (Iff.mpr (@Iff.refl _) q42) :); have q45 := (fun (q39 : ¬Tropic.Cmp q13 q14 q15 q21) => @Iff.mp _ (¬¬Grow q14 1 (q41 - q17))
       (@Iff.refl _) q43 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 12 q21 23 rfl rfl) (Classical.byContradiction q45) q48
       (Tropic.Mag.rootMark q13 q14) :); have q52 := (fun (q34 : Tropic.Cmp q13 q20 q21 q23) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q27 12 q21 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 15 q23 23 rfl rfl) q34 q38
       (Tropic.Mag.twoMark q13 q14) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q27 15 q23 23 rfl rfl) _ _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) q35 (Tropic.Step.cmp_link _ _ _ _ q34 q38) _
       (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q13 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q27 15 q23 23 rfl rfl) q52 :);
       have q58 := (fun (q19 : ¬Tropic.Cmp q13 q20 q21 q18) => have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q27 11 q18 23 rfl rfl) q19 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 23 15)) q53 (Tropic.Pack.spot (Nat.pow 23 11)) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q33) _ q55 :); (Tropic.Lin.finish q13 q27 false q21 false (Tropic.Pack.spot (Nat.pow 23 12))
       (@Tropic.spot_intro q13 _ 12 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 11)))) q56 0 (@Tropic.checked q13 q27 _ 23 rfl rfl) q38 :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q38 :); have q61 := (fun
       (q16 : ¬Tropic.Cmp q13 q14 q15 q18) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 11 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 0 q15 23 rfl rfl) q16 q59 _ (@Tropic.Mag.plus q13 q27 q14 _ q49 _
       (@Tropic.Mag.weak q13 q27 q14 q20 q21 _ (Tropic.spot_intro q13 q27 12 q21 23 rfl rfl) q18 _ (Tropic.spot_intro q13 q27 11 q18 23 rfl rfl) (Classical.byContradiction q58) q38 (Tropic.Mag.twoMark q13 q14)))
       (@Tropic.checked q13 q27 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q63 := (fun (q11 : Tropic.Cmp q13 q14 q9 q15) => @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q18) (@Iff.refl _) (@Tropic.Op.impApp _ _
       (@Scale.res_approx q4 q9) q11) (Classical.byContradiction q61) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q9 23 rfl rfl) q63 q48 _ q158
       (@Tropic.checked q13 q27 _ 23 rfl rfl) :); have q163 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q162) (@Tropic.Mag.forceOut q13 q27 q65 _ q15 _ (Tropic.spot_intro q13 q27 0 q15 23 rfl rfl) q14 _
       (Tropic.spot_intro q13 q27 3 q14 23 rfl rfl) q69 q48 _ (@Tropic.Mag.plus q13 q27 q65 _ (Tropic.Mag.ofUnit _ _ q65 _ q160) _ (@Tropic.Mag.plus q13 q27 q65 _ q67 _ q70)) (@Tropic.checked q13 q27 _ 23 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q163 :)
     exact Classical.byContradiction q164))

variable (ha : z.Valid a) (hb : z.Valid b)

include ha hb

lemma stern_top : z.stern (p := p) s a ≤ z.bowtop s b :=
  z.stroke_inward hp hs (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             let q2 := z.toParams
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.two q4
                             let q6 := q2.toSettings
                             let q7 := Scale.v q6.G
                             let q8 := Tropic.Step.one q4
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q7 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q10 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) q7 q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                             let q11 := Scale.v (d q2)
                             let q12 := Scale.v (buoy q2)
                             have q13 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q12 q8) (@Iff.refl _) (@And.left _ _ (@gaps_buoy q2))
                             let q14 : (Hy ℝ) := hintCast (Mode.shift a) / hnatCast q6.n
                             let q15 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q12) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q12) fun h => q14) }
                             have q16 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q12) 7 rfl rfl
                             let q17 := Tropic.Mag.join q4 q11 q12
                             have q18 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q15 1 q12 7 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q4 q17)
                             have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q18
                             have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q8 7 rfl rfl))) _ q19
                             have q21 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                             have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q12 7 rfl rfl) q13 q10 _ q20 q21
                             have q23 := Tropic.Mag.leftMark q4 q17 q11 q12 (Tropic.Mag.rootMark q4 q17)
                             have q25 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                             have q28 := fun (q1 : ¬Light q2 a) => have q24 := (Tropic.Mag.weak q4 q15 q17 q11 q14 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q4 q15 3 q14 7 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 7 0))
                               (Tropic.spot_intro q4 q15 0 q8 7 rfl rfl) ha (Tropic.Step.cmp_z q4 q12 q14 q8 q1) q23 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q8 7 rfl rfl) _ _
                               (Tropic.spot_intro q4 q15 3 q14 7 rfl rfl) q1 q10 _ q24 q25 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q26) :)
                             exact Classical.byContradiction q28)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 _
                                                                        let q2 := z.toParams
                                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                        let q5 := Tropic.Step.two q4
                                                                        let q6 := q2.toSettings
                                                                        let q7 := Scale.v q6.G
                                                                        let q8 := Tropic.Step.one q4
                                                                        have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q7 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                        have q10 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) q7 q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                        let q11 := Scale.v (d q2)
                                                                        let q12 := Scale.v (buoy q2)
                                                                        have q13 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q12 q8) (@Iff.refl _) (@And.left _ _ (@gaps_buoy q2))
                                                                        let q14 : (Hy ℝ) := hintCast (Mode.shift b) / hnatCast q6.n
                                                                        let q15 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q12) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q12)
                                                                          fun h => q14) }
                                                                        have q16 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q12) 7 rfl rfl
                                                                        let q17 := Tropic.Mag.join q4 q11 q12
                                                                        have q18 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q15 1 q12 7 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                          (Tropic.Mag.twoMark q4 q17)
                                                                        have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
                                                                          (@Tropic.Mag.rootMark q4 _))) _ q18
                                                                        have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q8 7 rfl rfl))) _ q19
                                                                        have q21 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                        have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q12 7 rfl rfl) q13 q10 _ q20 q21
                                                                        have q23 := Tropic.Mag.leftMark q4 q17 q11 q12 (Tropic.Mag.rootMark q4 q17)
                                                                        have q25 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                                        have q28 := fun (q1 : ¬Light q2 b) => have q24 := (Tropic.Mag.weak q4 q15 q17 q11 q14 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q4 q15 3 q14 7 rfl rfl) q8
                                                                          (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q15 0 q8 7 rfl rfl) hb (Tropic.Step.cmp_z q4 q12 q14 q8 q1) q23 :);
                                                                          have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q14 7 rfl rfl) q1 q10 _ q24 q25 :);
                                                                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q26) :)
                                                                        exact Classical.byContradiction q28)) (by norm_num)

lemma carry_one_range (h : z.Visa (p := p) s a b 1) :
    Marks (z.hull s p b) (z.carry s p a b 1).range (z.bowtop (p := p) s a) := by
  have := (z.cruise_one hp hs ha hb h).range
    (z.model_hull hp hs ha) (z.model_hull hp hs hb)
  rwa [Rod.one_send, sup_of_le_right (z.stern_top hp hs hb ha)] at this

lemma carry_dim (h : z.Visa (p := p) s a b 1) :
    (z.carry s p a b 1).range.dim / z.unit =
      z.B * z.G.res s.mu - (z.wharf s p b - z.wharf s p a) := by
  have lo := z.stern_top hp hs hb ha
  have hi : z.bowtop (p := p) s a ≤ z.bowtop s b := Wind.mono _ h.le
  have m := z.model_hull hp hs hb
  have d := z.vol_stern hp hs b
  have l : z.vol (z.bowtop (p := p) s a) (z.bowtop s b) = z.drag s p b - z.drag s p a := by
    rw [← z.debt_eq hi,drag_sub,bowtop,bowtop,debt_wind]
  rw [← z.vol_add m.link lo hi,l] at d
  rw [z.payload (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 _
                     let q2 := z.toParams
                     let q3 := q2.toSettings
                     let q4 := q3.G
                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                     let q7 := Scale.v q3.u
                     let q8 := Tropic.Step.one q6
                     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3.bar q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                     let q10 := Scale.v q3.r
                     have q11 := Tropic.Step.cmp_link q6 q10 q3.bar q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                     let q13 := Tropic.Step.zero q6
                     have q15 := fun (q12 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6
                       (Slot.t s) true q12)
                     let q17 := HB.ell (Slot.I s)
                     have q19 := fun (q16 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q17 true q16)
                     have q20 := Tropic.Step.prod_nz q6 (Slot.t s) q17 (Slot.t s * Slot.ell s) rfl q15 q19
                     let q21 := slotCap q2
                     let q22 := floorWide q2
                     let q23 := Scale.v (Params.d q2)
                     let q24 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => Slot.t s * Slot.ell s) (Tropic.fork q6 2 (fun h => Slot.t s) fun h =>
                                                        q17)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q21) fun h => q21) (Tropic.fork q6 6 (fun h => q22) fun h => Tropic.Step.cost q6 q22))) (Tropic.fork q6 11
                       (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q23) fun h => Tropic.Step.cost q6 q23) (Tropic.fork q6 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                       (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 (Scale.v q4)) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 (Slot.t s) q21) fun h => Tropic.Op.sub q6 q8 q17)))) }
                     have q25 := Tropic.spot_intro q6 q24 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                     have q26 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                     have q27 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q17 13 rfl rfl) _ _ q25 q26 q20
                     have q28 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q21) q22) q23) q10) (Scale.v q3.h)) _ q27
                     have q29 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q21) q22) q23) q10) (Scale.v q3.h))
                     have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                     have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                     have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q24 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q31)
                     have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q21 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                     let q34 := Tropic.Step.two q6
                     have q35 := Tropic.spot_intro q6 q24 4 (Tropic.Step.cost q6 q21) 13 rfl rfl
                     have q36 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q21) q22) q23) q10) (Scale.v q3.h))
                     have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 5 q21 13 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q21) (Tropic.Step.cmp_z _ _ _ _ q33) q36
                     have q40 := Tropic.spot_intro q6 q24 15 (Tropic.Op.sub q6 (Slot.t s) q21) 13 rfl rfl
                     have q41 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q21)) (Tropic.Op.leSub q6 (Slot.t s) q21) (@And.right _ _ (@And.right _ _ hs))
                     have q45 := fun (q38 : ¬Tropic.Promo q6 true (Slot.t s) q21) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q21 13 rfl rfl) q38 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 13 5))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q40 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                       (@Tropic.Lin.ofZero q6 q24 _ _ _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 15 _ 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 5 q21 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 (Slot.t s) 13 rfl rfl)
                       (@Tropic.Op.subRow q6 _ q21))) _ q42 :); (Tropic.Lin.finish q6 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q24 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q43 0 (@Tropic.checked q6 q24 _ 13 rfl rfl) (@Iff.mp _ _
                       (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)) :)
                     have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                     have q47 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q21 13 rfl rfl) q46 q15 q36
                     have q49 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 16 _ 13 rfl rfl) q17 _ (Tropic.spot_intro q6 q24 3 q17 13 rfl rfl) q8 _
                       (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) (@Tropic.Op.subRow q6 q8 q17)))
                     have q53 := fun (q51 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q6 q17 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q17)
                       (@Tropic.Step.sign_cover q6 _ q51))
                     have q54 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q24 16 _ 13 rfl rfl) (Classical.byContradiction q53)
                     have q57 := fun (q48 : ¬Tropic.Cmp q6 q34 q17 q8) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q48 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 13 0))) q50 (Tropic.Pack.spot (Nat.pow 13 16)) q54 :); (Tropic.Lin.finish q6 q24 true q17 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q24 3 q17 13 rfl rfl) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                                                                                            (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q55) 0 (@Tropic.checked q6 q24 _ 13 rfl rfl) (@Iff.mp _ _
                       (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))) :)
                     have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 3 q17 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) (Classical.byContradiction q57) q19 q36
                     have q59 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q47 _ q58)
                     have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q32) _ q59
                     have q61 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                     have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q22 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                     have q64 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q22 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                     have q65 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 6 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q64) q36
                     have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ q22 _ (@Tropic.spot_intro q6 q24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q30))) _ q65
                     have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl))) _ q66
                     have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 6 q22 13 rfl rfl) q63 q11 _ q67 (@Tropic.checked q6 q24 _ 13 rfl rfl)
                     have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q23 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                     have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl))) _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.marked q6 q24 _ q23 _
                       (@Tropic.spot_intro q6 q24 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q23 q30)) _ (@Tropic.Mag.weak q6 q24 _ q34 q23 _ (Tropic.spot_intro q6 q24 8 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 9 _ 13 rfl rfl)
                       (@Tropic.Step.cost_lb q6 q23) (@Tropic.Step.cmp_z q6 q22 q23 q8 q69) q36))
                     have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 8 q23 13 rfl rfl) q69 q11 _ q70 (@Tropic.checked q6 q24 _ 13 rfl rfl)
                     have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q11 _
                       (@Tropic.Mag.weak q6 q24 _ q10 _ _ (@Tropic.spot_intro q6 q24 10 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                       (@Tropic.Mag.rightMark q6 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q29))) (@Tropic.checked q6 q24 _ 13 rfl rfl)
                     have q74 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Scale.v q3.h) q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                     have q75 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q6 q24 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q74) q36
                     have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ _ _ (@Tropic.spot_intro q6 q24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q29)) _ q75
                     have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl))) _ q76
                     have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q11 _ q77
                       (@Tropic.checked q6 q24 _ 13 rfl rfl)
                     have q80 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q4) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                     have q81 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q6 q24 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q80) q36
                     have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ _ _ (@Tropic.spot_intro q6 q24 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q21 q31)) _ q81
                     have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl))) _ q82
                     have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q11 _ q83
                       (@Tropic.checked q6 q24 _ 13 rfl rfl)
                     have q86 := fun (q1 : ¬Scale.Mod q4 (Slot.mu s)) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ q25 q1 q11 _ q60 q61 :); have q72 := (Tropic.Mag.joinOut _ _ _ _
                       (Tropic.Mag.joinOut _ _ _ _ q62 q68) q71 :); have q79 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q73) q78 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q84) :)
                     exact Classical.byContradiction q86))]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toChassis
   let q3 := q2.toParams
   let q4 := q3.toSettings
   let q5 := q4.G
   let q6 := Obj.Sub.dim (Hom.range (carry z s p a b 1)) / Chassis.unit q2
   let q7 := q4.bar
   let q8 := q7 * Slot.mu s
   let q9 := Scale.res q5 q8
   let q10 := wharf q3 s p b
   let q11 := wharf q3 s p a
   let q12 := q10 - q11
   let q13 := q9 - q12
   have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
   let q17 := Scale.v q5
   let q18 := Tropic.Step.one q16
   let q20 := Scale.R.val q9
   let q21 := q8 - q20
   let q23 := Tropic.Step.two q16
   let q24 := Tropic.Op.sub q16 (Scale.R.val (Obj.Sub.dim (Hom.range (carry z s p a b 1))) / Scale.R.val (Chassis.unit q2)) (q20 - Scale.R.val q12)
   let q25 := HB.ell (Slot.I s)
   let q26 := slotCap q3
   let q27 := floorWide q3
   let q28 := Scale.v (Params.d q3)
   let q29 := Scale.R.val q6
   let q30 := vol q3 (p := p) (stern z s b) (bowtop z s a)
   let q31 := drag q3 s p a
   let q32 := drag q3 s p b
   have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q34 : (Tropic.Basis q16) := { base := 37, env := Tropic.fork q16 18 (Tropic.fork q16 8 (Tropic.fork q16 3 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q18) fun h => q8) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q17)
                                       fun h => q17)) (Tropic.fork q16 5 (Tropic.fork q16 4 (fun h => Slot.t s) fun h => q25) (Tropic.fork q16 6 (fun h => Slot.t s * Slot.ell s) (Tropic.fork q16 7 (fun h => q7) fun h => HPrime.log p))))
                                       (Tropic.fork q16 13 (Tropic.fork q16 10 (Tropic.fork q16 9 (fun h => q26) fun h => Tropic.Step.cost q16 q26) (Tropic.fork q16 11 (fun h => q27) (Tropic.fork q16 12 (fun h => Tropic.Step.cost q16 q27)
                                       fun h => q28))) (Tropic.fork q16 15 (Tropic.fork q16 14 (fun h => Tropic.Step.cost q16 q28) fun h => Scale.v q4.h) (Tropic.fork q16 16 (fun h => Tropic.Step.cost q16 (Scale.v q4.h)) (Tropic.fork q16 17
                                       (fun h => q21) fun h => q24))))) (Tropic.fork q16 28 (Tropic.fork q16 23 (Tropic.fork q16 20 (Tropic.fork q16 19 (fun h => Scale.R.val q10 - Scale.R.val q11) fun h => Scale.R.val q11)
     (Tropic.fork q16 21 (fun h => Scale.R.val q10) (Tropic.fork q16 22 (fun h => q20 - Scale.R.val q12) fun h => q20))) (Tropic.fork q16 25 (Tropic.fork q16 24 (fun h => Scale.R.val (Obj.Sub.dim (Hom.range
     (carry z s p a b 1))) / Scale.R.val (Chassis.unit q2)) fun h => q29 - q30) (Tropic.fork q16 26 (fun h => q30) (Tropic.fork q16 27 (fun h => q31 - Scale.R.val q11) fun h => q31)))) (Tropic.fork q16 33 (Tropic.fork q16 30
     (Tropic.fork q16 29 (fun h => q32 - Scale.R.val q10) fun h => q32) (Tropic.fork q16 31 (fun h => q32 - q31) (Tropic.fork q16 32 (fun h => q30 + (q32 - q31)) fun h => q30 + (q32 - q31) - q8))) (Tropic.fork q16 35 (Tropic.fork q16 34
     (fun h => Tropic.Op.sub q16 q18 q25) fun h => Tropic.Op.inv q16 2) (Tropic.fork q16 36 (fun h => 1 / 2) (Tropic.fork q16 37 (fun h => Tropic.Op.sub q16 (1 / 2) (HPrime.log p)) fun h => Tropic.Op.sub q16 (Slot.t s) q26))))) }
   have q35 := Tropic.spot_intro q16 q34 19 (Scale.R.val q10 - Scale.R.val q11) 37 rfl rfl
   have q36 := Tropic.spot_intro q16 q34 20 (Scale.R.val q11) 37 rfl rfl
   have q37 := Tropic.spot_intro q16 q34 21 (Scale.R.val q10) 37 rfl rfl
   have q38 := Tropic.Op.subRow q16 (Scale.R.val q10) (Scale.R.val q11)
   have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 22 _ 37 rfl rfl) _ _ q35 q20 _ (@Tropic.spot_intro q16 q34 23 q20 37 rfl rfl) (@Tropic.Op.subRow q16 q20 _))
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38) _ q39
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q34 _ (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 25 _ 37 rfl rfl) q30 _ (@Tropic.spot_intro q16 q34 26 q30 37 rfl rfl) _ _
     (@Tropic.spot_intro q16 q34 24 _ 37 rfl rfl) (@Tropic.Op.subRow q16 _ q30))) _ (@Tropic.Lin.rzNeg q16 q34 _ (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 27 _ 37 rfl rfl) _ _ q36 q31 _
     (@Tropic.spot_intro q16 q34 28 q31 37 rfl rfl) (@Tropic.Op.subRow q16 q31 _)))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q16 q34 q24 _ (@Tropic.spot_intro q16 q34 18 q24 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 22 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 24 _ 37 rfl rfl)
     (@Tropic.Op.subRow q16 _ _)) _ q41
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 29 _ 37 rfl rfl) _ _ q37 q32 _ (@Tropic.spot_intro q16 q34 30 q32 37 rfl rfl) (@Tropic.Op.subRow q16 q32 _)) _ (@Tropic.Lin.rzNeg q16 q34 _
     (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 31 _ 37 rfl rfl) q31 _ (@Tropic.spot_intro q16 q34 28 q31 37 rfl rfl) q32 _ (@Tropic.spot_intro q16 q34 30 q32 37 rfl rfl) (@Tropic.Op.subRow q16 q32 q31)))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q34 _ (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 33 _ 37 rfl rfl) q8 _ (@Tropic.spot_intro q16 q34 1 q8 37 rfl rfl) _ _
     (@Tropic.spot_intro q16 q34 32 _ 37 rfl rfl) (@Tropic.Op.subRow q16 _ q8))) _ (@Tropic.Lin.rzNeg q16 q34 _ (@Tropic.Lin.radd q16 q34 q21 _ (@Tropic.spot_intro q16 q34 17 q21 37 rfl rfl) q20 _
     (@Tropic.spot_intro q16 q34 23 q20 37 rfl rfl) q8 _ (@Tropic.spot_intro q16 q34 1 q8 37 rfl rfl) (@Tropic.Op.subRow q16 q8 q20)))
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q16 q34 q30 _ (@Tropic.spot_intro q16 q34 26 q30 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 31 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 32 _ 37 rfl rfl) rfl) _ q44
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q42) _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
   let q53 := Scale.R.val q13
   let q58 := Scale.v q4.u
   have q59 := @Iff.mp _ (¬Tropic.Cmp q16 q58 q7 q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q4))
   let q60 := Scale.v q4.r
   have q61 := Tropic.Step.cmp_link q16 q60 q7 q18 (@And.right _ _ (@Settings.on_r q4)) (Tropic.Step.cmp_z _ _ _ _ q59)
   let q91 := Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 q17 q58) q26) q27) q28) q60) (Scale.v q4.h)
   have q92 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q16 q91)
   have q93 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q92)
   have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q93)
   have q95 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q34 2 _ 37 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q94)
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q34 _ _ (@Tropic.Mag.negUnit q16 q34 _ (@Tropic.Mag.ofOne q16 q34 _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl)))) _ q95
   have q97 := @Iff.mp _ (¬Tropic.Cmp q16 (Scale.v q4.h) q17 q18) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q4))
   have q98 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q34 3 q17 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 2 _ 37 rfl rfl) (Tropic.Step.cost_lb q16 q17) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q16 q91)
   have q99 := Tropic.spot_intro q16 q34 4 (Slot.t s) 37 rfl rfl
   have q100 := Tropic.spot_intro q16 q34 6 (Slot.t s * Slot.ell s) 37 rfl rfl
   let q102 := Tropic.Step.zero q16
   have q104 := fun (q101 : Tropic.Good q16 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q16 true true (Slot.t s)) (Tropic.Op.ltNot q16 q102 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q16 (Slot.t s) true q101)
   have q107 := fun (q105 : Tropic.Good q16 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q16 true true q25) (Tropic.Op.ltNot q16 q102 q25) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q16 q25 true q105)
   have q108 := Tropic.Step.prod_nz q16 (Slot.t s) q25 (Slot.t s * Slot.ell s) rfl q104 q107
   have q109 := Tropic.Mag.ofMul _ _ _ _ q99 _ _ (Tropic.spot_intro q16 q34 5 q25 37 rfl rfl) _ _ q100 rfl q108
   have q110 := Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.ofUnit _ _ q91 _ q109)
   have q111 := Tropic.spot_intro q16 q34 8 (HPrime.log p) 37 rfl rfl
   have q113 := Tropic.spot_intro q16 q34 35 (Tropic.Op.inv q16 2) 37 rfl rfl
   have q114 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q16 2)
   have q115 := Tropic.Lin.rscale _ _ _ _ q113 _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ q114
   have q116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q34 _ (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 34 _ 37 rfl rfl) q25 _ (Tropic.spot_intro q16 q34 5 q25 37 rfl rfl) q18 _
     (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) (@Tropic.Op.subRow q16 q18 q25))) _ q115
   have q117 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q16 q18 2) (Tropic.Op.oneRow q16)
   have q118 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q16 q34 36 (1 / 2) 37 rfl rfl) _ _ q113 _ _ q117
   have q119 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q118 2) _ (@Tropic.Lin.rzTimes q16 q34 _ (@Tropic.Lin.radd q16 q34 _ _ (@Tropic.spot_intro q16 q34 37 _ 37 rfl rfl) _ _ q111 _ _ (Tropic.spot_intro q16 q34 36
     (1 / 2) 37 rfl rfl) (@Tropic.Op.subRow q16 _ _)) 2)
   have q120 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q116 _ q119)
   have q124 := fun (q122 : ¬Tropic.Good q16 true false (Tropic.Op.sub q16 q18 q25)) => @Iff.mp (q25 < 1) _ (Tropic.Op.ltNot q16 q25 q18) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q18 q25) (@Tropic.Step.sign_cover q16 _ q122))
   have q125 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q16 q34 34 _ 37 rfl rfl) (Classical.byContradiction q124)
   have q126 := Tropic.spot_intro q16 q34 37 (Tropic.Op.sub q16 (1 / 2) (HPrime.log p)) 37 rfl rfl
   have q127 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q16 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q128 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q126 q127) 2
   have q129 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 34)) q125 _ q128
   have q132 := fun (q112 : ¬Tropic.Promo q16 true q25 (HPrime.log p)) => have q121 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q111 q112) 2 :);
     have q130 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q121) _ q129 :);
     (Tropic.Lin.finish q16 q34 true q25 true (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.spot_intro q16 q34 5 q25 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 34)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 35)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 36)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 37 35)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 37)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36)))) 2)))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 34)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37))) 2))) q130 0
        (@Tropic.checked q16 q34 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q16 q102 q25) (HB.ell_pos (Slot.I s))) :)
   have q133 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q132)
   have q134 := Tropic.Mag.weak _ _ _ _ _ _ q111 _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q4 p) hp) (Tropic.Step.cmp_link _ q23 _ _ q133 q107) (Tropic.Mag.rightMark _ _ _ _ q94)
   have q135 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q34 q91 _ (@Tropic.Mag.ofMul q16 q34 q7 _ (@Tropic.spot_intro q16 q34 7 q7 37 rfl rfl) _ _ q100 q8 _ (@Tropic.spot_intro q16 q34 1 q8 37 rfl rfl) rfl
     (@Tropic.Step.prod_nz q16 q7 _ q8 rfl (Tropic.Step.cmp_z _ _ _ _ q59) q108))) _ q134
   have q136 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q34 7 q7 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) (@And.right _ _ (@Settings.on_r q4)) (Tropic.Step.cmp_z _ _ _ _ q59)
     (@Tropic.Mag.rightMark q16 q91 _ q60 q92)
   have q137 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q34 5 q25 37 rfl rfl) _ _ q111 q133 q107 (Tropic.Mag.twoMark q16 q91)
   have q139 := Tropic.Mag.rootMark q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Scale.v q4.h) q26) q27) q28) q60)
   have q140 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q139)
   have q141 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q140)
   have q142 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q34 10 _ 37 rfl rfl) q141
   have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q34 _ _ (@Tropic.Mag.ofOne q16 q34 _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl))) _ q142
   have q144 := @Iff.mp _ (¬Tropic.Cmp q16 q58 q26 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q3)))
   have q145 := Tropic.spot_intro q16 q34 10 (Tropic.Step.cost q16 q26) 37 rfl rfl
   have q146 := Tropic.Mag.twoMark q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Scale.v q4.h) q26) q27) q28) q60)
   have q147 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q34 9 q26 37 rfl rfl) _ _ q145 (Tropic.Step.cost_lb q16 q26) (Tropic.Step.cmp_z _ _ _ _ q144) q146
   have q150 := Tropic.spot_intro q16 q34 38 (Tropic.Op.sub q16 (Slot.t s) q26) 37 rfl rfl
   have q151 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 (Slot.t s) q26)) (Tropic.Op.leSub q16 (Slot.t s) q26) (@And.right _ _ (@And.right _ _ hs))
   have q152 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q150 q151
   have q156 := fun (q148 : ¬Tropic.Promo q16 true (Slot.t s) q26) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q16 q34 9 q26 37 rfl rfl) q148 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 9))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38))) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q34 _ _ _ (@Tropic.Lin.radd q16 q34 _ _
     (@Tropic.spot_intro q16 q34 38 _ 37 rfl rfl) q26 _ (Tropic.spot_intro q16 q34 9 q26 37 rfl rfl) _ _ q99 (@Tropic.Op.subRow q16 _ q26))) _ q153 :);
     (Tropic.Lin.finish q16 q34 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 37 4)) q99 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 38)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38))))) q154 0 (@Tropic.checked q16 q34 _ 37 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q16 q102 (Slot.t s)) (Slot.t_pos s)) :)
   have q157 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156)
   have q158 := Tropic.Mag.weak _ _ _ q23 _ _ q99 _ _ (Tropic.spot_intro q16 q34 9 q26 37 rfl rfl) q157 q104 q146
   have q162 := @Iff.mp _ (¬Tropic.Cmp q16 q26 q27 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q3)))
   have q163 := @Iff.mp _ (¬Tropic.Cmp q16 q58 q27 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q3)))
   have q164 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q34 11 q27 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 12 _ 37 rfl rfl) (Tropic.Step.cost_lb q16 q27) (Tropic.Step.cmp_z _ _ _ _ q163) q146
   have q165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q16 q34 _ q27 _ (@Tropic.spot_intro q16 q34 12 _ 37 rfl rfl) (@Tropic.Mag.rightMark q16 _ _ q27 q140)) _ q164
   have q166 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q34 _ _ (@Tropic.Mag.ofOne q16 q34 _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl))) _ q165
   have q167 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 11 q27 37 rfl rfl) q162 q61 _ q166 (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q168 := @Iff.mp _ (¬Tropic.Cmp q16 q27 q28 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q3)))
   have q169 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q34 _ _ (@Tropic.Mag.ofOne q16 q34 _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl))) _ (@Tropic.Mag.plus q16 q34 _ _ (@Tropic.Mag.marked q16 q34 _ q28 _
     (@Tropic.spot_intro q16 q34 14 _ 37 rfl rfl) (@Tropic.Mag.rightMark q16 _ _ q28 (Tropic.Mag.leftMark _ _ _ _ q139))) _ (@Tropic.Mag.weak q16 q34 _ q23 q28 _ (Tropic.spot_intro q16 q34 13 q28 37 rfl rfl) _ _
     (@Tropic.spot_intro q16 q34 14 _ 37 rfl rfl) (@Tropic.Step.cost_lb q16 q28) (@Tropic.Step.cmp_z q16 q27 q28 q18 q168) q146))
   have q170 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 13 q28 37 rfl rfl) q168 q61 _ q169 (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 7 q7 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q3))) q61 _
     (@Tropic.Mag.weak q16 q34 _ q60 q7 _ (Tropic.spot_intro q16 q34 7 q7 37 rfl rfl) q18 _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) (@And.right _ _ (@Settings.on_r q4)) (Tropic.Step.cmp_z _ _ _ _ q59)
     (@Tropic.Mag.rightMark q16 _ _ q60 q139)) (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q173 := @Iff.mp _ (¬Tropic.Cmp q16 q60 (Scale.v q4.h) q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q4))
   have q174 := Tropic.Mag.weak _ _ _ q23 _ _ (@Tropic.spot_intro q16 q34 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 16 _ 37 rfl rfl) (@Tropic.Step.cost_lb q16 _) (Tropic.Step.cmp_z _ _ _ _ q173) q146
   have q175 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q16 q34 _ _ _ (@Tropic.spot_intro q16 q34 16 _ 37 rfl rfl) (@Tropic.Mag.leftMark q16 _ _ q26 (Tropic.Mag.leftMark _ _ _ _ q140))) _ q174
   have q176 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q34 _ _ (@Tropic.Mag.ofOne q16 q34 _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl))) _ q175
   have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 15 _ 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q4))) q61 _ q176
     (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q179 := fun (q138 : Tropic.Cmp q16 q23 q17 (Slot.t s)) => have q159 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q16 q34 _ q23 q17 _ (Tropic.spot_intro q16 q34 3 q17 37 rfl rfl) _ _ q99 q138
     (Tropic.Step.cmp_z _ _ _ _ q97) q146) _ q158 :); have q160 := (Tropic.Mag.plus _ _ _ _ q143 _ (Tropic.Mag.plus _ _ _ _ q147 _ q159) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _
     (Tropic.spot_intro q16 q34 3 q17 37 rfl rfl) q97 q61 _ q160 (@Tropic.checked q16 q34 _ 37 rfl rfl) :); have q171 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q167) q170 :); have q178 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q171 q172) q177 :); (Tropic.Mag.finish _ _ q178 :)
   have q180 := Tropic.Mag.strong _ _ q91 _ _ _ q99 _ _ (Tropic.spot_intro q16 q34 3 q17 37 rfl rfl) q179 q104
   have q181 := Tropic.Mag.plus _ _ _ _ q136 _ (Tropic.Mag.plus _ _ _ _ q137 _ q180)
   have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q110) _ (Tropic.Mag.plus _ _ _ _ q135 _ q181)
   have q184 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl)
   have q185 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q184) _ (@Tropic.Mag.plus q16 q34 q91 _ (@Tropic.Mag.marked q16 q34 q91 q26 _ q145 (@Tropic.Mag.rightMark q16 q91 _ q26 (Tropic.Mag.leftMark _ _ _ _ q93))) _
     (@Tropic.Mag.weak q16 q34 q91 q23 q26 _ (Tropic.spot_intro q16 q34 9 q26 37 rfl rfl) _ _ q145 (Tropic.Step.cost_lb q16 q26) (Tropic.Step.cmp_z _ _ _ _ q144) (Tropic.Mag.twoMark q16 q91)))
   have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 9 q26 37 rfl rfl) q144 q61 _ q185 (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q187 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q184) _ (@Tropic.Mag.plus q16 q34 q91 _ (@Tropic.Mag.marked q16 q34 q91 q27 _ (@Tropic.spot_intro q16 q34 12 _ 37 rfl rfl) (@Tropic.Mag.rightMark q16 q91 _ q27 q93)) _
     (@Tropic.Mag.weak q16 q34 q91 q23 q27 _ (Tropic.spot_intro q16 q34 11 q27 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 12 _ 37 rfl rfl) (Tropic.Step.cost_lb q16 q27) (Tropic.Step.cmp_z _ _ _ _ q163) (Tropic.Mag.twoMark q16 q91)))
   have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 11 q27 37 rfl rfl) q162 q61 _ q187 (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q184) _ (@Tropic.Mag.plus q16 q34 q91 _ (@Tropic.Mag.marked q16 q34 q91 q28 _ (@Tropic.spot_intro q16 q34 14 _ 37 rfl rfl) (@Tropic.Mag.rightMark q16 q91 _ q28
     (Tropic.Mag.leftMark _ _ _ _ q92))) _ (@Tropic.Mag.weak q16 q34 q91 q23 q28 _ (Tropic.spot_intro q16 q34 13 q28 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 14 _ 37 rfl rfl) (@Tropic.Step.cost_lb q16 q28)
     (@Tropic.Step.cmp_z q16 q27 q28 q18 q168) (Tropic.Mag.twoMark q16 q91)))
   have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 13 q28 37 rfl rfl) q168 q61 _ q190 (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 7 q7 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q3))) q61 _ q136
     (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q184) _ (@Tropic.Mag.plus q16 q34 q91 _ (@Tropic.Mag.marked q16 q34 q91 _ _ (@Tropic.spot_intro q16 q34 16 _ 37 rfl rfl) (@Tropic.Mag.rightMark q16 q91 _ _
     (Tropic.Mag.rootMark q16 q91))) _ (@Tropic.Mag.weak q16 q34 q91 q23 _ _ (@Tropic.spot_intro q16 q34 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 16 _ 37 rfl rfl) (@Tropic.Step.cost_lb q16 _) (Tropic.Step.cmp_z _ _ _ _ q173)
     (Tropic.Mag.twoMark q16 q91)))
   have q195 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 15 _ 37 rfl rfl) q173 q61 _ q194 (@Tropic.checked q16 q34 _ 37 rfl rfl)
   have q197 := fun (q1 : ¬q6 = q13) => have q50 := (fun (q48 : Tropic.Good q16 false false q24) => q1 (@Iff.mpr _ _ (@RTrop.eq q5 q6 q13) (@Iff.mpr _ _ (@Tropic.Op.eqSub q16 _ _) q48)) :); have q54 := (fun (q52 : q29 = q53) => q1
     (@Iff.mpr _ _ (@RTrop.eq q5 q6 q13) q52) :); have q55 := (Tropic.Op.impApp _ _ (@Scale.R.gap q5 q6 q13) (Iff.mpr (@Iff.refl _) q54) :); have q57 := (fun (q51 : ¬Tropic.Cmp q16 q17 q18 q24) => @Iff.mp _ (¬¬Grow q17 1 (q29 - q53))
     (@Iff.refl _) q55 (@Iff.mpr _ _ (@Iff.refl _) q51) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 18 q24 37 rfl rfl) (Classical.byContradiction q57) q61
     (Tropic.Mag.rootMark q16 q17) :); have q65 := (fun (q47 : Tropic.Cmp q16 q23 q24 (q29 - q30)) => have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.weak q16 q34 q17 q23 q24 _ (Tropic.spot_intro q16 q34 18 q24 37 rfl rfl) _ _
     (@Tropic.spot_intro q16 q34 25 _ 37 rfl rfl) q47 q50 (@Tropic.Mag.twoMark q16 q17)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 q34 25 _ 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Model.dim qi1 z qi2 p _ _ _ _ _ m (@carry_one_range qi1 z qi2 p s a b hp hs ha hb h) lo hi)) (Tropic.Step.cmp_link _ _ _ _ q47 q50) _ q63 (@Tropic.checked q16 q34 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q16 q34 25 _ 37 rfl rfl) q65 :); have q69 := (fun (q67 : Tropic.Cmp q16 q23 q24 (q31 - Scale.R.val q11)) =>
     have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 q34 27 _ 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@wharf_follows q3 qi1 p s hp hs a ha))
     (@Tropic.Step.cmp_link q16 q23 q24 _ q67 q50) _ (@Tropic.Mag.plus q16 q34 q17 _ q62 _ (@Tropic.Mag.weak q16 q34 q17 q23 q24 _ (Tropic.spot_intro q16 q34 18 q24 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 27 _ 37 rfl rfl) q67 q50
     (@Tropic.Mag.twoMark q16 q17))) (@Tropic.checked q16 q34 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q16 q34 27 _ 37 rfl rfl) q69 :);
     have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 25)) q66 (Tropic.Pack.spot (Nat.pow 37 27)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q46) _ q71 :); have q75 := (fun
     (q73 : Tropic.Cmp q16 q23 q24 (q32 - Scale.R.val q10)) => have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 q34 29 _ 37 rfl rfl) _ _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@wharf_follows q3 qi1 p s hp hs b hb)) (@Tropic.Step.cmp_link q16 q23 q24 _ q73 q50) _ (@Tropic.Mag.plus q16 q34 q17 _ q62 _ (@Tropic.Mag.weak q16 q34 q17 q23 q24 _ (Tropic.spot_intro q16 q34 18 q24 37 rfl rfl) _ _
     (@Tropic.spot_intro q16 q34 29 _ 37 rfl rfl) q73 q50 (@Tropic.Mag.twoMark q16 q17))) (@Tropic.checked q16 q34 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (@Tropic.spot_intro q16 q34 29 _ 37 rfl rfl) q75 :); have q79 := (fun (q77 : Tropic.Cmp q16 q23 q24 (q30 + (q32 - q31) - q8)) => have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 q34 33 _ 37 rfl rfl) _ _
     (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) (@Tropic.Step.cmp_link q16 q23 q24 _ q77 q50) _ (@Tropic.Mag.plus q16 q34 q17 _ q62 _ (@Tropic.Mag.weak q16 q34 q17 q23 q24 _
     (Tropic.spot_intro q16 q34 18 q24 37 rfl rfl) _ _ (@Tropic.spot_intro q16 q34 33 _ 37 rfl rfl) q77 q50 (@Tropic.Mag.twoMark q16 q17))) (@Tropic.checked q16 q34 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :);
     have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q16 q34 33 _ 37 rfl rfl) q79 :); have q85 := (fun (q22 : ¬Tropic.Cmp q16 q23 q24 q21) => have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q16 q34 17 q21 37 rfl rfl) q22 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 33)) q80 (Tropic.Pack.spot (Nat.pow 37 17)) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 29))) q76 _ q82 :); (Tropic.Lin.finish q16 q34 false q24 false (Tropic.Pack.spot (Nat.pow 37 18)) (@Tropic.spot_intro q16 _ 18 q24 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18))
     (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 27)) (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 28)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot (Nat.pow 37 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 26)) (Tropic.Pack.spot (Nat.pow 37 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 33))
     (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 1))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 29))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 33)) (Tropic.Pack.spot (Nat.pow 37 17))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q83) 0 (@Tropic.checked q16 q34 _ 37 rfl rfl) q50 :) :); have q86 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q85) q50 :); have q88 := (fun (q19 : ¬Tropic.Cmp q16 q17 q18 q21) => have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 _ 17 q21 37 rfl rfl) _ _
     (@Tropic.spot_intro q16 _ 0 q18 37 rfl rfl) q19 q86 _ (@Tropic.Mag.plus q16 q34 q17 _ q62 _ (@Tropic.Mag.weak q16 q34 q17 q23 q24 _ (Tropic.spot_intro q16 q34 18 q24 37 rfl rfl) q21 _ (Tropic.spot_intro q16 q34 17 q21 37 rfl rfl)
     (Classical.byContradiction q85) q50 (@Tropic.Mag.twoMark q16 q17))) (@Tropic.checked q16 q34 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q90 := (fun (q14 : Tropic.Cmp q16 q17 q8 q18) => @Iff.mp _
     (¬Tropic.Cmp q16 q17 q18 q21) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q8) q14) (Classical.byContradiction q88) :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 q8 37 rfl rfl) q90 q61 _ q182 (@Tropic.checked q16 q34 _ 37 rfl rfl) :); have q189 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q186) q188 :); have q193 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q189 q191) q192 :); have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q193 q195) (@Tropic.Mag.forceOut q16 q34 q91 _ q18 _ (Tropic.spot_intro q16 q34 0 q18 37 rfl rfl) q17 _
     (Tropic.spot_intro q16 q34 3 q17 37 rfl rfl) q97 q61 _ (@Tropic.Mag.plus q16 q34 q91 _ (Tropic.Mag.ofUnit _ _ q91 _ q184) _ (@Tropic.Mag.plus q16 q34 q91 _ q95 _ q98)) (@Tropic.checked q16 q34 _ 37 rfl rfl)) :);
     (Tropic.Mag.finish _ _ q196 :)
   exact Classical.byContradiction q197)

end Boat
end OAI.NumberTheory.RankCircuits.Square
