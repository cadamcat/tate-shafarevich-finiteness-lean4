-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Spout
public import OAI.NumberTheory.EllipticRank.Rebase.Spread

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem fee_bound (s p m) : |b.paper.cost s p m| ≤ b.amount * z.B^2 := by
  by_cases h : z.Live s ∧ z.Has p
  · obtain ⟨hs,hp⟩ := h
    have d : (b.paper.Y₂ s p).dim ≤ b.amount * z.B^2 := by
      rw [(b.double_free hs hp).dim,mul_left_comm _ b.amount]
      have hμ : z.G.Mod s.mu := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toSettings
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                    have q6 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar (Tropic.Step.one q4) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                    have q7 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G)) (Scale.v (Params.d z.toParams)))
                                    have q8 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q7)
                                    have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4
                                                                         (Scale.v q2.h))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q4 (Scale.v q2.G)) (Tropic.fork q4 5 (fun h =>
                                      Slot.t s * Slot.ell s) fun h => q2.bar)) }) 2 (Tropic.Step.cost q4 (Scale.v q2.h)) 7 rfl rfl
                                    have q10 := Tropic.Mag.marked _ _ _ _ _ q9 (Tropic.Mag.rightMark _ _ _ _ q8)
                                    have q11 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                    let q12 := Tropic.Step.two q4
                                    have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4
                                                                          (Scale.v q2.h))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q4 (Scale.v q2.G)) (Tropic.fork q4 5 (fun h =>
                                      Slot.t s * Slot.ell s) fun h => q2.bar)) }) 1 (Scale.v q2.h) 7 rfl rfl
                                    have q14 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G)) (Scale.v (Params.d z.toParams)))
                                    have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q9 (Tropic.Step.cost_lb q4 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                                    have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q10 _ q15)
                                    have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q6 _ q16
                                      (@Tropic.checked q4 _ _ 7 rfl rfl)
                                    have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                    have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4
                                                                          (Scale.v q2.h))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q4 (Scale.v q2.G)) (Tropic.fork q4 5 (fun h =>
                                      Slot.t s * Slot.ell s) fun h => q2.bar)) }) 3 (Scale.v q2.G) 7 rfl rfl
                                    have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4
                                                                          (Scale.v q2.h))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q4 (Scale.v q2.G)) (Tropic.fork q4 5 (fun h =>
                                      Slot.t s * Slot.ell s) fun h => q2.bar)) }) 4 (Tropic.Step.cost q4 (Scale.v q2.G)) 7 rfl rfl
                                    have q21 := Tropic.Mag.weak _ _ _ q12 _ _ q19 _ _ q20 (Tropic.Step.cost_lb q4 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q18) q14
                                    have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q7))) _ q21
                                    have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q22
                                    have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4
                                                                          (Scale.v q2.h))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q4 (Scale.v q2.G)) (Tropic.fork q4 5 (fun h =>
                                      Slot.t s * Slot.ell s) fun h => q2.bar)) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                    have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q4 (Scale.v q2.h)))
                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q4 (Scale.v q2.G)) (Tropic.fork q4 5 (fun h => Slot.t s * Slot.ell s) fun h =>
                                      q2.bar)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                    have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q19 q18 q6 _ q23 q25
                                    let q28 := Tropic.Step.zero q4
                                    have q30 := fun (q27 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q28 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                                      (Slot.t s) true q27)
                                    let q32 := HB.ell (Slot.I s)
                                    have q34 := fun (q31 : Tropic.Good q4 false false q32) => @Iff.mp (0 < q32) (¬Tropic.Good q4 true true q32) (Tropic.Op.ltNot q4 q28 q32) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q32 true q31)
                                    have q35 := Tropic.Step.prod_nz q4 (Slot.t s) q32 (Slot.t s * Slot.ell s) rfl q30 q34
                                    have q36 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) _ _ q24 (@And.right _ _ (@Params.Live.mu _ s hs)) q35 (@Tropic.Mag.rightMark q4 _ _ _ q7)
                                    have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q6 _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                      (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) _ _ q24 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q5) (@Tropic.Mag.leftMark q4 _ _ _ q8)) (@Tropic.checked q4 _ _ 7 rfl rfl)
                                    have q41 := fun (q1 : ¬Scale.Mod q2.G (Slot.mu s)) => have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) q1 q6 _ q36 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                      have q38 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q26) q37 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q39) :)
                                    exact Classical.byContradiction q41)
      have hbar : z.G.Mod z.bar := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toSettings
                                       let q3 := q2.bar
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.d z.toParams)) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                       have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q3 (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                       have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                            (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 2 (Tropic.Step.cost q5
                                         (Scale.v q2.h)) 7 rfl rfl
                                       have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                       have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                       have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                       let q12 := Tropic.Step.two q5
                                       have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                             (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 1
                                         (Scale.v q2.h) 7 rfl rfl
                                       have q14 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                       have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q8 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                                       have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                                       have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q16
                                       have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q7 _ q17
                                         (@Tropic.checked q5 _ _ 7 rfl rfl)
                                       have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                       have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                             (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 3
                                         (Scale.v q2.G) 7 rfl rfl
                                       have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                             (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 4 (Tropic.Step.cost q5
                                         (Scale.v q2.G)) 7 rfl rfl
                                       have q22 := Tropic.Mag.weak _ _ _ q12 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q14
                                       have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _ q22
                                       have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q23
                                       have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                             (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 0
                                         (Tropic.Step.one q5) 7 rfl rfl
                                       have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                          (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                       have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q20 q19 q7 _ q24 q26
                                       have q30 := fun (q1 : ¬Scale.Mod q2.G q3) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) q1 q7 _ (@Tropic.Mag.weak q5 _ _ _ q3 _
                                         (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) _ _ q25 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)))
                                         (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q29 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                                       exact Classical.byContradiction q30)
      have htwo : z.G.Mod (2 : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toSettings
                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.d z.toParams)) q2.bar q6) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                          have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                          have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) 1 2 7 rfl rfl
                                          have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) 0 q6 7 rfl rfl
                                          have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Tropic.Op.castRow q5 2)
                                          have q13 := Tropic.Lin.ofZero q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1)
                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q12)
                                          have q15 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                                          have q17 := fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) 2 q6) => have q14 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                            (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q9) 2 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q14) 0
                                                                                                     (@Tropic.checked q5 _ _ 7 rfl rfl) q15 :)
                                          have q19 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                          have q21 := fun (q1 : ¬Scale.Mod q2.G 2) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.v q2.G) 2 q6 q1) (Tropic.Mag.twoMark q5
                                            (Scale.v q2.G)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q10 q1 q8 _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
                                          exact Classical.byContradiction q21)
      have small : 2 * z.G.res s.mu ≤ z.B := by
        rw [← Scale.res_ofNat (G := z.G) 2, ← Scale.res_mul htwo hμ]
        exact (Scale.res_le_iff (htwo.mul hμ) hbar).mpr (by
          (set_option backward.isDefEq.respectTransparency false in
           let q2 := z.toParams
           let q3 := q2.toSettings
           let q4 := Scale.v q3.G
           have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           let q6 := q3.bar
           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
           let q9 := Tropic.Step.one q8
           have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q6 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
           have q11 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q6 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
           let q13 := Tropic.Step.zero q8
           have q15 := fun (q12 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q13 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q8 (Slot.t s) true q12)
           let q17 := HB.ell (Slot.I s)
           have q19 := fun (q16 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q13 q17) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q8 q17 true q16)
           have q20 := Tropic.Step.prod_nz q8 (Slot.t s) q17 (Slot.t s * Slot.ell s) rfl q15 q19
           let q21 := Params.slotCap q2
           let q22 := Params.floorWide q2
           let q23 := Scale.v (Params.d q2)
           let q24 := 2 * Slot.mu s - q6
           let q25 := max q24 0
           let q26 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q6) fun h => Slot.t s)) (Tropic.fork q8 3 (fun h => q17)
                                              (Tropic.fork q8 4 (fun h => Slot.t s * Slot.ell s) fun h => Tropic.Step.cost q8 q21))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q21) (Tropic.fork q8 7 (fun h => Scale.v
                                              (Scale.of 2 Scale.instBot._proof_1)) fun h => q22)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q22) (Tropic.fork q8 10 (fun h => q23) fun h => Tropic.Step.cost q8 q23)))) (Tropic.fork q8 17
             (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => 2) (Tropic.fork q8 13 (fun h => Tropic.Op.sub q8 q9 q17) fun h => Tropic.Op.sub q8 (Scale.v ⊥) 2)) (Tropic.fork q8 15 (fun h => Scale.v ⊥) (Tropic.fork q8 16 (fun h =>
             Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => 2 * Slot.mu s))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Tropic.Op.sub q8 q25 q24) fun h => q25))
             (Tropic.fork q8 21 (fun h => Tropic.Op.sub q8 q25 q13) (Tropic.fork q8 22 (fun h => q13) fun h => Tropic.Op.sub q8 (Slot.t s) q21)))) }
           have q27 := Tropic.spot_intro q8 q26 4 (Slot.t s * Slot.ell s) 23 rfl rfl
           have q28 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
           have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q26 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q8 q26 3 q17 23 rfl rfl) _ _ q27 q28 q20
           have q30 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 q23 q21) q22) _ q29
           have q31 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q26 5 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 _ q23 q21 (@Tropic.Mag.leftMark q8 _ _ q22 (@Tropic.Mag.rootMark q8 _)))
           have q32 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q21 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
           let q33 := Tropic.Step.two q8
           have q34 := Tropic.spot_intro q8 q26 5 (Tropic.Step.cost q8 q21) 23 rfl rfl
           have q35 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q23 q21) q22)
           have q36 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q8 q26 6 q21 23 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q8 q21) (Tropic.Step.cmp_z _ _ _ _ q32) q35
           have q37 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q31 _ q36)
           have q38 := Tropic.spot_intro q8 q26 7 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
           have q40 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q26 12 2 23 rfl rfl) _ _ (Tropic.spot_intro q8 q26 0 q9 23 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
           have q41 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 13 _ 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q26 3 q17 23 rfl rfl) q9 _
             (Tropic.spot_intro q8 q26 0 q9 23 rfl rfl) (@Tropic.Op.subRow q8 q9 q17))) 2
           have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 14 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q26 12 2 23 rfl rfl) _ _
             (@Tropic.spot_intro q8 q26 15 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 16 _ 23 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q8 q26 15 _ 23 rfl rfl)
             (@Tropic.Op.subRow q8 _ _))
           have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41) _ q42
           have q46 := fun (q44 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q9 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q8 q17 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q9 q17) (@Tropic.Step.sign_cover q8 _ q44))
           have q47 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q26 13 _ 23 rfl rfl) (Classical.byContradiction q46)
           have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q47 2
           have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q43) _ q48
           have q50 := Tropic.spot_intro q8 q26 14 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 23 rfl rfl
           have q51 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
           have q52 := Tropic.spot_intro q8 q26 16 (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
           have q53 := Tropic.Op.eqSub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
           have q54 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q53 rfl
           have q55 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q52 (Tropic.Step.of_zero _ _ true q54)
           have q59 := fun (q39 : ¬Tropic.Promo q8 true q17 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14))
             (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q50 q51) _ q56 :); (Tropic.Lin.finish q8 q26 true q17 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q8 q26 3 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2)))
                                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot
                                                                      (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
                                                                      (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 23 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))))
                                                                      (Tropic.Lin.plus _ _ _ _ _ q49 _ q57) 1 (@Tropic.checked q8 q26 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q13 q17) (HB.ell_pos (Slot.I s))) :)
           have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
           have q61 := Tropic.Mag.weak _ _ _ q33 _ _ q38 _ _ (Tropic.spot_intro q8 q26 0 q9 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q33 _ _ q60 q19) q35
           have q62 := Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.weak q8 q26 _ q33 q17 _ (Tropic.spot_intro q8 q26 3 q17 23 rfl rfl) _ _ q38 q60 q19 q35)
           have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 q24 _ (@Tropic.spot_intro q8 q26 18 q24 23 rfl rfl) q6 _ (Tropic.spot_intro q8 q26 1 q6 23 rfl rfl) _ _
             (@Tropic.spot_intro q8 q26 17 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ q6))) _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 19 _ 23 rfl rfl) q24 _ (@Tropic.spot_intro q8 q26 18 q24 23 rfl rfl) q25 _
             (@Tropic.spot_intro q8 q26 20 q25 23 rfl rfl) (@Tropic.Op.subRow q8 q25 q24))
           have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.rscale q8 q26 _ _ (@Tropic.spot_intro q8 q26 17 _ 23 rfl rfl) _ _ q27 1 2 (@Tropic.Op.scaleMul q8 _ _ _ 1 2 rfl (Tropic.Op.castRow q8 2)))) _ q64
           have q69 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 21 _ 23 rfl rfl) q13 _ (@Tropic.spot_intro q8 q26 22 q13 23 rfl rfl) q25 _
             (Tropic.spot_intro q8 q26 20 q25 23 rfl rfl) (@Tropic.Op.subRow q8 q25 q13)))
           have q70 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
           have q71 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q8 q26 22 q13 23 rfl rfl) q70
           have q72 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q8 q26 21 _ 23 rfl rfl) (Tropic.Op.maxY q8 q24 q13)
           have q73 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 22)) q71 (Tropic.Pack.spot (Nat.pow 23 21)) q72
           have q75 := fun (q68 : ¬Tropic.Good q8 true false q25) => Tropic.Lin.finish q8 q26 true q25 false (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.spot_intro q8 q26 20 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22))
             (Tropic.Pack.spot (Nat.pow 23 21)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q73) 0 (@Tropic.checked q8 q26 _ 23 rfl rfl) q68
           have q76 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q8 q26 20 q25 23 rfl rfl) (Classical.byContradiction q75)
           have q78 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
           have q79 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q8 q26 22 q13 23 rfl rfl) q78
           have q80 := Tropic.spot_intro q8 q26 21 (Tropic.Op.sub q8 q25 q13) 23 rfl rfl
           have q95 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
           have q96 := @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 q13 q6) q95
           have q102 := Tropic.spot_intro q8 q26 23 (Tropic.Op.sub q8 (Slot.t s) q21) 23 rfl rfl
           have q103 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q21)) (Tropic.Op.leSub q8 (Slot.t s) q21) (@And.right _ _ (@And.right _ _ hs))
           have q104 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q102 q103
           have q108 := fun (q100 : ¬Tropic.Promo q8 true (Slot.t s) q21) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q26 6 q21 23 rfl rfl) q100 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 23 6))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q26 _ _ _ (@Tropic.Lin.radd q8 q26 _ _
             (@Tropic.spot_intro q8 q26 23 _ 23 rfl rfl) q21 _ (Tropic.spot_intro q8 q26 6 q21 23 rfl rfl) _ _ (Tropic.spot_intro q8 q26 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q8 _ q21))) _ q105 :);
             (Tropic.Lin.finish q8 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q8 q26 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23))
                (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))) q106 0
                (@Tropic.checked q8 q26 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q13 (Slot.t s)) (Slot.t_pos s)) :)
           have q109 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108)
           have q110 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q8 q26 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q8 q26 6 q21 23 rfl rfl) q109 q15 q35
           have q113 := @Iff.mp _ (¬Tropic.Cmp q8 q21 q22 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
           have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q26 _ q22 _ (@Tropic.spot_intro q8 q26 9 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q22 (@Tropic.Mag.rootMark q8 _))) _ (@Tropic.Mag.weak q8 q26 _ q33 q22 _
             (Tropic.spot_intro q8 q26 8 q22 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 9 _ 23 rfl rfl) (@Tropic.Step.cost_lb q8 q22) (@Tropic.Step.cmp_z q8 q21 q22 q9 q113) q35)
           have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q26 _ _ (@Tropic.Mag.ofOne q8 q26 _ (Tropic.spot_intro q8 q26 0 q9 23 rfl rfl))) _ q114
           have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q26 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q26 8 q22 23 rfl rfl) q113 q11 _ q115 (@Tropic.checked q8 q26 _ 23 rfl rfl)
           have q117 := @Iff.mp _ (¬Tropic.Cmp q8 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
           have q118 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q26 11 _ 23 rfl rfl) (@Tropic.Mag.leftMark q8 _ q23 q21 (@Tropic.Mag.leftMark q8 _ _ q22 (@Tropic.Mag.rootMark q8 _)))
           have q119 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q23 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
           have q120 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q8 q26 10 q23 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q119) q35
           have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q26 _ _ (@Tropic.Mag.ofOne q8 q26 _ (Tropic.spot_intro q8 q26 0 q9 23 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q118 _ q120)
           have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q26 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q26 10 q23 23 rfl rfl) q117 q11 _ q121 (@Tropic.checked q8 q26 _ 23 rfl rfl)
           have q124 := fun (q1 : ¬AlmostLE q4 (2 * Slot.mu s) q6) => have q86 := (fun (q85 : ¬Tropic.Cmp q8 q4 q9 q25) => q1 (@Iff.mpr _ _ (@Iff.refl _) q85) :); have q89 := (fun (q84 : Tropic.Good q8 true true q25) =>
             have q87 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q75) q84 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q11 q87 :) :); have q91 := (fun (q77 : ¬Tropic.Good q8 false false
             (Tropic.Op.sub q8 q25 q24)) => have q81 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q25 q13) true (Tropic.Op.maxComp q8 q24 q13 q77) :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 23 22))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q80 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q26 _ q25 _ (@Tropic.Lin.radd q8 q26 _ _
             (@Tropic.spot_intro q8 q26 21 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q8 q26 22 q13 23 rfl rfl) q25 _ (Tropic.spot_intro q8 q26 20 q25 23 rfl rfl) (@Tropic.Op.subRow q8 q25 q13))) _ q82 :);
             (Tropic.Lin.finish q8 q26 true q25 true (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.spot_intro q8 q26 20 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot
             (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) q83 0
             (@Tropic.checked q8 q26 _ 23 rfl rfl) q89 :) :); have q92 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q91) :); have q93 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q8 q26 19 _ 23 rfl rfl) q92 :);
             have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 20)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q93 :); have q98 := (fun (q63 : ¬Tropic.Cmp q8 q33 q6 (Slot.t s * Slot.ell s)) =>
             have q66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q63) 2 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
             (Tropic.Lin.ofZero _ _ true q6 _ q65) _ q66 :); (Tropic.Lin.finish q8 q26 true q6 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q8 q26 1 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
             (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q94) 0 (@Tropic.checked q8 q26 _ 23 rfl rfl) q96 :) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q8 q26 1 q6 23 rfl rfl) _ _ q27 (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q10) q35 :); have q111 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q99 _ q110) :);
             have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q6 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q11 _
             (Tropic.Mag.plus _ _ _ _ q37 _ q111) (@Tropic.checked q8 q26 _ 23 rfl rfl) :); have q123 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q112 q116) q122 :); (Tropic.Mag.finish _ _ q123 :)
           exact Classical.byContradiction q124))
      apply mul_le_mul_of_nonneg_left _ b.amount_nonneg
      calc
        (2 * z.B) * z.G.res s.mu = z.B * (2 * z.G.res s.mu) := by ring
        _ ≤ z.B ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_left small z.B_pos.le
    have i := (b.paper.tray s p 0 m).dim_le
    rw [b.ledger hs hp,abs_le]
    rw [(b.double_free hs hp).dim] at d i
    constructor <;> linarith only [d,i,(b.paper.tray s p 0 m).dim_nonneg]
  · change |b.flood s p m| ≤ _
    rw [flood,if_neg h,abs_zero]
    exact mul_nonneg b.amount_nonneg (sq_nonneg _)

private theorem onto_zero {G : Scale} {κ : Sig G} {C : HX G κ}
    {X Y : C.Obj} (f : X ⟶ₕ Y) (e : Y.dim = 0) : f.Surjective :=
  Hom.surjective_iff_dim_le_rank.mpr (e.trans_le f.range.dim_nonneg)

theorem total : Total b.paper where
  ey₂_all s p := by
    by_cases h : z.Live s ∧ z.Has p
    · exact (b.scope h.1 h.2 b.paper.wide_floor).1
    · apply onto_zero
      change (b.hot₂ s p).dim = 0
      rw [hot₂,y₂Tab,if_neg h]
      exact dim_empty
  pour_all {s} hs p m := by
    by_cases h : z.Has p
    · exact (b.wraps hs h 0 m).onto
    · apply onto_zero
      change z.Live s at hs
      change (b.hot s p m).dim = 0
      rw [hot,yTab,if_pos hs,if_neg h]
      exact dim_empty
  lo_all s t p := by
    by_cases h : z.Wraps s t p
    · obtain ⟨k,i⟩ := h
      exact (b.sends_lo ⟨k,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
    · apply onto_zero
      change (b.lens s t p).dim = 0
      rw [lens,lensTab,if_neg h]
      exact dim_empty
  cost_all := b.fee_bound

end Span

end OAI.NumberTheory.RankCircuits.Square
