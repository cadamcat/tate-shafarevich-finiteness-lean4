-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Zoom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

@[scoped simp] theorem ne_mem {A : NSA.Obj.{0}} (i : A) : i ∉ (∅ : HFinset A) := by
  (suffices q0 : ∀ {x3 : Type}, ∀ (x4 : x3), @Not (@Membership.mem x3 (Finset x3) _ ∅ x4) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.instEmptyCollectionEl._proof_1 A) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ ∅ _ (fun i => ∅) q7 q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) A _ i _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); have q14 := (Transfer.finish _ _
        (Transfer.tr_not _ _ q11) q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.discharge _ _ _ _ _ q3 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
      exact Transfer.doneClose _ _ q18); clear A i; intro A i); simp

namespace Winner
variable {f : File} (w : Winner V f)

theorem zoom_bound (S x) : (w.zoom S x).Within (-w.gain) w.gain := by
  exact ((w.raw.unit S x).scale _ w.mg).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                  let q4 := Tropic.Step.one q3
                                                  have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h =>
                                                                                       Tropic.Step.zero q3) fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w) (max
                                                    (gain w) 0 * 0)) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) 0 (-gain w) 15 rfl rfl
                                                  have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h =>
                                                                                       Tropic.Step.zero q3) fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w) (max
                                                    (gain w) 0 * 0)) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) 1 (gain w) 15 rfl rfl
                                                  have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h =>
                                                                                       Tropic.Step.zero q3) fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w) (max
                                                    (gain w) 0 * 0)) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) 2 (Tropic.Step.zero q3) 15 rfl rfl
                                                  have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 (gain w))
                                                  have q9 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h =>
                                                                                       Tropic.Step.zero q3) fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w) (max
                                                    (gain w) 0 * 0)) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) 3 (max (gain w) 0 * 0) 15 rfl rfl
                                                  have q10 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h =>
                                                                                        Tropic.Step.zero q3) fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w)
                                                    (max (gain w) 0 * 0)) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) 4 (max (gain w) 0) 15 rfl rfl
                                                  have q11 := Tropic.Op.flipMul q3 (max (gain w) 0) (Tropic.Step.zero q3) (max (gain w) 0 * 0) rfl
                                                  have q12 := Tropic.Op.scaleMul _ _ _ _ _ _ q11 (Tropic.Op.zeroRow q3)
                                                  have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ q12)
                                                  have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ q9 _ _ q5 (@Tropic.Op.subRow q3 _ _))) _
                                                    (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) _ _ q6 q4 _ (@Tropic.spot_intro q3 _ 7 q4 15 rfl rfl) (@Tropic.Op.subRow q3 q4 _))
                                                  have q15 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                                  have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                  have q17 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Tropic.Step.of_zero _ _ true q16)
                                                  have q18 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q17
                                                  have q22 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h =>
                                                                                        Tropic.Step.zero q3) fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w)
                                                    (max (gain w) 0 * 0)) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) 5 (Tropic.Op.sub q3 (-gain w) (max (gain w) 0 * 0)) 15 rfl rfl
                                                  have q24 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h =>
                                                                                        Tropic.Step.zero q3) fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w)
                                                    (max (gain w) 0 * 0)) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) 6 (Tropic.Op.sub q3 q4 (gain w)) 15 rfl rfl
                                                  have q25 := @Iff.mp (1 ≤ gain w) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (gain w))) (Tropic.Op.leSub q3 q4 (gain w)) (And.left (@high G κ C V f w))
                                                  have q28 := fun (q1 : ¬-gain w ≤ max (gain w) 0 * 0) => have q21 := (fun (q19 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (-gain w) (max (gain w) 0 * 0))) => q1 (@Iff.mpr _ _
                                                    (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q19)) :); have q23 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 (Classical.byContradiction q21) :); have q26 := (Tropic.Lin.plus _ _ _ _
                                                    (Tropic.Pack.spot (Nat.pow 15 5)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q24 q25) :);
                                                    (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -gain w) fun h => gain w) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3)
                                                                               fun h => max (gain w) 0 * 0)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max (gain w) 0) fun h => Tropic.Op.sub q3 (-gain w) (max (gain w) 0 * 0))
                                                       (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (gain w)) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 15 7)) (@Tropic.spot_intro _ _ 7 _ 15 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                       (Nat.pow 15 4)) 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 15 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                  exact Classical.byContradiction q28)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                             let q2 := max (gain w) 0
                                                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                             let q5 := Tropic.Step.zero q4
                                                                                             let q6 := Tropic.Op.sub q4 (q2 * 1) (gain w)
                                                                                             let q7 := Tropic.Step.one q4
                                                                                             let q8 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q5) fun h =>
                                                                                                                               q5) (Tropic.fork q4 2 (fun h => q2) fun h => q2 * 1)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q6) fun h =>
                                                                                               gain w) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q7 (gain w)) (Tropic.fork q4 7 (fun h => q7) fun h => Tropic.Op.sub q4 q2 (gain w)))) }
                                                                                             have q9 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q4 q2 q7 (q2 * 1) rfl) (Tropic.Op.oneRow q4)
                                                                                             have q10 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q8 3 (q2 * 1) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q2 17 rfl rfl) _ _ q9
                                                                                             have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q8 0 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q5 17 rfl rfl) _ _
                                                                                               (Tropic.spot_intro q4 q8 2 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 q5)
                                                                                             have q12 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                                                             have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q6 _ (@Tropic.spot_intro q4 q8 4 q6 17 rfl rfl) _ _
                                                                                               (@Tropic.spot_intro q4 q8 5 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 (q2 * 1) 17 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _
                                                                                               (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 5 _ 17 rfl rfl) q7 _
                                                                                               (@Tropic.spot_intro q4 q8 7 q7 17 rfl rfl) (@Tropic.Op.subRow q4 q7 _))
                                                                                             have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                                                             have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                                                                             have q16 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 1 q5 17 rfl rfl) q15
                                                                                             have q17 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q16
                                                                                             have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q6 _
                                                                                               (Tropic.spot_intro q4 q8 4 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 5 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 (q2 * 1) 17 rfl rfl)
                                                                                               (@Tropic.Op.subRow q4 _ _)))
                                                                                             have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 8 _ 17 rfl rfl) _ _
                                                                                               (@Tropic.spot_intro q4 q8 5 _ 17 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 2 q2 17 rfl rfl) (@Tropic.Op.subRow q4 q2 _)) _ q19
                                                                                             have q37 := Tropic.spot_intro q4 q8 6 (Tropic.Op.sub q4 q7 (gain w)) 17 rfl rfl
                                                                                             have q38 := @Iff.mp (1 ≤ gain w) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (gain w))) (Tropic.Op.leSub q4 q7 (gain w)) (And.left
                                                                                               (@high G κ C V f w))
                                                                                             have q42 := fun (q1 : ¬q2 * 1 ≤ gain w) => have q24 := (fun (q23 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _
                                                                                               (@Tropic.Op.leSub q4 _ _) q23) :); have q26 := (fun (q18 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 (Tropic.Op.sub q4 q2 (gain w))) =>
                                                                                               have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q8 8 _ 17 rfl rfl) q18 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                                                                                               (Tropic.Lin.ofZero _ _ true q6 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q21 :); (Tropic.Lin.finish q4 q8 true q6 true
                                                                                               (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q4 q8 4 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))
                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 1) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 17 8)))) q22 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q24 :) :); have q29 := (fun (q27 : Tropic.Good q4 false false q6) =>
                                                                                               have q28 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (@Tropic.Op.leSub q4 _ _) (Tropic.Step.of_zero _ _ true q27) :); (q1 q28 :) :);
                                                                                               have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 :); have q31 := (Tropic.Step.of_zero _
                                                                                               (Tropic.Op.sub q4 q2 q5) true (Tropic.Op.maxComp q4 (gain w) q5 q30) :); have q32 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                                                                               (@Tropic.spot_intro q4 q8 0 _ 17 rfl rfl) q31 :); have q35 := (fun (q33 : ¬Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _
                                                                                               (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 q6 q33)) :); have q36 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                                                                               (Tropic.spot_intro q4 q8 4 q6 17 rfl rfl) (Classical.byContradiction q35) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                               (Nat.pow 17 4)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q37 q38) :);
                                                                                               have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q32 _ q39 :);
                                                                                               (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 17 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 1))))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 17 6)))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q40) 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                             exact Classical.byContradiction q42))

theorem zoom_reads (S x y) (h : ∀ r i, i ∈ S → x r i = y r i) :
    w.zoom S x = w.zoom S y := by unfold zoom; rw [w.raw.reads S x y h]

theorem zoom_d2 (S T) (p : Vertex → Vertex) (l : Legal p) :
    d2 (w.zoom S) (fun x => w.zoom T (p x)) =
        w.ampR^2 * d2 (w.Z S) (fun x => w.Z T (p x)) := by
  have lz : Legal w.Z := w.raw.legal
  have n : 0 ≤ G.res w.gain := zero_le_one.trans w.size.1
  unfold zoom d2; (suffices q0 : ∀ (i : NSA.Obj.El Vertex), e ((fun x => Flag.scale (w.Z S x) (gain w) (mg w)) i) ((fun x => Flag.scale (w.Z T (p x)) (gain w) (mg w)) i) = ampR w ^ 2 * e (w.Z S i) ((fun x => w.Z T (p x)) i) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Vertex) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
                        (@Flag.legal_scale G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app (lz q1) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q1) :); have q7 := (@legal_auto _ _ _
                        (NSA.instAllLegalEl (fixed ℝ)) (gain w) q1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q5 (Plot.app q6 q3)) q7) (fun (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w) (@plot_proof q1 _ (fun
                        (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w)) :); have q10 := (Plot.app (lz q1) (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q1) :); have q11 := (Plot.app (Plot.app q5 (Plot.app q10 (Plot.app (l q1) q3))) q7 :);
                        have q12 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w) (@plot_proof q1 _ (fun (q8 : NSA.Obj.El q1.obj) => @mg G κ C V f w)) :); (Plot.app (Plot.app q4 q9) q12 :)
                      have q14 := @mg G κ C V f w
                      have q15 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e
                        (Flag.scale (w.Z S i) (gain w) q14) (Flag.scale (w.Z T (p i)) (gain w) q14)) q13
                      have q16 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                      have q17 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                      have q18 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q17)
                      have q19 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q16 q18)
                      have q20 := @instHFiniteOfTestable _ q19
                      have q21 := @tape_nonempty Col Row
                      let q22 := HDist.measure (HDist.unif Vertex)
                      have q23 := @HMeasure.slim_of_testable _ q22 q19
                      have q24 := @instModMassMeasure Vertex G (HDist.unif Vertex)
                      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q22) (fun i => e (Flag.scale (w.Z S i) (gain w) q14) (Flag.scale (w.Z T (p i)) (gain w) q14)) q15
                      have q34 := fun (q26 : Probe) (q27 : NSA.Obj.El q26.obj → NSA.Obj.El Vertex) (q28 : Plot q27) => have q29 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q26 :); have q30 := (@legal_auto _ _ _
                        (NSA.instAllLegalEl Mask) S q26 :); have q31 := (Plot.app (Plot.app (@legal_e G κ C q26) q29) (Plot.app (Plot.app (lz q26) q30) q28) :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q26 :);
                        have q33 := (Plot.app (Plot.app (lz q26) q32) (Plot.app (l q26) q28) :); (Plot.app q31 q33 :)
                      have q35 := @legal_fun (NSA.Obj.El Vertex) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Vertex) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e
                        (w.Z S i) (w.Z T (p i))) q34
                      have q36 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Vertex) ravg (instSummatorRElReval q22) (fun i => e (w.Z S i) (w.Z T (p i))) q35
                      have q37 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q23 q24 _ (@instSupportSupp Vertex q22)
                      have q38 := @Scale.instIsStrictOrderedRingR G
                      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q25 (Sums.mul_left _ (ampR w ^ 2 :) q36) True.intro q0)); intro i
  simp only [e, Flag.d_def, Flag.finePt_scale,Arena.Pt.d_smul,
    max_eq_left n,mul_pow,ampR]

theorem zoom_perm {S} (m : S ⊆ deck) (p) (h : Local p deck) :
    Small water w.mass (d2 (w.zoom S) (fun x => w.zoom (himage p S) (ren p x))) := by
  have lz : Legal w.Z := w.raw.legal
  rw [zoom_d2 (l := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape Col Row) (Tape Col Row)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape Col Row)) (Tape Col Row)) (ren p)) J) ‹Plot x›)) _ _ _ (ren p)];
    exact w.damp (d2_nn (lx := by exact fun I => Plot.app (lz I) (legal_auto S I)) (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (lz J) (legal_auto (himage p S) J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape Col Row) (Tape Col Row)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape Col Row)) (Tape Col Row)) (ren p)) J) ‹Plot x›)))) (w.raw.perm S m p h)

theorem zoom_gate {S} (m : S ⊆ deck) (c) (h : Focus (f c) S) :
    Small water w.mass (cost (w.zoom S) (align (f c))) := by
  have lz : Legal w.Z := w.raw.legal
  change Small _ _ (d2 _ _)
  rw [zoom_d2 (l := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape Col Row) (Tape Col Row)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape Col Row)) (Tape Col Row)) (align (ieval f c))) J) ‹Plot x›)) _ _ _
    (align (f c))]
  exact w.damp (d2_nn (lx := by exact fun I => Plot.app (lz I) (legal_auto S I)) (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (lz J) (legal_auto S J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape Col Row) (Tape Col Row)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape Col Row)) (Tape Col Row)) (align (ieval f c))) J) ‹Plot x›)))) (w.raw.gate S m c h)

theorem zoom_rect {a b c d} (da : a ⊆ deck) (db : b ⊆ deck) (dc : c ⊆ deck) (dd : d ⊆ deck)
    (h : Rect a b c d) :
    Small water w.mass (gap (w.zoom a) (w.zoom b) (w.zoom c) (w.zoom d)) := by
  have lz : Legal w.Z := w.raw.legal
  have m := w.damp (gap_nn (lx := by exact fun I => Plot.app (lz I) (legal_auto a I)) (ly := by exact fun I => Plot.app (lz I) (legal_auto b I)) (lz := by exact fun I => Plot.app (lz I) (legal_auto c I))
    (lw := by exact fun I => Plot.app (lz I) (legal_auto d I))) (w.raw.rect a b c d da db dc dd h)
  unfold gap at *
  simpa only [w.zoom_d2 (l := by exact fun I => plot_fun fun J r x a => ‹Plot x›) _ _ (fun x => x),mul_sub,mul_add] using m

theorem zoom_loud {S} (m : S ⊆ deck) (k : HFinset.card S = HFinset.card w.S) :
    ¬ Small (QS 0) w.mass (ex (w.zoom S) (w.zoom ∅) 1) := by
  obtain ⟨p,e,_,l⟩ := Kayak.shift w.S ∅ S ∅ (by intro; simp) (by intro; simp) k.symm rfl
  have s := w.zoom_perm w.subset p (by
    intro i n; exact l i (fun h => n (w.subset h)) (by simp) (fun h => n (m h)) (by simp))
  rw [e] at s
  have lz : Legal w.zoom := w.legal_zoom
  have b := ex_tri (lx := by exact fun I => Plot.app (lz I) (legal_auto w.S I)) (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (lz J) (legal_auto S J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape Col Row) (Tape Col Row)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape Col Row)) (Tape Col Row)) (ren p)) J) ‹Plot x›))) (lz := by exact fun I => Plot.app (lz I) (legal_auto ∅ I)) (w.zoom w.S) (fun x =>
    w.zoom S (ren p x)) (w.zoom ∅) 0 1
  have q : ex (fun x => w.zoom S (ren p x)) (w.zoom ∅) 1 = ex (w.zoom S) (w.zoom ∅) 1 := by
    unfold ex; conv_rhs => rw [← ravg_equiv (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J) (legal_auto V J)) (Plot.app (Plot.app (lz J) (legal_auto S J)) ‹Plot x›)) (Plot.app
                                                        (Plot.app (lz J) (legal_auto ∅ J)) ‹Plot x›)) (legal_auto 1 J)) (ren p) _]
    (suffices q0 : ∀ (i : NSA.Obj.El (Tape Col Row)), Flag.excess ((fun x => zoom w S (HEquiv.eval (ren p) x)) i) (zoom w ∅ i) 1 = Flag.excess (zoom w S (HEquiv.eval (ren p) i)) (zoom w ∅ (HEquiv.eval (ren p) i)) 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q3 := Tape Col Row
        have q9 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        let q10 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q3 q3) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty q3) q3) (ren p)
        have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app (lz q1)
          (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q1) :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 q3 q3 (ren p) (q2 q7) :); have q11 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2)
          (@legal_auto _ _ _ q9 q10 q1) q4 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q6 (fun i => HEquiv.eval (ren p) (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q13 := (Plot.app (lz q1) (@legal_auto _ _ _
          (NSA.instAllLegalEl Mask) ∅ q1) :); (Plot.app (Plot.app (Plot.app q5 q12) (Plot.app q13 q4)) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q1) :)
        have q16 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (zoom w S
          (HEquiv.eval (ren p) i)) (zoom w ∅ i) 1) q15
        have q17 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
        have q18 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q19 := @instHFiniteArr _ _ q17 q18
        have q20 := @tape_nonempty Col Row
        let q21 := HDist.measure (HDist.unif q3)
        have q22 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q23 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q24 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q23)
        have q25 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q22 q24)
        have q26 := @HMeasure.slim_of_testable _ q21 q25
        have q27 := @instModMassMeasure q3 G (HDist.unif q3)
        have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q21) (fun i => Flag.excess (zoom w S (HEquiv.eval (ren p) i)) (zoom w ∅ i) 1) q16
        have q42 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El q3) (q31 : Plot q30) => have q32 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q29 :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q29 :);
          have q35 := (fun (q34 : NSA.Obj.El q29.obj) => @HEquiv.eval._proof_1 q3 q3 (ren p) (q30 q34) :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q9 q10 q29) q31 :);
          have q37 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (lz q29) q33) (fun i => HEquiv.eval (ren p) (q30 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q36) :); have q38 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q29) q32) q37 :);
          have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) ∅ q29 :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (lz q29) q39) (fun i => HEquiv.eval (ren p) (q30 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q36) :);
          (Plot.app (Plot.app q38 q40) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q29) :)
        have q43 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (zoom w S
          (HEquiv.eval (ren p) i)) (zoom w ∅ (HEquiv.eval (ren p) i)) 1) q42
        have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q21) (fun i => Flag.excess (zoom w S (HEquiv.eval (ren p) i)) (zoom w ∅ (HEquiv.eval (ren p) i)) 1) q43
        have q45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q26 q27 _ (@instSupportSupp q3 q21)
        have q46 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q28 q44 True.intro q0)); intro i; rw [w.zoom_reads ∅ i (ren p i) (by simp)]
  rw [q,zero_add,zoom_win,ex_zero] at b
  unfold Small water at *
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have qq3 := @instHFiniteArr _ _ (instHFiniteHFin cols) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have qq4 := @instHFiniteArr _ _ qq2 qq3
   have qq5 := @tape_nonempty Col Row
   let qq6 := ex (zoom w S) (zoom w ∅) 1
   let qq7 := Scale.R.val (qq6 / mass w)
   let qq9 := Scale.v (QS 0)
   have qq11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq11 }
   let qq13 := Scale.R.val qq6
   let qq14 := Scale.R.val (mass w)
   let qq15 := qq13 / qq14
   have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq19 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) qq13
   have qq20 := Tropic.Op.scaleMul qq12 2 qq13 qq19 1 2 rfl (Tropic.Op.castRow qq12 2)
   let qq21 := Tropic.Op.inv qq12 qq14
   have qq22 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have qq23 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have qq24 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ qq23)
   have qq25 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq22 qq24)
   let qq26 := Scale.R.val (d2 (zoom w w.S) fun x => zoom w S (HEquiv.eval (ren p) x))
   let qq27 := @Tropic.Basis.mk qq12 (nat_lit 15) (@Tropic.fork qq12 (nat_lit 4) (Tropic.fork qq12 1 (Tropic.fork qq12 0 (fun h => qq15) fun h => Tropic.Step.one qq12) (Tropic.fork qq12 2 (fun h => qq14) (Tropic.fork qq12 3 (fun h => qq21)
     fun h => qq13))) (@Tropic.fork qq12 (nat_lit 7) (@Tropic.fork qq12 (nat_lit 5) (fun h => qq19) (@Tropic.fork qq12 (nat_lit 6) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 2) qq26) (fun h => qq26))) (Tropic.fork qq12 8 (fun h => Scale.R.val (2 * d2 (zoom w w.S) fun x => zoom w S (HEquiv.eval (ren p) x)) + Scale.R.val (2 * qq6)) (Tropic.fork qq12 9 (fun h => Tropic.Op.sub qq12 qq14
     (Scale.R.val (2 * d2 (zoom w w.S) fun x => zoom w S (HEquiv.eval (ren p) x)) + Scale.R.val (2 * qq6))) fun h => qq26 / qq14))))
   have qq28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq12 qq27 5 qq19 15 rfl rfl) _ _ (Tropic.spot_intro qq12 qq27 4 qq13 15 rfl rfl) _ _ qq20
   have qq29 := Tropic.Lin.ofZero _ _ true qq19 _ (Tropic.Lin.rzNeg _ _ _ qq28)
   have qq33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq12 qq27 _ (@Tropic.Lin.rscale qq12 qq27 _ _ (@Tropic.spot_intro qq12 qq27 6 _ 15 rfl rfl) qq26 _ (@Tropic.spot_intro qq12 qq27 7 qq26 15 rfl rfl) 1 2
     (@Tropic.Op.scaleMul qq12 _ qq26 _ 1 2 rfl (Tropic.Op.castRow qq12 2)))) _ (@Tropic.Lin.rzPlus qq12 qq27 _ (@Tropic.Lin.radd qq12 qq27 _ _ (@Tropic.spot_intro qq12 qq27 6 _ 15 rfl rfl) qq19 _
     (Tropic.spot_intro qq12 qq27 5 qq19 15 rfl rfl) _ _ (@Tropic.spot_intro qq12 qq27 8 _ 15 rfl rfl) rfl) _ (@Tropic.Lin.radd qq12 qq27 _ _ (@Tropic.spot_intro qq12 qq27 9 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro qq12 qq27 8 _ 15 rfl rfl) qq14 _ (Tropic.spot_intro qq12 qq27 2 qq14 15 rfl rfl) (@Tropic.Op.subRow qq12 qq14 _)))
   have qq35 := Tropic.spot_intro qq12 qq27 1 (Tropic.Step.one qq12) 15 rfl rfl
   have qq37 := Tropic.Op.ltNot qq12 (Tropic.Step.zero qq12) qq14
   have qq38 := Iff.mp (@RTrop.lt G 0 (mass w)) (@And.left _ _ (@And.right _ _ (@size G κ C V f w)))
   have qq39 := Tropic.Step.inv_good qq12 qq14 qq21 rfl true true
   have qq40 := Tropic.Step.inv_good qq12 qq14 qq21 rfl false false
   have qq43 := fun (qq36 : Tropic.Good qq12 false false qq14) => have qq41 := (Iff.mp qq39 (Tropic.Step.of_zero _ _ true (Iff.mpr qq40 qq36)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq14) (¬Tropic.Good qq12 true true qq14) qq37 qq38 qq41 :)
   let qq44 := Tropic.Step.two qq12
   have qq48 := fun (qq46 : Tropic.Good qq12 false false qq21) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq14) (¬Tropic.Good qq12 true true qq14) qq37 qq38 (@Iff.mp _ _ qq39 (@Tropic.Step.of_zero qq12 qq21 _ qq46))
   have qq50 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq35)
   have qq51 := Tropic.Mag.ofUnit _ _ (Scale.v (QS 509999990)) _ qq50
   have qq52 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq12 qq27 2 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq12 qq27 3 qq21 15 rfl rfl) rfl qq43
   have qq53 := Tropic.Mag.ofUnit _ _ (Scale.v (QS 509999990)) _ qq52
   have qq58 := fun (qq34 : Tropic.Promo qq12 true qq14 qq26) => have qq45 := (Tropic.Step.cmp_link _ qq44 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq34) qq43 :); have qq49 := (Tropic.Step.prod_nz _ qq26 _ (qq26 / qq14)
     (Tropic.Op.divRow qq12 qq26 qq14) qq45 qq48 :); have qq54 := (Tropic.Mag.ofUnit _ _ (Scale.v (QS 509999990)) _ (@Tropic.Mag.negUnit qq12 qq27 _ (@Tropic.Mag.ofMul qq12 qq27 qq26 _ (Tropic.spot_intro qq12 qq27 7 qq26 15 rfl rfl) qq21 _
     (Tropic.spot_intro qq12 qq27 3 qq21 15 rfl rfl) _ _ (@Tropic.spot_intro qq12 qq27 10 _ 15 rfl rfl) (Tropic.Op.divRow qq12 qq26 qq14) qq49)) :); have qq55 := (Tropic.Mag.weak _ _ _ qq44 _ _
     (Tropic.spot_intro qq12 qq27 2 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq12 qq27 7 qq26 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq34) qq43 (Tropic.Mag.twoMark qq12 (Scale.v (QS 509999990))) :); have qq56 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq51 _ qq53) _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq55) :); have qq57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq12 qq27 10 _ 15 rfl rfl) _ _ qq35 (@Iff.mp _ _ (@Iff.refl _) s) qq49 _ qq56
     (@Tropic.checked qq12 qq27 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq57 :)
   have qq59 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq12 qq27 7 qq26 15 rfl rfl) qq58
   have qq60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) qq59 2
   have qq61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq33) _ qq60
   have qq63 := Tropic.spot_intro qq12 qq27 9 (Tropic.Op.sub qq12 qq14 (Scale.R.val (2 * d2 (zoom w w.S) fun x => zoom w S (HEquiv.eval (ren p) x)) + Scale.R.val (2 * qq6))) 15 rfl rfl
   have qq64 := @Iff.mp (qq14 ≤ Scale.R.val ((2 * d2 (zoom w w.S) fun x => zoom w S (HEquiv.eval (ren p) x)) + 2 * qq6)) (Tropic.Good qq12 true true (Tropic.Op.sub qq12 qq14 (Scale.R.val (2 * d2 (zoom w w.S) fun x => zoom w S (HEquiv.eval
     (ren p) x)) + Scale.R.val (2 * qq6)))) (@Tropic.Op.leSub qq12 qq14 _) (@Iff.mp _ _ (@RTrop.le G _ _) b)
   have qq67 := fun (qq32 : ¬Tropic.Promo qq12 true qq14 qq19) => have qq62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq12 qq27 5 qq19 15 rfl rfl) qq32 :); have qq65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5))) qq62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq63 qq64) :);
     (Tropic.Lin.finish qq12 qq27 true qq14 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro qq12 qq27 2 qq14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
        (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))
        (Tropic.Lin.plus _ _ _ _ _ qq61 _ qq65) 0 (@Tropic.checked qq12 qq27 _ 15 rfl rfl) (@Iff.mp _ _ qq37 qq38) :)
   have qq68 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq67)
   have qq70 := fun (qq17 : ¬Tropic.Promo qq12 true qq19 qq13) => have qq30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq12 qq27 4 qq13 15 rfl rfl) qq17 :); have qq31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 4))) qq30 2 :); (Tropic.Lin.finish qq12 qq27 true qq19 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro qq12 _ 5 qq19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 4))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq31) 0 (@Tropic.checked qq12 qq27 _ 15 rfl rfl) qq68 :)
   have qq71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq70)
   have qq72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq67)
   have qq73 := Tropic.Step.cmp_link _ qq44 _ _ qq71 (Tropic.Step.cmp_link _ qq44 _ _ qq72 qq43)
   have qq74 := Tropic.Step.prod_nz _ qq13 _ qq15 (Tropic.Op.divRow qq12 qq13 qq14) qq73 qq48
   have qq75 := Tropic.Mag.ofUnit _ _ qq9 _ qq50
   have qq76 := Tropic.Mag.ofUnit _ _ qq9 _ qq52
   have qq77 := Tropic.Mag.ofUnit _ _ qq9 _ (@Tropic.Mag.negUnit qq12 qq27 _ (@Tropic.Mag.ofMul qq12 qq27 qq13 _ (Tropic.spot_intro qq12 qq27 4 qq13 15 rfl rfl) qq21 _ (Tropic.spot_intro qq12 qq27 3 qq21 15 rfl rfl) qq15 _
     (@Tropic.spot_intro qq12 qq27 0 qq15 15 rfl rfl) (Tropic.Op.divRow qq12 qq13 qq14) qq74))
   have qq78 := Tropic.Mag.plus _ _ _ _ qq77 _ (@Tropic.Mag.plus qq12 qq27 qq9 _ (@Tropic.Mag.weak qq12 qq27 qq9 qq44 qq14 _ (Tropic.spot_intro qq12 qq27 2 qq14 15 rfl rfl) qq19 _ (Tropic.spot_intro qq12 qq27 5 qq19 15 rfl rfl) qq72 qq43
     (@Tropic.Mag.twoMark qq12 qq9)) _ (@Tropic.Mag.weak qq12 qq27 qq9 qq44 qq19 _ (Tropic.spot_intro qq12 qq27 5 qq19 15 rfl rfl) qq13 _ (Tropic.spot_intro qq12 qq27 4 qq13 15 rfl rfl) qq71 (Tropic.Step.cmp_link _ qq44 _ _ qq72 qq43)
     (@Tropic.Mag.twoMark qq12 qq9)))
   have qq79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq75 _ qq76) _ qq78
   have qq81 := fun (qq1 : ¬¬Scale.Tiny (QS 0) qq7) => have qq10 := (fun (qq8 : ¬¬Grow qq9 1 qq7) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq8) :); have qq16 := (@Iff.mp _ (¬Tropic.Cmp qq12 qq9 (Tropic.Step.one qq12) qq15) (@Iff.refl _)
     (Classical.byContradiction qq10) :); have qq80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) qq16 qq74 _ qq79 (@Tropic.checked qq12 qq27 _ 15 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq80 :)
   exact Classical.byContradiction qq81)
