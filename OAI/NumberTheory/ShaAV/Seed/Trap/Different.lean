-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Transfer
import OAI.NumberTheory.ShaAV.Seed.Ram.Gauss

/-!
# A criterion for bounded different

We apply it later to the point given by subtracting a root from the local center.
In addition to separating the inertia conjugates, it suffices to separate
an entire annulus from our point, using tests multilinear in frames of
translates of multiples by integers. Indeed, if the different were too
large, `exists_continuation` would give approximate continuation in the
valuation ring with displacement in a specified range. Applying
`transfer` gives a corresponding displacement on X. Then a separating
test would violate polynomial compatibility of the approximate continuation.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

section Ring

variable (w : World) [Mist.Ultra w.v] {δ : ℝ}

set_option maxHeartbeats 4000000 in
/-- Thicken a relation at scale δ in the second coordinate (on integral elements). -/
private def thick (R : Subring (ℂ × ℂ)) (hδ : 0 ≤ δ) : Subring (ℂ × ℂ) where
  carrier := {v | w.v v.2 ≤ 1 ∧ ∃ z, (v.1, z) ∈ R ∧ w.v z ≤ 1 ∧ w.v (v.2 - z) ≤ δ}
  zero_mem' := ⟨by simp, 0, R.zero_mem, by simp, by simpa⟩
  one_mem' := ⟨by simp, 1, R.one_mem, by simp, by simpa⟩
  add_mem' := by
    rintro v u ⟨hv,z,hz,hz',h⟩ ⟨hu,t,ht,ht',k⟩
    refine ⟨?_, z+t, R.add_mem hz ht, by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          let q2 := DFunLike.coe (World.v w) (z + t)
                                          let q3 := Tropic.Step.one Mist.kit
                                          have q4 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                                          let q5 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                                          let q6 := DFunLike.coe (World.v w) z
                                          let q7 := DFunLike.coe (World.v w) t
                                          let q8 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                  Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)))) }
                                          have q9 := Tropic.spot_intro Mist.kit q8 1 (Real.log q3) 13 rfl rfl
                                          have q10 := Tropic.spot_intro Mist.kit q8 2 (Real.log q2) 13 rfl rfl
                                          have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q5 13 rfl rfl) _ _ q9 _ _ q10 q4
                                          have q12 := Tropic.spot_intro Mist.kit q8 4 (Real.log q6) 13 rfl rfl
                                          have q13 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
                                          have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 3 _ 13 rfl rfl) _ _ q9 _ _ q12 q13
                                          have q15 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
                                          have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 5 _ 13 rfl rfl) _ _ q12 _ _ q10 q15
                                          have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                                          have q23 := fun (q21 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q7 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q3) ht') q21 (@And.left _ _ (@Mist.Abs.basic _ _ _ t))
                                          have q25 := Tropic.spot_intro Mist.kit q8 7 (Real.log q7) 13 rfl rfl
                                          have q26 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q3)
                                          have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 6 _ 13 rfl rfl) _ _ q9 _ _ q25 q26
                                          have q28 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q2)
                                          have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 8 _ 13 rfl rfl) _ _ q10 _ _ q25 q28
                                          have q30 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzNeg _ _ _ q29)
                                          have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q30
                                          have q37 := Tropic.spot_intro Mist.kit q8 8 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) 13 rfl rfl
                                          have q53 := fun (q1 : ¬q2 ≤ 1) => have q20 := (fun (q19 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q3) q19) :);
                                            have q33 := (Mist.Rule.bridge_pn q2 q3 false q20 (Classical.byContradiction q23) :); have q41 := (Mist.Rule.bridge_s q2 q3 false q20 (Tropic.Step.pos_one Mist.kit) :); have q43 := (fun
                                            (q24 : ¬DFunLike.coe (World.v w) (z + t) ≤ DFunLike.coe (World.v w) z) => have q32 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q2)) (Tropic.Op.eqSub Mist.kit q7 q2)
                                            (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ z t qi1)) q24) :); have q34 := (Mist.Rule.bridge_np q7 q2 false (Tropic.Step.of_zero _ _ false q32) q33 :);
                                            have q35 := (Mist.Rule.bridge_lr q7 q3 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q3) ht') q34 :); have q36 := (Tropic.Lin.ofGood _ _ true q5 true _ _
                                            (@Tropic.spot_intro _ q8 6 _ 13 rfl rfl) q35 :); have q38 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q32) :);
                                            have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q36 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q37 q38) :);
                                            have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q31) _ q39 :); (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 0))
                                            (Tropic.spot_intro Mist.kit q8 0 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                            (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 8)))) q40 0
                                            (@Tropic.checked _ q8 _ 13 rfl rfl) q41 :) :); have q44 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6)
                                            (Classical.byContradiction q43) :); have q46 := (fun (q18 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q3 false q20 (Classical.byContradiction q23)
                                            (Mist.Rule.bridge_nn q2 q6 true q44 q18) :); have q47 := (Mist.Rule.bridge_lr q6 q3 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q3) hz') q46 :); have q48 := (Tropic.Lin.ofGood _ _ true q5 true _ _
                                            (@Tropic.spot_intro _ q8 3 _ 13 rfl rfl) q47 :); have q49 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q8 5 _ 13 rfl rfl) (Mist.Rule.bridge_lr q2 q6 false q44 q33) :);
                                            have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true q5 _ q17) _ q50 :); (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                                                                               (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q51 0 (@Tropic.checked _ q8 _ 13 rfl rfl) q41 :)
                                          exact Classical.byContradiction q53), ?_⟩
    · rw [Prod.snd_add]; (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          let q2 := DFunLike.coe (World.v w) (v.2 + u.2)
                          let q3 := Tropic.Step.one Mist.kit
                          let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                          let q5 := DFunLike.coe (World.v w) v.2
                          let q6 := DFunLike.coe (World.v w) u.2
                          let q7 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                                  fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit
                            (Real.log q2) (Real.log q5)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                            (Real.log q2)))) }
                          have q8 := Tropic.spot_intro Mist.kit q7 1 (Real.log q3) 13 rfl rfl
                          have q9 := Tropic.spot_intro Mist.kit q7 2 (Real.log q2) 13 rfl rfl
                          have q10 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                          have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 0 q4 13 rfl rfl) _ _ q8 _ _ q9 q10
                          have q12 := Tropic.spot_intro Mist.kit q7 4 (Real.log q5) 13 rfl rfl
                          have q13 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
                          have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 3 _ 13 rfl rfl) _ _ q8 _ _ q12 q13
                          have q15 := Tropic.spot_intro Mist.kit q7 5 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) 13 rfl rfl
                          have q16 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q5)
                          have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q12 _ _ q9 q16)
                          have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q17
                          have q24 := fun (q22 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np (DFunLike.coe (World.v w) t) q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q3) ht') q22 (@And.left _ _ (@Mist.Abs.basic _ _ _ t))
                          have q26 := Tropic.spot_intro Mist.kit q7 7 (Real.log q6) 13 rfl rfl
                          have q27 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
                          have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 6 _ 13 rfl rfl) _ _ q8 _ _ q26 q27
                          have q29 := Tropic.spot_intro Mist.kit q7 8 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) 13 rfl rfl
                          have q30 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q2)
                          have q31 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q9 _ _ q26 q30)
                          have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q31)
                          have q53 := fun (q1 : ¬q2 ≤ 1) => have q21 := (fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q3) q20) :);
                            have q34 := (Mist.Rule.bridge_pn q2 q3 false q21 (Classical.byContradiction q24) :); have q41 := (Mist.Rule.bridge_s q2 q3 false q21 (Tropic.Step.pos_one Mist.kit) :); have q43 := (fun (q25 : ¬DFunLike.coe
                            (World.v w) (v.2 + u.2) ≤ DFunLike.coe (World.v w) v.2) => have q33 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q2)) (Tropic.Op.eqSub Mist.kit q6 q2) (@Tropic.Op.orElim _ _
                            (@And.left _ _ (@Mist.Ultra.add _ _ _ _ _ qi1)) q25) :); have q35 := (Mist.Rule.bridge_np q6 q2 false (Tropic.Step.of_zero _ _ false q33) q34 :); have q36 := (Mist.Rule.bridge_lr q6 q3 false (@Iff.mp _ _
                            (@Tropic.Op.leSub _ q6 q3) hu) q35 :); have q37 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q7 6 _ 13 rfl rfl) q36 :); have q38 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                            (Real.log q6) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q33) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q37 (Tropic.Pack.spot (Nat.pow 13 8))
                            (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q29 q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q32) _ q39 :); (Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 13 0))
                            (Tropic.spot_intro Mist.kit q7 0 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 8)))) q40 0 (@Tropic.checked _ q7 _ 13 rfl rfl) q41 :) :); have q44 := (@Iff.mp _
                            (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) (Classical.byContradiction q43) :); have q46 := (fun (q19 : Tropic.Good Mist.kit true true q5) =>
                            Mist.Rule.bridge_pn q2 q3 false q21 (Classical.byContradiction q24) (Mist.Rule.bridge_nn q2 q5 true q44 q19) :); have q47 := (Mist.Rule.bridge_lr q5 q3 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q5 q3) hv) q46 :);
                            have q48 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q7 3 _ 13 rfl rfl) q47 :); have q49 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q15 (Mist.Rule.bridge_lr q2 q5 false q44 q34) :);
                            have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true q4 _ q18) _ q50 :); (Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 13 5))))) q51 0 (@Tropic.checked _ q7 _ 13 rfl rfl) q41 :)
                          exact Classical.byContradiction q53)
    · rw [Prod.snd_add, add_sub_add_comm]; (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            let q2 := DFunLike.coe (World.v w) (v.2 - z + (u.2 - t))
                                            let q3 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log δ)
                                            let q4 := DFunLike.coe (World.v w) (v.2 - z)
                                            let q5 := DFunLike.coe (World.v w) (u.2 - t)
                                            let q6 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q3) fun h => Real.log δ) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                    Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log δ))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log δ)) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q2)))) }
                                            have q7 := Tropic.spot_intro Mist.kit q6 1 (Real.log δ) 13 rfl rfl
                                            have q8 := Tropic.spot_intro Mist.kit q6 2 (Real.log q2) 13 rfl rfl
                                            have q9 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log δ)
                                            have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 0 q3 13 rfl rfl) _ _ q7 _ _ q8 q9
                                            have q11 := Tropic.spot_intro Mist.kit q6 4 (Real.log q4) 13 rfl rfl
                                            have q12 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log δ)
                                            have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 3 _ 13 rfl rfl) _ _ q7 _ _ q11 q12
                                            have q14 := Tropic.spot_intro Mist.kit q6 5 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) 13 rfl rfl
                                            have q15 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
                                            have q16 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q11 _ _ q8 q15)
                                            have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q16
                                            have q23 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 δ)) (Tropic.Op.leSub Mist.kit q5 δ) k
                                            have q24 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (u.2 - t)
                                            have q26 := fun (q22 : ¬Tropic.Good Mist.kit true false δ) => Mist.Rule.bridge_np q5 δ true q23 q22 (And.left q24)
                                            have q28 := Tropic.spot_intro Mist.kit q6 7 (Real.log q5) 13 rfl rfl
                                            have q29 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log δ)
                                            have q30 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 6 _ 13 rfl rfl) _ _ q7 _ _ q28 q29
                                            have q31 := Tropic.spot_intro Mist.kit q6 8 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q2)) 13 rfl rfl
                                            have q32 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q2)
                                            have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q8 _ _ q28 q32)
                                            have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33)
                                            have q50 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 δ)) (Tropic.Op.leSub Mist.kit q4 δ) h
                                            have q60 := fun (q1 : ¬q2 ≤ δ) => have q21 := (fun (q19 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 δ)) => have q20 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                              (Tropic.Op.sub Mist.kit q2 δ)) (Tropic.Op.leSub Mist.kit q2 δ) q19 :); (q1 q20 :) :); have q36 := (Mist.Rule.bridge_pn q2 δ false q21 (Classical.byContradiction q26) :); have q46 := (fun
                                              (q27 : ¬DFunLike.coe (World.v w) (v.2 - z + (u.2 - t)) ≤ DFunLike.coe (World.v w) (v.2 - z)) => have q35 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 q2))
                                              (Tropic.Op.eqSub Mist.kit q5 q2) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ _ _ qi1)) q27) :); have q37 := (Mist.Rule.bridge_np q5 q2 false
                                              (Tropic.Step.of_zero _ _ false q35) q36 :); have q38 := (Tropic.Lin.ofGood _ _ true q3 true _ _ (@Tropic.spot_intro _ q6 6 _ 13 rfl rfl) (Mist.Rule.bridge_lr q5 δ false q23 q37) :);
                                              have q39 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q35) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 13 6))) q38 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q31 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q3 _ q34) _ q40 :); have q44 := (fun (q42 : Tropic.Good Mist.kit true true δ) => Mist.Rule.bridge_np q5 q2 false (Tropic.Step.of_zero _ _ false q35) q36
                                              (Mist.Rule.bridge_nn q5 δ true q23 q42) :); (Tropic.Lin.finish Mist.kit q6 true q3 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro Mist.kit q6 0 q3 13 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 8)))) q41 0 (@Tropic.checked _ q6 _ 13 rfl rfl)
                                              (Mist.Rule.bridge_s q2 δ false q21 q44) :) :); have q47 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4)
                                              (Classical.byContradiction q46) :); have q49 := (fun (q18 : Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_pn q2 δ false q21 (Classical.byContradiction q26)
                                              (Mist.Rule.bridge_nn q2 q4 true q47 q18) :); have q51 := (Tropic.Lin.ofGood _ _ true q3 true _ _ (@Tropic.spot_intro _ q6 3 _ 13 rfl rfl) (Mist.Rule.bridge_lr q4 δ false q50 q49) :);
                                              have q52 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q14 (Mist.Rule.bridge_lr q2 q4 false q47 q36) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 13 3))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q17) _ q53 :); have q58 := (fun
                                              (q55 : Tropic.Good Mist.kit true true δ) => have q56 := (Mist.Rule.bridge_nn q2 q4 true q47 (Mist.Rule.bridge_nn q4 δ true q50 q55) :); (Mist.Rule.bridge_pn q2 δ false q21
                                              (Classical.byContradiction q26) q56 :) :); (Tropic.Lin.finish Mist.kit q6 true q3 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                                                                            (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q54 0 (@Tropic.checked _ q6 _ 13 rfl rfl)
                                                                                            (Mist.Rule.bridge_s q2 δ false q21 q58) :)
                                            exact Classical.byContradiction q60)
  mul_mem' := by
    rintro v u ⟨hv,z,hz,hz',h⟩ ⟨hu,t,ht,ht',k⟩
    refine ⟨?_, z*t, R.mul_mem hz ht, by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := DFunLike.coe (World.v w) (z * t)
                                          let q3 := Real.log q2
                                          let q4 := Tropic.Step.one Mist.kit
                                          let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
                                          let q6 := DFunLike.coe (World.v w) z
                                          let q7 := Real.log q6
                                          let q8 := DFunLike.coe (World.v w) t
                                          let q9 := Real.log q8
                                          let q10 := Tropic.Op.mul Mist.kit q6 q8
                                          let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 q9) (Real.log q10)
                                          let q12 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                   q3) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q7 (Real.log q4)) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                            Tropic.Op.sub Mist.kit q9 (Real.log q4)) fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q7 q9) (Tropic.fork Mist.kit 8 (fun h => q11) fun h => Real.log q10))) }
                                          have q13 := Tropic.spot_intro Mist.kit q12 1 (Real.log q4) 23 rfl rfl
                                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q5 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
                                          have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 3 _ 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 4 q7 23 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q4))
                                          have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 5 _ 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 6 q9 23 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q4))
                                          have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                          have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q12 q3 _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 23 rfl rfl) (@Mist.Rule.eq_log q2 q10
                                            (@Mist.Abs.mul _ _ _ z t)))
                                          have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q11 _ (@Tropic.spot_intro _ q12 8 q11 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 23 rfl rfl) _ _
                                            (@Tropic.spot_intro _ q12 7 _ 23 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q18
                                          have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 q7 _ (Tropic.spot_intro Mist.kit q12 4 q7 23 rfl rfl) q9 _ (Tropic.spot_intro Mist.kit q12 6 q9 23 rfl rfl) _ _
                                            (@Tropic.spot_intro _ q12 7 _ 23 rfl rfl) rfl) _ q19
                                          have q21 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
                                          have q22 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                          have q23 := Tropic.Lin.plus Mist.kit q12 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                            (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))
                                            (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q13 q22)
                                          have q29 := fun (q27 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q8 q4 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q4) ht') q27 (@And.left _ _ (@Mist.Abs.basic _ _ _ t))
                                          have q30 := @Mist.Abs.mul ℂ Complex.instField (World.v w) z t
                                          have q36 := Tropic.spot_intro Mist.kit q12 3 (Tropic.Op.sub Mist.kit q7 (Real.log q4)) 23 rfl rfl
                                          have q43 := Tropic.spot_intro Mist.kit q12 5 (Tropic.Op.sub Mist.kit q9 (Real.log q4)) 23 rfl rfl
                                          have q66 := fun (q1 : ¬q2 ≤ 1) => have q26 := (fun (q25 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q4) q25) :); have q34 := (fun
                                            (q24 : Tropic.Good Mist.kit true true q6) => have q31 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false q24 (@And.left _ _ (@Mist.Abs.basic _ _ _ t)) :); have q32 := (@Iff.mpr
                                            (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q31 :); (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q32 :) :);
                                            have q35 := (Mist.Rule.bridge_lr q6 q4 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q4) hz') q34 :); have q41 := (fun (q37 : Tropic.Good Mist.kit true true q8) =>
                                            have q38 := (Tropic.Step.prod_sign _ q6 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ z)) q37 :); have q39 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                                            (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q38 :); (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q39 :) :);
                                            have q42 := (Mist.Rule.bridge_lr q8 q4 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q4) ht') q41 :); have q48 := (fun (q44 : Tropic.Good Mist.kit false false q6) =>
                                            have q45 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false (Tropic.Step.of_zero Mist.kit q6 true q44) (@And.left _ _ (@Mist.Abs.basic _ _ _ t)) :); have q46 := (@Iff.mpr
                                            (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q45 :); (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q46 :) :);
                                            have q53 := (fun (q49 : Tropic.Good Mist.kit false false q8) => have q50 := (Tropic.Step.prod_sign _ q6 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ z))
                                            (Tropic.Step.of_zero Mist.kit q8 true q49) :); have q51 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q50 :);
                                            (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q51 :) :); have q54 := (Tropic.Step.prod_nz Mist.kit q6 q8 q10 rfl q48 q53 :);
                                            have q55 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q54) :); have q56 := (Tropic.Lin.ofGood Mist.kit q12 true q5 false q11 (Tropic.Pack.spot (Nat.pow 23 8))
                                            (Tropic.spot_intro Mist.kit q12 8 q11 23 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q43 q42)
                                            (Tropic.Pack.spot (Nat.pow 23 8)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q36 q35) _ q57 :);
                                            have q64 := (fun (q59 : Tropic.Good Mist.kit true true q4) => have q60 := (Mist.Rule.bridge_nn q8 q4 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q4) ht') q59 :);
                                            have q61 := (Tropic.Step.prod_sign Mist.kit q6 q8 q10 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ z)) q60 :); have q62 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                                            (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q61 :); (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q62 :) :);
                                            (Tropic.Lin.finish Mist.kit q12 true q5 true (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 8)))))
                                               (Tropic.Lin.plus _ _ _ _ _ q23 _ q58) 0 (@Tropic.checked _ q12 _ 23 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q26 q64) :)
                                          exact Classical.byContradiction q66), ?_⟩
    · rw [Prod.snd_mul]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := DFunLike.coe (World.v w) (v.2 * u.2)
                          let q3 := Real.log q2
                          let q4 := Tropic.Step.one Mist.kit
                          let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
                          let q6 := DFunLike.coe (World.v w) v.2
                          let q7 := Real.log q6
                          let q8 := DFunLike.coe (World.v w) u.2
                          let q9 := Real.log q8
                          let q10 := Tropic.Op.mul Mist.kit q6 q8
                          let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 q9) (Real.log q10)
                          let q12 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3)
                                                                   (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q7 (Real.log q4)) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit q9
                            (Real.log q4)) fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q7 q9) (Tropic.fork Mist.kit 8 (fun h => q11) fun h => Real.log q10))) }
                          have q13 := Tropic.spot_intro Mist.kit q12 1 (Real.log q4) 23 rfl rfl
                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q5 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
                          have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 3 _ 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 4 q7 23 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q4))
                          have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 5 _ 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 6 q9 23 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q4))
                          have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                          have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q12 q3 _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 23 rfl rfl) (@Mist.Rule.eq_log q2 q10 (@Mist.Abs.mul _ _ _ _ _)))
                          have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q11 _ (@Tropic.spot_intro _ q12 8 q11 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 23 rfl rfl) _ _
                            (@Tropic.spot_intro _ q12 7 _ 23 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q18
                          have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 q7 _ (Tropic.spot_intro Mist.kit q12 4 q7 23 rfl rfl) q9 _ (Tropic.spot_intro Mist.kit q12 6 q9 23 rfl rfl) _ _
                            (@Tropic.spot_intro _ q12 7 _ 23 rfl rfl) rfl) _ q19
                          have q21 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
                          have q22 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                          have q23 := Tropic.Lin.plus Mist.kit q12 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q13 q22)
                          have q29 := fun (q27 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np (DFunLike.coe (World.v w) t) q4 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q4) ht') q27 (@And.left _ _ (@Mist.Abs.basic _ _ _ t))
                          have q30 := @Mist.Abs.mul ℂ Complex.instField (World.v w) v.2 u.2
                          have q36 := Tropic.spot_intro Mist.kit q12 3 (Tropic.Op.sub Mist.kit q7 (Real.log q4)) 23 rfl rfl
                          have q43 := Tropic.spot_intro Mist.kit q12 5 (Tropic.Op.sub Mist.kit q9 (Real.log q4)) 23 rfl rfl
                          have q66 := fun (q1 : ¬q2 ≤ 1) => have q26 := (fun (q25 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q4) q25) :); have q34 := (fun
                            (q24 : Tropic.Good Mist.kit true true q6) => have q31 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false q24 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q32 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                            (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q31 :); (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q32 :) :); have q35 := (Mist.Rule.bridge_lr q6 q4 false
                            (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q4) hv) q34 :); have q41 := (fun (q37 : Tropic.Good Mist.kit true true q8) => have q38 := (Tropic.Step.prod_sign _ q6 _ q10 rfl false _ (@And.left _ _
                            (@Mist.Abs.basic _ _ _ _)) q37 :); have q39 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q38 :); (Mist.Rule.bridge_pn q2 q4 false q26
                            (Classical.byContradiction q29) q39 :) :); have q42 := (Mist.Rule.bridge_lr q8 q4 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q4) hu) q41 :); have q48 := (fun (q44 : Tropic.Good Mist.kit false false q6) =>
                            have q45 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false (Tropic.Step.of_zero Mist.kit q6 true q44) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q46 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                            (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q45 :); (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q46 :) :); have q53 := (fun
                            (q49 : Tropic.Good Mist.kit false false q8) => have q50 := (Tropic.Step.prod_sign _ q6 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q8 true q49) :);
                            have q51 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q50 :); (Mist.Rule.bridge_pn q2 q4 false q26
                            (Classical.byContradiction q29) q51 :) :); have q54 := (Tropic.Step.prod_nz Mist.kit q6 q8 q10 rfl q48 q53 :); have q55 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q54) :);
                            have q56 := (Tropic.Lin.ofGood Mist.kit q12 true q5 false q11 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro Mist.kit q12 8 q11 23 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q43 q42) (Tropic.Pack.spot (Nat.pow 23 8)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 23 3))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q36 q35) _ q57 :); have q64 := (fun (q59 : Tropic.Good Mist.kit true true q4) => have q60 := (Mist.Rule.bridge_nn q8 q4 true (@Iff.mp _ _
                            (@Tropic.Op.leSub _ q8 q4) hu) q59 :); have q61 := (Tropic.Step.prod_sign Mist.kit q6 q8 q10 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q60 :); have q62 := (@Iff.mpr
                            (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q30) q61 :); (Mist.Rule.bridge_pn q2 q4 false q26 (Classical.byContradiction q29) q62 :) :);
                            (Tropic.Lin.finish Mist.kit q12 true q5 true (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                               (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                               (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q58) 0 (@Tropic.checked _ q12 _ 23 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q26 q64) :)
                          exact Classical.byContradiction q66)
    · rw [Prod.snd_mul, show v.2 * u.2 - z*t = (v.2-z)*u.2 + z*(u.2-t) by ring]; (set_option backward.isDefEq.respectTransparency false in
                                                                                  rename_i qi1
                                                                                  let q2 := (v.2 - z) * u.2
                                                                                  let q3 := u.2 - t
                                                                                  let q4 := z * q3
                                                                                  let q5 := DFunLike.coe (World.v w) (q2 + q4)
                                                                                  let q6 := Real.log q5
                                                                                  let q7 := Tropic.Op.sub Mist.kit q6 (Real.log δ)
                                                                                  let q8 := DFunLike.coe (World.v w) (v.2 - z)
                                                                                  let q9 := Real.log q8
                                                                                  let q10 := DFunLike.coe (World.v w) u.2
                                                                                  let q11 := Real.log q10
                                                                                  let q12 := Tropic.Step.one Mist.kit
                                                                                  let q13 := DFunLike.coe (World.v w) q2
                                                                                  let q14 := Real.log q13
                                                                                  let q15 := Tropic.Op.mul Mist.kit q8 q10
                                                                                  let q16 := DFunLike.coe (World.v w) z
                                                                                  let q17 := Real.log q16
                                                                                  let q18 := DFunLike.coe (World.v w) q3
                                                                                  let q19 := Real.log q18
                                                                                  let q20 := DFunLike.coe (World.v w) q4
                                                                                  let q21 := Real.log q20
                                                                                  let q22 := Tropic.Op.sub Mist.kit q21 q6
                                                                                  let q23 := Tropic.Op.mul Mist.kit q16 q18
                                                                                  let q24 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0
                                                                                                                           (fun h => q7) fun h => Real.log δ) (Tropic.fork Mist.kit 2 (fun h => q6) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                           Tropic.Op.sub Mist.kit q9 (Real.log δ)) fun h => q9))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                                                           Tropic.Op.sub Mist.kit q11 (Real.log q12)) (Tropic.fork Mist.kit 6 (fun h => Real.log q12) fun h => q11))
                                                                                                                           (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit q6 q14) (Tropic.fork Mist.kit 9 (fun h => q14) fun h =>
                                                                                                                           Tropic.Op.add Mist.kit q9 q11)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
                                                                                    (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 q11) (Real.log q15)) fun h => Real.log q15) (Tropic.fork Mist.kit 13 (fun h =>
                                                                                    Tropic.Op.sub Mist.kit q17 (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => q17) fun h => Tropic.Op.sub Mist.kit q19 (Real.log δ))))
                                                                                    (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => q19) (Tropic.fork Mist.kit 17 (fun h => q22) fun h => q21)) (Tropic.fork Mist.kit 19 (fun h =>
                                                                                    Tropic.Op.add Mist.kit q17 q19) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 q19) (Real.log q23)) fun h =>
                                                                                    Real.log q23)))) }
                                                                                  have q25 := Tropic.spot_intro Mist.kit q24 1 (Real.log δ) 27 rfl rfl
                                                                                  have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 0 q7 27 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro Mist.kit q24 2 q6 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q6 (Real.log δ))
                                                                                  have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 3 _ 27 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro Mist.kit q24 4 q9 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q9 (Real.log δ))
                                                                                  have q28 := Tropic.spot_intro Mist.kit q24 6 (Real.log q12) 27 rfl rfl
                                                                                  have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 5 _ 27 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q24 7 q11 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q11 (Real.log q12))
                                                                                  have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
                                                                                  have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q24 q14 _ (@Tropic.spot_intro _ q24 9 q14 27 rfl rfl) _ _ (@Tropic.spot_intro _ q24 12 _ 27 rfl rfl)
                                                                                    (@Mist.Rule.eq_log q13 q15 (@Mist.Abs.mul _ _ _ _ _)))
                                                                                  have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 11 _ 27 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro _ q24 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q24 10 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q31
                                                                                  have q33 := Tropic.spot_intro Mist.kit q24 8 (Tropic.Op.sub Mist.kit q6 q14) 27 rfl rfl
                                                                                  have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ (Tropic.spot_intro Mist.kit q24 9 q14 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 2 q6 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q6 q14)
                                                                                  have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 4 q9 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 7 q11 27 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro _ q24 10 _ 27 rfl rfl) rfl
                                                                                  have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q35) _ q32
                                                                                  have q37 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q36)
                                                                                  have q38 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
                                                                                  let q41 := Tropic.Op.sub Mist.kit q5 δ
                                                                                  have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 δ)) (Tropic.Op.leSub Mist.kit q18 δ) k
                                                                                  have q46 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q3
                                                                                  have q48 := fun (q44 : ¬Tropic.Good Mist.kit true false δ) => Mist.Rule.bridge_np q18 δ true q45 q44 (And.left q46)
                                                                                  have q50 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 13 _ 27 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q24 14 q17 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q17 (Real.log q12))
                                                                                  have q51 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 15 _ 27 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro Mist.kit q24 16 q19 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q19 (Real.log δ))
                                                                                  have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51)
                                                                                  have q53 := Tropic.Lin.radd Mist.kit q24 q22 (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.spot_intro Mist.kit q24 17 q22 27 rfl rfl) q6 (Tropic.Pack.spot
                                                                                    (Nat.pow 27 2)) (Tropic.spot_intro Mist.kit q24 2 q6 27 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.spot_intro Mist.kit q24 18 q21 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q21 q6)
                                                                                  have q54 := Tropic.Lin.rzNeg Mist.kit q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 2)))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))) q53
                                                                                  have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 14 q17 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 16 q19 27 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro _ q24 19 _ 27 rfl rfl) rfl
                                                                                  have q56 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q24 q21 _ (Tropic.spot_intro Mist.kit q24 18 q21 27 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro _ q24 21 _ 27 rfl rfl) (@Mist.Rule.eq_log q20 q23 (@Mist.Abs.mul _ _ _ z q3)))
                                                                                  have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 20 _ 27 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro _ q24 21 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q24 19 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q56
                                                                                  have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55) _ q57
                                                                                  have q59 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q58)
                                                                                  have q63 := @Mist.Abs.mul ℂ Complex.instField (World.v w) z q3
                                                                                  have q68 := @Iff.mp (q16 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q12)) (Tropic.Op.leSub Mist.kit q16 q12) hz'
                                                                                  have q103 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (v.2 - z) u.2
                                                                                  have q108 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 δ)) (Tropic.Op.leSub Mist.kit q8 δ) h
                                                                                  have q116 := @Iff.mp (q10 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q12)) (Tropic.Op.leSub Mist.kit q10 q12) hu
                                                                                  have q141 := fun (q1 : ¬q5 ≤ δ) => have q43 := (fun (q40 : Tropic.Good Mist.kit true true q41) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q41)
                                                                                    (Tropic.Op.leSub Mist.kit q5 δ) q40 :); (q1 q42 :) :); have q62 := (Mist.Rule.bridge_pn q5 δ false q43 (Classical.byContradiction q48) :); have q101 := (fun
                                                                                    (q49 : ¬DFunLike.coe (World.v w) (q2 + q4) ≤ q13) => have q61 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q20 q5))
                                                                                    (Tropic.Op.eqSub Mist.kit q20 q5) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ q2 q4 qi1)) q49) :); have q67 := (fun
                                                                                    (q60 : Tropic.Good Mist.kit true true q16) => have q64 := (Tropic.Step.prod_sign Mist.kit q16 q18 q23 (@Eq.refl ℝ q23) true false q60 (And.left q46) :);
                                                                                    have q65 := (@Iff.mpr (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true q63) q64 :);
                                                                                    (Mist.Rule.bridge_np q20 q5 false (Tropic.Step.of_zero _ _ false q61) q62 q65 :) :); have q69 := (Tropic.Lin.ofGood _ _ true q7 true _ _
                                                                                    (@Tropic.spot_intro _ q24 13 _ 27 rfl rfl) (Mist.Rule.bridge_lr q16 q12 false q68 q67) :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q28 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q69 :); have q75 := (fun
                                                                                    (q71 : Tropic.Good Mist.kit true true q18) => have q72 := (Tropic.Step.prod_sign _ q16 _ q23 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ z)) q71 :);
                                                                                    have q73 := (@Iff.mpr (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true q63) q72 :);
                                                                                    (Mist.Rule.bridge_np q20 q5 false (Tropic.Step.of_zero _ _ false q61) q62 q73 :) :); have q76 := (Tropic.Lin.ofGood _ _ true q7 true _ _
                                                                                    (@Tropic.spot_intro _ q24 15 _ 27 rfl rfl) (Mist.Rule.bridge_lr q18 δ false q45 q75) :); have q77 := (Tropic.Step.of_zero Mist.kit q22 false
                                                                                    (Mist.Rule.bridge_eq _ _ q61) :); have q78 := (Tropic.Lin.ofGood Mist.kit q24 true q7 false q22 (Tropic.Pack.spot (Nat.pow 27 17))
                                                                                    (Tropic.spot_intro Mist.kit q24 17 q22 27 rfl rfl) q77 :); have q83 := (fun (q79 : Tropic.Good Mist.kit false false q16) =>
                                                                                    have q80 := (Tropic.Step.prod_sign Mist.kit q16 q18 q23 (@Eq.refl ℝ q23) true false (Tropic.Step.of_zero Mist.kit q16 true q79) (And.left q46) :);
                                                                                    have q81 := (@Iff.mpr (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true q63) q80 :);
                                                                                    (Mist.Rule.bridge_np q20 q5 false (Tropic.Step.of_zero _ _ false q61) q62 q81 :) :); have q88 := (fun (q84 : Tropic.Good Mist.kit false false q18) =>
                                                                                    have q85 := (Tropic.Step.prod_sign _ q16 _ q23 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ z)) (Tropic.Step.of_zero Mist.kit q18 true q84) :);
                                                                                    have q86 := (@Iff.mpr (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true q63) q85 :);
                                                                                    (Mist.Rule.bridge_np q20 q5 false (Tropic.Step.of_zero _ _ false q61) q62 q86 :) :); have q89 := (Tropic.Step.prod_nz Mist.kit q16 q18 q23 rfl q83 q88 :);
                                                                                    have q90 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 q19) (Real.log q23)) false
                                                                                    (Mist.Rule.log_mul _ _ _ rfl q89) :); have q91 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro _ q24 20 _ 27 rfl rfl) q90 :);
                                                                                    have q92 := (Tropic.Lin.plus Mist.kit q24 true q7 (Tropic.Pack.spot (Nat.pow 27 17)) q78 (Tropic.Pack.spot (Nat.pow 27 20)) q91 :);
                                                                                    have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q76 _ q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _
                                                                                    (Tropic.Lin.plus _ _ _ _ _ q59 _ q70) _ q93 :); have q99 := (fun (q95 : Tropic.Good Mist.kit true true δ) =>
                                                                                    have q96 := (Tropic.Step.prod_sign Mist.kit q16 q18 q23 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ z))
                                                                                    (Mist.Rule.bridge_nn q18 δ true q45 q95) :); have q97 := (@Iff.mpr (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q23)
                                                                                    (Mist.Rule.eq_sign _ _ true q63) q96 :); (Mist.Rule.bridge_np q20 q5 false (Tropic.Step.of_zero _ _ false q61) q62 q97 :) :);
                                                                                    (Tropic.Lin.finish Mist.kit q24 true q7 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro Mist.kit q24 0 q7 27 rfl rfl) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                                    (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot
                                                                                    (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14))
                                                                                    (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19)))))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))))))) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 20))))) q94 0
                                                                                    (@Tropic.checked _ q24 _ 27 rfl rfl) (Mist.Rule.bridge_s q5 δ false q43 q99) :) :); have q102 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                                                                    (Tropic.Op.sub Mist.kit q5 q13)) (Tropic.Op.leSub Mist.kit q5 q13) (Classical.byContradiction q101) :); have q107 := (fun
                                                                                    (q39 : Tropic.Good Mist.kit true true q8) => have q104 := (Tropic.Step.prod_sign _ _ q10 q15 rfl _ false q39 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
                                                                                    have q105 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ _ true q103) q104 :);
                                                                                    (Mist.Rule.bridge_pn q5 δ false q43 (Classical.byContradiction q48) (Mist.Rule.bridge_nn q5 q13 true q102 q105) :) :);
                                                                                    have q109 := (Tropic.Lin.ofGood _ _ true q7 true _ _ (@Tropic.spot_intro _ q24 3 _ 27 rfl rfl) (Mist.Rule.bridge_lr q8 δ false q108 q107) :);
                                                                                    have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q28 q38) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 27 3))) q109 :); have q115 := (fun (q111 : Tropic.Good Mist.kit true true q10) =>
                                                                                    have q112 := (Tropic.Step.prod_sign _ q8 _ q15 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q111 :); have q113 := (@Iff.mpr
                                                                                    (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ _ true q103) q112 :); (Mist.Rule.bridge_pn q5 δ false q43
                                                                                    (Classical.byContradiction q48) (Mist.Rule.bridge_nn q5 q13 true q102 q113) :) :); have q117 := (Tropic.Lin.ofGood _ _ true q7 true _ _
                                                                                    (@Tropic.spot_intro _ q24 5 _ 27 rfl rfl) (Mist.Rule.bridge_lr q10 q12 false q116 q115) :); have q122 := (fun
                                                                                    (q118 : Tropic.Good Mist.kit false false q8) => have q119 := (Tropic.Step.prod_sign _ _ q10 q15 rfl _ false (Tropic.Step.of_zero Mist.kit q8 true q118)
                                                                                    (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q120 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q15)
                                                                                    (Mist.Rule.eq_sign _ _ true q103) q119 :); (Mist.Rule.bridge_pn q5 δ false q43 (Classical.byContradiction q48)
                                                                                    (Mist.Rule.bridge_nn q5 q13 true q102 q120) :) :); have q127 := (fun (q123 : Tropic.Good Mist.kit false false q10) =>
                                                                                    have q124 := (Tropic.Step.prod_sign _ q8 _ q15 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q10 true q123) :);
                                                                                    have q125 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ _ true q103) q124 :);
                                                                                    (Mist.Rule.bridge_pn q5 δ false q43 (Classical.byContradiction q48) (Mist.Rule.bridge_nn q5 q13 true q102 q125) :) :);
                                                                                    have q128 := (Tropic.Step.prod_nz Mist.kit q8 q10 q15 rfl q122 q127 :); have q129 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                                                                    (Tropic.Op.add Mist.kit q9 q11) (Real.log q15)) false (Mist.Rule.log_mul _ _ _ rfl q128) :); have q130 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                                                                    (@Tropic.spot_intro _ q24 11 _ 27 rfl rfl) q129 :); have q131 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q33 (Mist.Rule.bridge_lr q5 q13 false q102 q62) :);
                                                                                    have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q131 (Tropic.Pack.spot (Nat.pow 27 11)) q130 :);
                                                                                    have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q117 _ q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ _
                                                                                    (Tropic.Lin.plus _ _ _ _ _ q37 _ q110) _ q133 :); have q139 := (fun (q135 : Tropic.Good Mist.kit true true δ) =>
                                                                                    have q136 := (Tropic.Step.prod_sign Mist.kit q8 q10 q15 rfl true false (Mist.Rule.bridge_nn q8 δ true q108 q135) (@And.left _ _
                                                                                    (@Mist.Abs.basic _ _ _ _)) :); have q137 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q15)
                                                                                    (Mist.Rule.eq_sign _ _ true q103) q136 :); (Mist.Rule.bridge_pn q5 δ false q43 (Classical.byContradiction q48)
                                                                                    (Mist.Rule.bridge_nn q5 q13 true q102 q137) :) :);
                                                                                    (Tropic.Lin.finish Mist.kit q24 true q7 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
                                                                                       (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 7)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.spot (Nat.pow 27 11))))) q134 0 (@Tropic.checked _ q24 _ 27 rfl rfl)
                                                                                       (Mist.Rule.bridge_s q5 δ false q43 q139) :)
                                                                                  exact Classical.byContradiction q141)
  neg_mem' := by
    rintro v ⟨hv,z,hz,hz',h⟩
    refine ⟨?_, -z, R.neg_mem hz, by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := DFunLike.coe (World.v w) (-z)
                                      have q3 := Mist.Rule.eq_log _ _ (@Mist.Abs.neg ℂ Complex.instField (World.v w) z)
                                      let q4 := Real.log q2
                                      let q5 := Tropic.Step.one Mist.kit
                                      let q6 := Tropic.Op.sub Mist.kit q4 (Real.log q5)
                                      let q7 := DFunLike.coe (World.v w) z
                                      let q8 := Real.log q7
                                      let q9 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h => q4) (Tropic.fork Mist.kit 3
                                        (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q5)) fun h => q8)) }
                                      have q10 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q9 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 4 q8 11 rfl rfl) q3
                                      have q11 := Tropic.spot_intro Mist.kit q9 1 (Real.log q5) 11 rfl rfl
                                      have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 3 _ 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q9 4 q8 11 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q5))
                                      have q13 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q6 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q9 2 q4 11 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log q5))
                                      have q15 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 11 2)))) q14
                                      have q16 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q13)
                                      have q22 := fun (q20 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q7 q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q5) hz') q20 (@And.left _ _ (@Mist.Abs.basic _ _ _ z))
                                      have q26 := Tropic.spot_intro Mist.kit q9 3 (Tropic.Op.sub Mist.kit q8 (Real.log q5)) 11 rfl rfl
                                      have q29 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.neg ℂ Complex.instField (World.v w) z)
                                      have q35 := fun (q1 : ¬q2 ≤ 1) => have q19 := (fun (q18 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q5) q18) :); have q24 := (fun
                                        (q17 : Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_pn q2 q5 false q19 (Classical.byContradiction q22) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q2 q7 _ (@Mist.Abs.neg ℂ Complex.instField
                                        (World.v w) z)) q17) :); have q25 := (Mist.Rule.bridge_lr q7 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q5) hz') q24 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q26 q25) :); have q33 := (fun (q28 : Tropic.Good Mist.kit true true q5) => have q30 := (Mist.Rule.bridge_nn q7 q5 true
                                        (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q5) hz') q28 :); have q31 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q7) q29 q30 :); (Mist.Rule.bridge_pn q2 q5 false q19
                                        (Classical.byContradiction q22) q31 :) :); (Tropic.Lin.finish Mist.kit q9 true q6 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                      (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q27 0 (@Tropic.checked _ q9 _ 11 rfl rfl)
                                                                                      (Mist.Rule.bridge_s q2 q5 false q19 q33) :)
                                      exact Classical.byContradiction q35), ?_⟩
    · rw [Prod.snd_neg]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := DFunLike.coe (World.v w) (-v.2)
                          have q3 := @Mist.Abs.neg ℂ Complex.instField (World.v w) v.2
                          let q4 := Real.log q2
                          let q5 := Tropic.Step.one Mist.kit
                          let q6 := Tropic.Op.sub Mist.kit q4 (Real.log q5)
                          let q7 := DFunLike.coe (World.v w) v.2
                          let q8 := Real.log q7
                          let q9 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h => q4) (Tropic.fork Mist.kit 3 (fun h =>
                            Tropic.Op.sub Mist.kit q8 (Real.log q5)) fun h => q8)) }
                          have q10 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q9 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 4 q8 11 rfl rfl) (Mist.Rule.eq_log _ _ q3)
                          have q11 := Tropic.spot_intro Mist.kit q9 1 (Real.log q5) 11 rfl rfl
                          have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 3 _ 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q9 4 q8 11 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q5))
                          have q13 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q10)
                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q6 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q9 2 q4 11 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log q5))
                          have q15 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) q14
                          have q16 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q13)
                          have q22 := fun (q20 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np (DFunLike.coe (World.v w) z) q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q5) hz') q20 (@And.left _ _ (@Mist.Abs.basic _ _ _ z))
                          have q26 := Tropic.spot_intro Mist.kit q9 3 (Tropic.Op.sub Mist.kit q8 (Real.log q5)) 11 rfl rfl
                          have q34 := fun (q1 : ¬q2 ≤ 1) => have q19 := (fun (q18 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q5) q18) :); have q24 := (fun
                            (q17 : Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_pn q2 q5 false q19 (Classical.byContradiction q22) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q2 q7 _ q3) q17) :); have q25 := (Mist.Rule.bridge_lr q7 q5 false
                            (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q5) hv) q24 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q26 q25) :);
                            have q32 := (fun (q28 : Tropic.Good Mist.kit true true q5) => have q29 := (Mist.Rule.bridge_nn q7 q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q5) hv) q28 :); have q30 := (@Iff.mpr
                            (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q7) (Mist.Rule.eq_sign _ _ true q3) q29 :); (Mist.Rule.bridge_pn q2 q5 false q19 (Classical.byContradiction q22) q30 :) :);
                            (Tropic.Lin.finish Mist.kit q9 true q6 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 11 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q27 0 (@Tropic.checked _ q9 _ 11 rfl rfl) (Mist.Rule.bridge_s q2 q5 false q19 q32) :)
                          exact Classical.byContradiction q34)
    · rw [Prod.snd_neg, ← neg_sub']; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := DFunLike.coe (World.v w) (-(v.2 - z))
                                      have q3 := @Mist.Abs.neg ℂ Complex.instField (World.v w) (v.2 - z)
                                      let q4 := Real.log q2
                                      let q5 := Tropic.Op.sub Mist.kit q4 (Real.log δ)
                                      let q6 := DFunLike.coe (World.v w) (v.2 - z)
                                      let q7 := Real.log q6
                                      let q8 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log δ) (Tropic.fork Mist.kit 2 (fun h => q4) (Tropic.fork Mist.kit 3
                                        (fun h => Tropic.Op.sub Mist.kit q7 (Real.log δ)) fun h => q7)) }
                                      have q9 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q8 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 4 q7 11 rfl rfl) (Mist.Rule.eq_log _ _ q3)
                                      have q10 := Tropic.spot_intro Mist.kit q8 1 (Real.log δ) 11 rfl rfl
                                      have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 3 _ 11 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro Mist.kit q8 4 q7 11 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log δ))
                                      have q12 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                      have q13 := Tropic.Lin.radd Mist.kit q8 q5 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro Mist.kit q8 0 q5 11 rfl rfl) (Real.log δ) (Tropic.Pack.spot (Nat.pow 11 1)) q10 q4 (Tropic.Pack.spot
                                        (Nat.pow 11 2)) (Tropic.spot_intro Mist.kit q8 2 q4 11 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log δ))
                                      have q14 := Tropic.Lin.rzNeg Mist.kit q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 11 2)))) q13
                                      have q15 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q12)
                                      let q18 := Tropic.Op.sub Mist.kit q2 δ
                                      have q22 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 δ)) (Tropic.Op.leSub Mist.kit q6 δ) h
                                      have q23 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (v.2 - z)
                                      have q25 := fun (q21 : ¬Tropic.Good Mist.kit true false δ) => Mist.Rule.bridge_np q6 δ true q22 q21 (And.left q23)
                                      have q28 := Tropic.spot_intro Mist.kit q8 3 (Tropic.Op.sub Mist.kit q7 (Real.log δ)) 11 rfl rfl
                                      have q35 := fun (q1 : ¬q2 ≤ δ) => have q20 := (fun (q17 : Tropic.Good Mist.kit true true q18) => have q19 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q18) (Tropic.Op.leSub Mist.kit q2 δ) q17 :);
                                        (q1 q19 :) :); have q27 := (fun (q16 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 δ false q20 (Classical.byContradiction q25) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q2 q6 _ q3) q16) :);
                                        have q29 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q28 (Mist.Rule.bridge_lr q6 δ false q22 q27) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 11 3))) q29 :); have q33 := (fun (q31 : Tropic.Good Mist.kit true true δ) => Mist.Rule.bridge_pn q2 δ false q20 (Classical.byContradiction q25) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q2 q6 _ q3)
                                        (@Mist.Rule.bridge_nn q6 δ _ q22 q31)) :); (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                      (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q30 0 (@Tropic.checked _ q8 _ 11 rfl rfl)
                                                                                      (Mist.Rule.bridge_s q2 δ false q20 q33) :)
                                      exact Classical.byContradiction q35)

end Ring

variable (X : AV) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Multilinear test on primitive representatives. -/
@[expose] public def probe (w : World) (m : ι → ℕ) (b : ι → X) (a : (ι → X.ι) → ℂ) (x : X) : ℝ :=
  w.v (∑ i, a i * ∏ j, frame X w (m j • x + b j) (i j))

/-- Probe separating two points at level δ. -/
@[expose] public def Distinguish (w : World) (K : Amb) (δ : ℝ) (x y : X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (m : I → ℕ) (b : I → X) (a : (I → X.ι) → ℂ),
    (∀ j, X.Rat K (b j)) ∧ (∀ i, a i ∈ K) ∧ (∀ i, w.v (a i) ≤ 1) ∧
    probe X w m b a x ≤ δ ∧ δ < probe X w m b a y

variable {p : Nat.Primes} {e : Pad p} {F K L : Amb} {ε δ : ℝ}

private theorem compatible (hKL : K ≤ L) (d : X.Defined L) (hδ : 0 ≤ δ) (hε : ε ≤ δ)
    {φ : ℂ → ℂ} (c : Continuation K L e ε φ)
    {x y : X} (hx : X.Rat (L ⊔ ur e) x) :
    let w := World.fin e
    (∀ (m : ℕ) (b : X), X.Rat (K ⊔ ur e) b →
      w.sup (φ ∘ frame X w (m • x + b) - frame X w (m • y + b)) < δ) →
    ¬ Distinguish X w (K ⊔ ur e) δ x y := by
  intro w h
  obtain ⟨R, ck, cl, ch⟩ := c.compatible
  let S := thick w R hδ
  rintro ⟨I, _, _, m, b, a, hb, ha, ha', small, big⟩
  let z (u : X) j := frame X w (m j • u + b j)
  have hz (u : X) j i : w.v (z u j i) ≤ 1 := frame_le ..
  let P (u : X) := ∑ i, a i * ∏ j, z u j (i j)
  have hzS j i : (z x j i, z y j i) ∈ S := by
    have d' : X.Defined (L ⊔ ur e) := d.mono le_sup_left
    have hr := d'.rat_add (d'.rat_nsmul (m j) hx) ((hb j).mono (sup_le_sup_right hKL _))
    refine ⟨hz y j i, _, cl _ (frame_mem X w _ hr i) (hz x j i),
      (c.norm _).trans_le (hz x j i), ?_⟩
    have lt := h (m j) (b j) (hb j)
    rw [w.sup_sub_comm] at lt
    exact (w.le_sup (z y j - φ ∘ z x j) i).trans lt.le
  have mem : (P x, P y) ∈ S := by
    have he : (P x, P y) = ∑ i, (a i, a i) * ∏ j, (z x j (i j), z y j (i j)) := by
      ext <;> simp [P, Prod.fst_sum, Prod.snd_sum, Prod.fst_prod, Prod.snd_prod]
    rw [he]
    exact sum_mem fun i _ => S.mul_mem
      ⟨ha' i, _, ck _ (ha i) (ha' i), ha' i, by simpa⟩ (prod_mem fun j _ => hzS j _)
  obtain ⟨-, t, ht, -, near⟩ := mem
  change w.v (P y - t) ≤ δ at near
  have h₁ : w.v (φ (P x)) ≤ δ := (c.norm _).trans_le small
  have h₂ : w.v (t - φ (P x)) ≤ δ := (ch ht).trans hε
  change δ < w.v (P y) at big
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (φ (P x))
   have q3 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log δ)
   let q4 := DFunLike.coe (World.v w) (P y)
   let q5 := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log δ)
   let q6 := DFunLike.coe (World.v w) t
   let q7 := DFunLike.coe (World.v w) (P y - t)
   let q8 := DFunLike.coe (World.v w) (t - φ (P x))
   let q9 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log δ)) (Tropic.fork Mist.kit 1 (fun h => Real.log δ)
                                           fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q6))
                                           fun h => Real.log q6))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q7) (Real.log δ)) fun h => Real.log q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log δ))
     (Tropic.fork Mist.kit 12 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6)))) }
   have q10 := Tropic.spot_intro Mist.kit q9 0 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log δ)) 17 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit q9 1 (Real.log δ) 17 rfl rfl
   have q12 := Tropic.spot_intro Mist.kit q9 2 (Real.log q2) 17 rfl rfl
   have q13 := Tropic.spot_intro Mist.kit q9 4 (Real.log q4) 17 rfl rfl
   have q14 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log δ)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 3 q5 17 rfl rfl) _ _ q11 _ _ q13 q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q3) _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.spot_intro Mist.kit q9 6 (Real.log q6) 17 rfl rfl
   have q18 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q6)
   have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 5 _ 17 rfl rfl) _ _ q17 _ _ q13 q18
   have q20 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q2)
   have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 7 _ 17 rfl rfl) _ _ q12 _ _ q17 q20
   have q22 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q26 := fun (q24 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 δ)) => have q25 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 δ)) (Tropic.Op.leSub Mist.kit q4 δ) q24 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit δ q4) big q25 :)
   have q28 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 δ)) (Tropic.Op.leSub Mist.kit q8 δ) h₂
   have q29 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (t - φ (P x))
   have q31 := fun (q27 : ¬Tropic.Good Mist.kit true false δ) => Mist.Rule.bridge_np q8 δ true q28 q27 (And.left q29)
   have q33 := Tropic.spot_intro Mist.kit q9 9 (Real.log q7) 17 rfl rfl
   have q34 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q4)
   have q35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 10 _ 17 rfl rfl) _ _ q13 _ _ q33 q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q35)
   have q37 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log δ)
   have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 8 _ 17 rfl rfl) _ _ q11 _ _ q33 q37
   have q39 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q36)
   have q40 := @Mist.Ultra.sub _ _ _ (P y) t (@World.instUltraComplexVFin p e)
   have q43 := Mist.Rule.bridge_pn q4 δ false q26 (Classical.byContradiction q31)
   have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 δ)) (Tropic.Op.leSub Mist.kit q7 δ) near
   have q47 := Tropic.spot_intro Mist.kit q9 10 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) 17 rfl rfl
   have q54 := fun (q32 : ¬DFunLike.coe (World.v w) (P y) ≤ q6) => have q41 := (Tropic.Op.orElim _ _ (And.right (And.right q40)) q32 :); have q42 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q4))
     (Tropic.Op.eqSub Mist.kit q7 q4) q41 :); have q44 := (Mist.Rule.bridge_np q7 q4 false (Tropic.Step.of_zero _ _ false q42) q43 :); have q46 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q9 8 _ 17 rfl rfl)
     (Mist.Rule.bridge_lr q7 δ false q45 q44) :); have q48 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) false (Mist.Rule.bridge_eq _ _ q42) :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 8))) q46 (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q47 q48) :); have q52 := (fun (q50 : Tropic.Good Mist.kit true true δ) => Mist.Rule.bridge_np q7 q4 false
     (Tropic.Step.of_zero _ _ false q42) q43 (Mist.Rule.bridge_nn q7 δ true q45 q50) :); (Tropic.Lin.finish Mist.kit q9 true q5 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro Mist.kit q9 3 q5 17 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                                                            (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q49) 0
                                                                                            (@Tropic.checked _ q9 _ 17 rfl rfl) (Mist.Rule.bridge_s q4 δ false q26 q52) :)
   have q55 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) (Tropic.Op.leSub Mist.kit q4 q6) (Classical.byContradiction q54)
   have q57 := Tropic.spot_intro Mist.kit q9 12 (Real.log q8) 17 rfl rfl
   have q58 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q6)
   have q59 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 13 _ 17 rfl rfl) _ _ q17 _ _ q57 q58
   have q60 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q59)
   have q61 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log δ)
   have q62 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 11 _ 17 rfl rfl) _ _ q11 _ _ q57 q61
   have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q64 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q60)
   have q69 := fun (q67 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q4 δ false q26 (Classical.byContradiction q31) (Mist.Rule.bridge_nn q4 q6 true q55 q67)
   have q73 := Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q9 5 _ 17 rfl rfl) (Mist.Rule.bridge_lr q4 q6 false q55 q43)
   have q74 := Tropic.spot_intro Mist.kit q9 13 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6)) 17 rfl rfl
   have q81 := fun (q56 : ¬q6 ≤ DFunLike.coe (World.v w) (φ (P x))) => have q65 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ t _ (@World.instUltraComplexVFin p e)))) q56 :); have q66 := (@Iff.mp _
     (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q6)) (Tropic.Op.eqSub Mist.kit q8 q6) q65 :); have q70 := (Mist.Rule.bridge_np q8 q6 false (Tropic.Step.of_zero _ _ false q66) q69 :);
     have q71 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q9 11 _ 17 rfl rfl) (Mist.Rule.bridge_lr q8 δ false q28 q70) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 11))) q71 :); have q75 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6)) false (Mist.Rule.bridge_eq _ _ q66) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5))) q73 (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q74 q75) :); have q79 := (fun (q77 : Tropic.Good Mist.kit true true δ) => Mist.Rule.bridge_np q8 q6 false (Tropic.Step.of_zero _ _ false q66) q69
     (Mist.Rule.bridge_nn q8 δ true q28 q77) :); (Tropic.Lin.finish Mist.kit q9 true q5 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro Mist.kit q9 3 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))))))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 13))))
                                                    (Tropic.Lin.plus _ _ _ _ _ q72 _ q76) 0 (@Tropic.checked _ q9 _ 17 rfl rfl) (Mist.Rule.bridge_s q4 δ false q26 q79) :)
   have q82 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q2)) (Tropic.Op.leSub Mist.kit q6 q2) (Classical.byContradiction q81)
   have q85 := fun (q23 : Tropic.Good Mist.kit true true q2) => have q83 := (Mist.Rule.bridge_nn q4 q6 true q55 (Mist.Rule.bridge_nn q6 q2 true q82 q23) :); (Mist.Rule.bridge_pn q4 δ false q26 (Classical.byContradiction q31) q83 :)
   have q86 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 δ)) (Tropic.Op.leSub Mist.kit q2 δ) h₁
   have q87 := Tropic.Lin.ofGood _ _ true q5 true _ _ q10 (Mist.Rule.bridge_lr q2 δ false q86 q85)
   have q88 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q87
   have q89 := Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q9 7 _ 17 rfl rfl) (Mist.Rule.bridge_lr q6 q2 false q82 q69)
   have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q89
   have q94 := fun (q91 : Tropic.Good Mist.kit true true δ) => have q92 := (Mist.Rule.bridge_nn q6 q2 true q82 (Mist.Rule.bridge_nn q2 δ true q86 q91) :);
     (Mist.Rule.bridge_pn q4 δ false q26 (Classical.byContradiction q31) (Mist.Rule.bridge_nn q4 q6 true q55 q92) :)
   have q95 := Tropic.Lin.finish Mist.kit q9 true q5 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
     (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q90) 0 (@Tropic.checked _ q9 _ 17 rfl rfl)
     (Mist.Rule.bridge_s q4 δ false q26 q94)
   exact Classical.byContradiction (fun (q1 : ¬False) => q95))

/-- Uniform bound on local differents via separation. -/
public theorem diff_bound [MetricKit] [X.Standard] [X.Algebraic] [NumberField F]
    (d : X.Defined F) {r s : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hrs : r < s) (hs : s ≤ 1) :
    ∃ C : ℝ, ∀ (K L : Amb) [NumberField K] [NumberField L], F ≤ K → K ≤ L →
      ∀ (p : Nat.Primes) (e : Pad p),
      let w := World.fin e
      ∀ x, X.Rat (L ⊔ ur e) x →
      (∀ g ∈ inertia e, Fixes g K → X.chord w x (X.act g x) ≤ s → Fixes g L) →
      (∀ y, r < X.chord w x y → X.chord w x y ≤ s →
        Distinguish X w (K ⊔ ur e) δ x y) →
      localDiff L e ≤ localDiff K e + C := by
  obtain ⟨ε, hε, hεδ, carry⟩ := transfer X d hδ
  refine ⟨-Real.log ε, ?_⟩
  intro K L _ _ hK hL p e w x hx sep test
  rw [← sub_eq_add_neg]
  by_contra! hd
  have rpos := hδ.le.trans hδr
  have spos := rpos.trans hrs.le
  have cont := exists_continuation hL rpos hrs hε (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := Tropic.Step.one Mist.kit
                                                       have q3 := Tropic.Op.subRow Mist.kit (Real.log ε) (Real.log q2)
                                                       let q4 := Tropic.Op.sub Mist.kit (Real.log ε) (Real.log q2)
                                                       let q5 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2)
                                                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log ε) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log ε) (Real.log δ)) fun h =>
                                                                                               Real.log δ))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log δ) (Real.log r)) fun h => Real.log r)
                                                         (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log s) (Real.log r)) (Tropic.fork Mist.kit 8 (fun h => Real.log s) fun h => Tropic.Op.sub Mist.kit (Real.log s)
                                                         (Real.log q2)))) }
                                                       have q6 := Tropic.spot_intro Mist.kit q5 1 (Real.log q2) 21 rfl rfl
                                                       have q7 := Tropic.spot_intro Mist.kit q5 2 (Real.log ε) 21 rfl rfl
                                                       have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q5 0 q4 21 rfl rfl) _ _ q6 _ _ q7 q3
                                                       have q9 := Tropic.spot_intro Mist.kit q5 3 (Tropic.Op.sub Mist.kit (Real.log ε) (Real.log δ)) 21 rfl rfl
                                                       have q10 := Tropic.spot_intro Mist.kit q5 4 (Real.log δ) 21 rfl rfl
                                                       have q11 := Tropic.Op.subRow Mist.kit (Real.log ε) (Real.log δ)
                                                       have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q7 q11)
                                                       have q13 := Tropic.spot_intro Mist.kit q5 5 (Tropic.Op.sub Mist.kit (Real.log δ) (Real.log r)) 21 rfl rfl
                                                       have q14 := Tropic.spot_intro Mist.kit q5 6 (Real.log r) 21 rfl rfl
                                                       have q15 := Tropic.Op.subRow Mist.kit (Real.log δ) (Real.log r)
                                                       have q16 := Tropic.spot_intro Mist.kit q5 9 (Tropic.Op.sub Mist.kit (Real.log s) (Real.log q2)) 21 rfl rfl
                                                       have q17 := Tropic.spot_intro Mist.kit q5 8 (Real.log s) 21 rfl rfl
                                                       have q18 := Tropic.Op.subRow Mist.kit (Real.log s) (Real.log q2)
                                                       have q19 := Tropic.spot_intro Mist.kit q5 7 (Tropic.Op.sub Mist.kit (Real.log s) (Real.log r)) 21 rfl rfl
                                                       have q20 := Tropic.Op.subRow Mist.kit (Real.log s) (Real.log r)
                                                       have q21 := Tropic.Lin.radd Mist.kit q5 (Tropic.Op.sub Mist.kit (Real.log s) (Real.log r)) (Tropic.Pack.spot (Nat.pow 21 7)) q19 (Real.log r) (Tropic.Pack.spot (Nat.pow 21 6)) q14
                                                         (Real.log s) (Tropic.Pack.spot (Nat.pow 21 8)) q17 q20
                                                       have q22 := Tropic.Lin.rzNeg Mist.kit q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 8)))) q21
                                                       have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q6 _ _ q17 q18)
                                                       have q24 := Tropic.Lin.rzPlus Mist.kit q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 4)))) (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q10 q15) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                                         (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot
                                                         (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) q23
                                                       have q25 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q24)
                                                       have q30 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit ε δ)) (Tropic.Op.leSub Mist.kit ε δ) hεδ
                                                       have q36 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit δ r)) (Tropic.Op.leSub Mist.kit δ r) hδr
                                                       have q40 := fun (q38 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit s r)) => have q39 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit s r))
                                                         (Tropic.Op.leSub Mist.kit s r) (Tropic.Step.sign_cover _ _ q38) :); (Iff.mp (Tropic.Op.ltNot Mist.kit r s) hrs q39 :)
                                                       have q55 := fun (q1 : ¬ε ≤ 1) => have q28 := (fun (q26 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit ε q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ ε q2)
                                                         (@Tropic.Step.sign_cover _ _ q26)) :); have q29 := (Mist.Rule.bridge_np ε q2 false (Classical.byContradiction q28) (Tropic.Step.pos_one Mist.kit) :);
                                                         have q31 := (Tropic.Lin.ofGood Mist.kit q5 true q4 true (Tropic.Op.sub Mist.kit (Real.log ε) (Real.log δ)) (Tropic.Pack.spot (Nat.pow 21 3)) q9
                                                         (Mist.Rule.bridge_lr ε δ false q30 q29) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q31 :); have q35 := (fun
                                                         (q33 : Tropic.Good Mist.kit true true δ) => Mist.Rule.bridge_np ε q2 false (Classical.byContradiction q28) (Tropic.Step.pos_one Mist.kit) (Mist.Rule.bridge_nn ε δ true q30 q33) :);
                                                         have q37 := (Tropic.Lin.ofGood Mist.kit q5 true q4 true (Tropic.Op.sub Mist.kit (Real.log δ) (Real.log r)) (Tropic.Pack.spot (Nat.pow 21 5)) q13
                                                         (Mist.Rule.bridge_lr δ r false q36 q35) :); have q44 := (fun (q41 : Tropic.Good Mist.kit true true r) => have q42 := (Mist.Rule.bridge_nn ε δ true q30
                                                         (Mist.Rule.bridge_nn δ r true q36 q41) :); (Mist.Rule.bridge_np ε q2 false (Classical.byContradiction q28) (Tropic.Step.pos_one Mist.kit) q42 :) :);
                                                         have q45 := (Mist.Rule.bridge_l s r false (Classical.byContradiction q40) q44 :); have q46 := (Mist.Rule.bridge_np s r false (Classical.byContradiction q40) q44 :);
                                                         have q47 := (Mist.Rule.bridge_lr s q2 false (@Iff.mp _ _ (@Tropic.Op.leSub _ s q2) hs) q46 :); have q48 := (Tropic.Lin.ofGood Mist.kit q5 true q4 true (Tropic.Op.sub Mist.kit
                                                         (Real.log s) (Real.log q2)) (Tropic.Pack.spot (Nat.pow 21 9)) q16 q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7))
                                                         (Tropic.Lin.ofGood _ _ true q4 false _ _ q19 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 5))) q37 _ q49 :); have q52 := (fun (q51 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit ε q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ ε q2) q51) :);
                                                         have q53 := (Mist.Rule.bridge_s ε q2 false q52 (Tropic.Step.pos_one Mist.kit) :);
                                                         (Tropic.Lin.finish Mist.kit q5 true q4 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q50) 0 (@Tropic.checked _ q5 _ 21 rfl rfl) q53 :)
                                                       exact Classical.byContradiction q55)) hd
    (frame_mem X w x hx) (frame_le X w x)
  obtain ⟨φ, c, hφ, i, hi⟩ := cont (fun g hg fix small =>
    sep g hg fix ((chord_le_frame X w x _
      (frame_conj X w x ((d.mono hK).pv fix))).trans (w.sup_le spos small)))
  obtain ⟨y, near, all⟩ := carry p e K L hK hL φ c x hx
  let z := frame X w x
  have hs' : w.sup (φ ∘ z - z) ≤ s := w.sup_le spos hφ
  have hr' : r < w.sup (φ ∘ z - z) := hi.trans_le (w.le_sup (φ ∘ z - z) i)
  have eq : X.chord w x y = w.sup (φ ∘ z - z) := by
    rw [← frame_dist, w.sup_sub_comm]
    apply w.sup_eq_of_sub_lt
    rw [sub_sub_sub_cancel_right, w.sup_sub_comm]
    exact near.trans (hδr.trans_lt hr')
  exact compatible X hL (d.mono (hK.trans hL)) hδ.le hεδ c hx all
    (test y (by rwa [eq]) (by rwa [eq]))

end SAV.Trap
