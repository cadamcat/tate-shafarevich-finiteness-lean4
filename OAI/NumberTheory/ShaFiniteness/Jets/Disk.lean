-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Section.Perturb
public import OAI.NumberTheory.ShaFiniteness.Jets.Conjugate
public import OAI.NumberTheory.RankCircuits.EC.DiskMax
public import Mathlib.Analysis.Complex.AbsMax

/-!
## Open disks and maximum principle, uniformly over all worlds

We always work on the algebraically closed field itself. At finite places,
including bad reduction, the maximum principle follows directly from
Green's kernel identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter Topology

structure Disk (E : Geo) (w : World) where
  center : Pt
  r : ℝ
  pos : 0 < r
  small : w.loss 2 * r ≤ 1

namespace Disk

variable {E : Geo} {w : World} (D : Disk E w) {P Q : Pt} {f g : FF E} {A B : ℝ}

def dist (P) := E.rho w (P - D.center)
instance : Membership Pt (Disk E w) := ⟨fun D P => D.dist P < D.r⟩
lemma mem_iff : P ∈ D ↔ E.rho w (P - D.center) < D.r := Iff.rfl
lemma mem : D.center ∈ D := by simp [mem_iff, D.pos]
lemma le_one : D.r ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := Tropic.Step.one Mist.kit
                              have q3 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q2)
                              let q4 := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q2)
                              have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q6 := World.loss w 2
                              let q7 := Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)
                              let q8 := Tropic.Op.mul Mist.kit q6 D.r
                              let q9 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D.r)) (Real.log q8)
                              let q10 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                       (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 q2) fun h => q2)) (Tropic.fork Mist.kit 5
                                                                       (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Mist.Rule.scale 69315 q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                       (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Mist.Rule.nat 2))))) (Tropic.fork Mist.kit 11
                                (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) (Tropic.fork Mist.kit 10 (fun h => Real.log q2) fun h => q7))
                                (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D.r)) (Tropic.fork Mist.kit 14 (fun h => q9) (Tropic.fork Mist.kit 15
                                (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2))))) }
                              have q11 := Tropic.spot_intro Mist.kit q10 4 q4 9610692967 rfl rfl
                              have q12 := Tropic.spot_intro Mist.kit q10 2 (Mist.Rule.scale 69314 q2) 9610692967 rfl rfl
                              have q13 := Tropic.spot_intro Mist.kit q10 0 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                              have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q3)
                              have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314
                                (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q14 69315)
                              have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000
                                (@Mist.Rule.scale_row _ 100000))) _ q15
                              have q17 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q10 _ (@Tropic.Lin.rscale _ q10 _ _ (@Tropic.spot_intro _ q10 5 _ 9610692967 rfl rfl) q2 _ (@Tropic.spot_intro _ q10 3 q2 9610692967 rfl rfl) 1 69315
                                (@Mist.Rule.scale_row q2 69315))) 69314
                              have q18 := Tropic.spot_intro Mist.kit q10 5 (Mist.Rule.scale 69315 q2) 9610692967 rfl rfl
                              have q19 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q2)
                              have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 6 _ 9610692967 rfl rfl) _ _ q18 _ _ q13 q19
                              have q21 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzTimes _ _ _ q20 69314)
                              have q22 := Tropic.spot_intro Mist.kit q10 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                              have q23 := Tropic.spot_intro Mist.kit q10 8 (Real.log q6) 9610692967 rfl rfl
                              have q24 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log (Mist.Rule.nat 2))
                              have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 7 _ 9610692967 rfl rfl) _ _ q22 _ _ q23 q24
                              have q26 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) 100000
                              have q27 := Tropic.spot_intro Mist.kit q10 10 (Real.log q2) 9610692967 rfl rfl
                              have q28 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q2)
                              have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 9 _ 9610692967 rfl rfl) _ _ q27 _ _ q23 q28
                              have q30 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzTimes _ _ _ q29 100000)
                              have q31 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q30)
                              have q32 := Tropic.Step.of_zero Mist.kit (Real.log q2) true Real.log_one
                              have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q27 q32) 100000
                              have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q31) _ q33
                              have q35 := Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q10 6 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                              have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) q35 69314
                              have q38 := Tropic.spot_intro Mist.kit q10 11 q7 9610692967 rfl rfl
                              have q39 := Tropic.spot_intro Mist.kit q10 12 (Real.log D.r) 9610692967 rfl rfl
                              have q40 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q2)
                              have q41 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q27 _ _ q39 q40)
                              have q42 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q10 _ _ q23 _ _ q39 _ _ (@Tropic.spot_intro _ q10 13 _ 9610692967 rfl rfl) rfl)
                              have q43 := Tropic.spot_intro Mist.kit q10 14 q9 9610692967 rfl rfl
                              have q44 := Tropic.Lin.radd _ _ _ _ q43 _ _ (@Tropic.spot_intro _ q10 15 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q10 13 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _)
                              have q45 := Tropic.spot_intro Mist.kit q10 16 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) 9610692967 rfl rfl
                              have q46 := Tropic.spot_intro Mist.kit q10 15 (Real.log q8) 9610692967 rfl rfl
                              have q47 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q2)
                              have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q45 _ _ q27 _ _ q46 q47) _ (Tropic.Lin.rzNeg _ _ _ q29)
                              have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42) _ (Tropic.Lin.rzPlus _ _ _ q44 _ q48)
                              have q50 := Tropic.Step.of_zero Mist.kit (Real.log q2) false Real.log_one
                              have q51 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q49) (Tropic.Pack.spot (Nat.pow 9610692967 10)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q50)
                              have q68 := fun (q66 : ¬Tropic.Good Mist.kit true false q2) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q66)
                              have q77 := Tropic.spot_intro Mist.kit q10 9 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) 9610692967 rfl rfl
                              have q99 := fun (q97 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q97)
                              have q115 := fun (q1 : ¬D.r ≤ 1) => have q60 := (fun (q58 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit D.r q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ _ q2) (@Tropic.Step.sign_cover _ _ q58)) :);
                                have q62 := (fun (q57 : Tropic.Good Mist.kit false false D.r) => Mist.Rule.bridge_np D.r q2 false (Classical.byContradiction q60) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit D.r true q57) :);
                                have q72 := (fun (q70 : ¬Tropic.Good Mist.kit true false D.r) => Mist.Rule.bridge_np D.r q2 false (Classical.byContradiction q60) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.sign_cover _ _ q70) :);
                                have q82 := (fun (q81 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ _ q2) q81) :); have q83 := (Mist.Rule.bridge_s D.r q2 false q82
                                (Tropic.Step.pos_one Mist.kit) :); have q85 := (fun (q37 : ¬(q6 = 2 ∧ ¬Mist.Ultra (World.v w))) => have q53 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q37) :); have q54 := (@Iff.mp (q6 = 1)
                                (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q2)) (Tropic.Op.eqSub Mist.kit q6 q2) q53 :); have q56 := (fun (q52 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_np q6 q2 false
                                (Tropic.Step.of_zero _ _ false q54) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q6 true q52) :); have q63 := (Tropic.Step.prod_nz Mist.kit q6 D.r q8 rfl q56 q62 :);
                                have q64 := (Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q63) :); have q69 := (Mist.Rule.bridge_nn q6 q2 false (Tropic.Step.of_zero _ _ false q54) (Classical.byContradiction q68) :);
                                have q73 := (Tropic.Step.prod_sign Mist.kit q6 D.r q8 (@Eq.refl ℝ q8) false false q69 (Classical.byContradiction q72) :); have q75 := (fun (q65 : Tropic.Good Mist.kit true true q8) =>
                                Tropic.Step.prod_nz Mist.kit q6 D.r q8 (@Eq.refl ℝ q8) q56 q62 (Tropic.Step.sign_zero _ _ q73 q65) :); have q76 := (Mist.Rule.bridge_lr q8 q2 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q2)
                                (@small E w D)) q75 :); have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q54) :); have q79 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q45 q76) (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q77 q78) :);
                                have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q64) _ q79 :); (Tropic.Lin.finish Mist.kit q10 true q7 true
                                (Tropic.Pack.spot (Nat.pow 9610692967 11)) q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9610692967 11)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9610692967 14)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9610692967 16)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))))))) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Pack.spot (Nat.pow 9610692967 9)))))
                                (Tropic.Lin.plus _ _ _ _ _ q51 _ q80) 0 (@Tropic.checked _ q10 _ 9610692967 rfl rfl) q83 :) :); have q86 := (@Iff.mp (q6 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 (Mist.Rule.nat 2)))
                                (Tropic.Op.eqSub Mist.kit q6 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q85)) :); have q87 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log
                                (Mist.Rule.nat 2))) false (Mist.Rule.bridge_eq _ _ q86) :); have q88 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q10 7 _ 9610692967 rfl rfl) q87 :); have q89 := (Tropic.Lin.times _ _ _ _
                                (Tropic.Pack.spot (Nat.pow 9610692967 7)) q88 100000 :); have q93 := (fun (q91 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_np q6 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q86)
                                (Mist.Rule.pos_nat 0) (Tropic.Step.of_zero Mist.kit q6 true q91) :); have q94 := (Tropic.Step.prod_nz Mist.kit q6 D.r q8 rfl q93 q62 :); have q95 := (Tropic.Step.of_zero Mist.kit q9 true
                                (Mist.Rule.log_mul _ _ _ rfl q94) :); have q100 := (Mist.Rule.bridge_nn q6 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q86) (Classical.byContradiction q99) :);
                                have q101 := (Tropic.Step.prod_sign Mist.kit q6 D.r q8 (@Eq.refl ℝ q8) false false q100 (Classical.byContradiction q72) :); have q103 := (fun (q96 : Tropic.Good Mist.kit true true q8) =>
                                Tropic.Step.prod_nz Mist.kit q6 D.r q8 (@Eq.refl ℝ q8) q93 q62 (Tropic.Step.sign_zero _ _ q101 q96) :); have q104 := (Mist.Rule.bridge_lr q8 q2 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q2)
                                (@small E w D)) q103 :); have q109 := (fun (q90 : Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q6 q2)) => have q105 := (Mist.Rule.bridge_l q6 q2 false q90 (Tropic.Step.pos_one Mist.kit) :);
                                have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q45 q104) (Tropic.Pack.spot (Nat.pow 9610692967 9))
                                (Tropic.Lin.ofGood _ _ true q7 false _ _ q77 q105) :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q95) _ q106 :);
                                (Tropic.Lin.finish Mist.kit q10 true q7 true (Tropic.Pack.spot (Nat.pow 9610692967 11)) q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 11)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 14)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 16)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))))))) (Tropic.Pack.spot
                                (Nat.pow 9610692967 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Pack.spot
                                (Nat.pow 9610692967 9))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q107) 0 (@Tropic.checked _ q10 _ 9610692967 rfl rfl) q83 :) :); have q110 := (Mist.Rule.bridge_np q6 (Mist.Rule.nat 2) false
                                (Tropic.Step.of_zero _ _ false q86) (Mist.Rule.pos_nat 0) :); have q111 := (Mist.Rule.bridge_lr q6 q2 false (Tropic.Step.sign_cover _ _ q109) q110 :); have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 9610692967 9))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q77 q111) 100000 :); have q113 := (Tropic.Lin.plus _ _ _ _ _ q36 _ (Tropic.Lin.plus _ _ _ _ _ q89 _ q112) :);
                                (Tropic.Lin.finish Mist.kit q10 true q4 true (Tropic.Pack.spot (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 1)) 100000))))
                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 9610692967 3)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 4)) (Tropic.Pack.spot (Nat.pow 9610692967 2)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 9610692967 6)) (Tropic.Pack.spot (Nat.pow 9610692967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 100000)
                                   (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9610692967 8)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9610692967 6))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9610692967 9))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q113) 69314 (@Tropic.checked _ q10 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                              exact Classical.byContradiction q115)

def shell : Filter Pt := comap D.dist (𝓝[<] D.r)

lemma near : ∀ᶠ P in D.shell, P ∈ D := tendsto_comap self_mem_nhdsWithin

lemma dist_lim : Tendsto D.dist D.shell (𝓝 D.r) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

lemma far {a : ℝ} (ha : a < D.r) : ∀ᶠ P in D.shell, a < E.rho w (P - D.center) :=
  D.dist_lim.eventually (lt_mem_nhds ha)

lemma avoid (Q) : ∀ᶠ P in D.shell, P ≠ Q := by
  by_cases h : Q ∈ D
  · exact (D.far (D.mem_iff.mp h)).mono fun P hp => by rintro rfl; exact lt_irrefl _ hp
  · exact D.near.mono fun P hp => by rintro rfl; exact h hp

lemma generic : D.shell ≤ cofinite := by
  exact le_cofinite_iff_eventually_ne.mpr D.avoid

section Ultra

variable [Mist.Ultra w.v]

lemma eq_disk (hp : P ∈ D) (Q) : Q ∈ D ↔ E.rho w (Q-P) < D.r := by
  rw [D.mem_iff] at *
  have h : Q-D.center = (Q-P)+(P-D.center) := by abel
  rw [h]
  constructor <;> intro h' <;> (first
                                | (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   let q2 := Model.rho E.toModel w (Q - P)
                                   let q3 := Model.rho E.toModel w (Q - P + (P - D.center))
                                   let q4 := Real.log q3
                                   let q5 := Tropic.Op.sub Mist.kit (Real.log D.r) q4
                                   let q6 := Model.rho E.toModel w (P - D.center)
                                   let q7 := Tropic.Op.sup Mist.kit q3 q6
                                   let q8 := Real.log q7
                                   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q10 := World.loss w 2
                                   let q11 := Tropic.Op.mul Mist.kit q10 q7
                                   let q12 := Tropic.Step.one Mist.kit
                                   let q13 := Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q6)
                                   let q14 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log D.r)
                                                                            (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log D.r) fun h => q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4)
                                                                            fun h => Tropic.Op.sub Mist.kit q8 q4) (Tropic.fork Mist.kit 6 (fun h => q8) fun h => Real.log q10))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9
                                     (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q10) q8) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) (Tropic.fork Mist.kit 10 (fun h =>
                                     Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q12) fun h => q13) (Tropic.fork Mist.kit 14 (fun h =>
                                     Real.log q6) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q6)))) }
                                   have q15 := Tropic.spot_intro Mist.kit q14 2 (Real.log D.r) 27 rfl rfl
                                   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 3 q5 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q4 27 rfl rfl) _ _ q15 (Tropic.Op.subRow Mist.kit (Real.log D.r) q4)
                                   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 5 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q4 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl)
                                     (Tropic.Op.subRow Mist.kit q8 q4)
                                   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                                   have q19 := Tropic.spot_intro Mist.kit q14 1 (Real.log q2) 27 rfl rfl
                                   have q20 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q2)
                                   have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 0 _ 27 rfl rfl) _ _ q19 _ _ q15 q20
                                   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 7 _ 27 rfl rfl) q8 _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) _ _
                                     (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 10 _ 27 rfl rfl) _ _
                                     (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                                   have q23 := Tropic.spot_intro Mist.kit q14 7 (Real.log q10) 27 rfl rfl
                                   have q24 := Tropic.spot_intro Mist.kit q14 12 (Real.log q12) 27 rfl rfl
                                   have q25 := Mist.Rule.eq_log _ q12 (@World.loss_ultra _ qi1 2)
                                   have q26 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q23 _ _ q24 q25)
                                   have q27 := Tropic.spot_intro Mist.kit q14 11 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) 27 rfl rfl
                                   have q28 := Tropic.spot_intro Mist.kit q14 10 (Real.log q11) 27 rfl rfl
                                   have q29 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q11)
                                   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q19 q29) _ q26
                                   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q30)
                                   have q38 := fun (q36 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q6)) => have q37 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q6))
                                     (Tropic.Op.leSub Mist.kit D.r q6) q36 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q6 D.r) hp q37 :)
                                   have q39 := Mist.Rule.bridge_pn D.r q6 false q38 (@And.left _ _ (@Model.rho_basic _ w _))
                                   have q41 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
                                   have q45 := Tropic.spot_intro Mist.kit q14 14 (Real.log q6) 27 rfl rfl
                                   have q46 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q6)
                                   have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 13 q13 27 rfl rfl) _ _ q45 _ _ q15 q46
                                   have q48 := Tropic.spot_intro Mist.kit q14 15 (Tropic.Op.sub Mist.kit q8 (Real.log q6)) 27 rfl rfl
                                   have q49 := Tropic.Lin.radd _ _ _ _ q48 _ _ q45 _ _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q6))
                                   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q47) _ q49
                                   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q50) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q30)
                                   have q58 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q12)) (Tropic.Op.leSub Mist.kit q2 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                   have q59 := Mist.Rule.eq_sign _ q12 true (@World.loss_ultra _ qi1 2)
                                   have q65 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_add_rules _ w _ _)))
                                   have q66 := Mist.Rule.eq_sign _ q12 false (@World.loss_ultra _ qi1 2)
                                   let q68 := Model.rho E.toModel w D.center
                                   have q69 := @Iff.mp (q68 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q68 q12)) (Tropic.Op.leSub Mist.kit q68 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                   have q71 := fun (q67 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q68 q12 true q69 q67 (@And.left _ _ (@Model.rho_basic _ w _))
                                   have q72 := @Iff.mpr (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q12) q66 (Classical.byContradiction q71)
                                   have q103 := fun (q101 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q3)) => have q102 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q3))
                                     (Tropic.Op.leSub Mist.kit D.r q3) q101 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q3 D.r) h' q102 :)
                                   have q111 := fun (q1 : ¬q2 < D.r) => have q34 := (fun (q32 : ¬Tropic.Op.le Mist.kit D.r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 D.r) q32) :); have q35 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                     (Tropic.Op.sub Mist.kit D.r q2)) (Tropic.Op.leSub Mist.kit D.r q2) (Classical.byContradiction q34) :); have q40 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q14 0 _ 27 rfl rfl)
                                     (Mist.Rule.bridge_lr D.r q2 false q35 q39) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                     (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q24 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q31) _ q42 :); have q52 := (Tropic.Lin.ofGood _ _ true q13 true _ _
                                     (@Tropic.spot_intro _ q14 0 _ 27 rfl rfl) (Mist.Rule.bridge_lr D.r q2 false q35 q39) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q52 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q24 q41) :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q51) _ q53 :); have q63 := (fun
                                     (q57 : Tropic.Good Mist.kit false false q10) => have q60 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) q59 (Tropic.Step.of_zero Mist.kit q10 true q57) :);
                                     have q61 := (Mist.Rule.bridge_nn D.r q2 true q35 (Mist.Rule.bridge_nn q2 q12 true q58 q60) :); (Mist.Rule.bridge_pn D.r q6 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) q61 :) :); have q76 := (fun
                                     (q64 : Tropic.Good Mist.kit false false q7) => have q73 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q72 (Tropic.Step.of_zero _ _ true q64) :); have q74 := (Mist.Rule.bridge_nn D.r q2 true q35
                                     (Mist.Rule.bridge_nn q2 q11 true q65 q73) :); (Mist.Rule.bridge_pn D.r q6 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) q74 :) :); have q77 := (Tropic.Step.prod_nz Mist.kit q10 q7 q11
                                     (@Eq.refl ℝ q11) q63 q76 :); have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q77) :);
                                     have q79 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) q78 :); have q82 := (fun (q80 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn D.r q6 false q38
                                     (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn D.r q2 true q35 q80) :); have q83 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q27 (Mist.Rule.bridge_lr q2 q11 false q65 q82) :);
                                     have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q83 :); have q93 := (fun (q44 : ¬Tropic.Good Mist.kit false false
                                     (Tropic.Op.sub Mist.kit q7 q3)) => have q55 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q6 q44) :); have q56 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8
                                     (Real.log q6)) true q55 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q48 q56) _ q84 :);
                                     have q87 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q6 q44) :); have q91 := (fun (q86 : Tropic.Good Mist.kit true true q6) =>
                                     have q88 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q72 (Mist.Rule.bridge_nn q7 q6 true q87 q86) :); have q89 := (Mist.Rule.bridge_nn D.r q2 true q35 (Mist.Rule.bridge_nn q2 q11 true q65 q88) :);
                                     (Mist.Rule.bridge_pn D.r q6 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) q89 :) :); (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 27 13))
                                     (Tropic.spot_intro Mist.kit q14 13 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                     (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
                                     (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q85) 0 (@Tropic.checked _ q14 _ 27 rfl rfl) (Mist.Rule.bridge_s D.r q6 false q38 q91) :) :);
                                     have q94 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q93) :); have q95 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 q4) true q94 :);
                                     have q96 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q14 5 _ 27 rfl rfl) q95 :); have q97 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) q78 :);
                                     have q98 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q27 (Mist.Rule.bridge_lr q2 q11 false q65 q82) :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q97 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 11))) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q96 _ q99 :); have q105 := (Tropic.Step.of_zero _ _ true
                                     (Classical.byContradiction q93) :); have q109 := (fun (q104 : Tropic.Good Mist.kit true true q3) => have q106 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q72
                                     (Mist.Rule.bridge_nn q7 q3 true q105 q104) :); have q107 := (Mist.Rule.bridge_nn D.r q2 true q35 (Mist.Rule.bridge_nn q2 q11 true q65 q106) :); (Mist.Rule.bridge_pn D.r q6 false q38 (@And.left _ _
                                     (@Model.rho_basic _ w _)) q107 :) :); (Tropic.Lin.finish Mist.kit q14 true q5 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
                                                                              (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot
                                                                              (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q100) 0
                                                                              (@Tropic.checked _ q14 _ 27 rfl rfl) (Mist.Rule.bridge_s D.r q3 false q103 q109) :)
                                   exact Classical.byContradiction q111)
                                | (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   let q2 := Model.rho E.toModel w (Q - P + (P - D.center))
                                   let q3 := Model.rho E.toModel w (Q - P)
                                   have q4 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q3)
                                   let q5 := Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q3)
                                   let q6 := Model.rho E.toModel w (P - D.center)
                                   let q7 := Tropic.Op.sup Mist.kit q3 q6
                                   let q8 := Real.log q7
                                   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q10 := World.loss w 2
                                   let q11 := Tropic.Op.mul Mist.kit q10 q7
                                   let q12 := Tropic.Step.one Mist.kit
                                   let q13 := Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q6)
                                   let q14 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log D.r)
                                                                            (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log D.r) fun h => q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                            Real.log q3) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q3)) (Tropic.fork Mist.kit 6 (fun h => q8) fun h => Real.log q10))) (Tropic.fork Mist.kit 11
                                     (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q10) q8) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11))
                                     (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q12) fun h => q13)
                                     (Tropic.fork Mist.kit 14 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q6)))) }
                                   have q15 := Tropic.spot_intro Mist.kit q14 4 (Real.log q3) 27 rfl rfl
                                   have q16 := Tropic.spot_intro Mist.kit q14 2 (Real.log D.r) 27 rfl rfl
                                   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 3 q5 27 rfl rfl) _ _ q15 _ _ q16 q4
                                   have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 5 _ 27 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q3))
                                   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                   have q20 := Tropic.spot_intro Mist.kit q14 0 (Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)) 27 rfl rfl
                                   have q21 := Tropic.spot_intro Mist.kit q14 1 (Real.log q2) 27 rfl rfl
                                   have q22 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q2)
                                   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q16 q22) _ q19
                                   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 7 _ 27 rfl rfl) q8 _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) _ _
                                     (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 10 _ 27 rfl rfl) _ _
                                     (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                                   have q25 := Tropic.spot_intro Mist.kit q14 7 (Real.log q10) 27 rfl rfl
                                   have q26 := Tropic.spot_intro Mist.kit q14 12 (Real.log q12) 27 rfl rfl
                                   have q27 := Mist.Rule.eq_log _ q12 (@World.loss_ultra _ qi1 2)
                                   have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q25 _ _ q26 q27)
                                   have q29 := Tropic.spot_intro Mist.kit q14 11 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) 27 rfl rfl
                                   have q30 := Tropic.spot_intro Mist.kit q14 10 (Real.log q11) 27 rfl rfl
                                   have q31 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q11)
                                   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q21 q31) _ q28
                                   have q33 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q32)
                                   have q40 := fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q6)) => have q39 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q6))
                                     (Tropic.Op.leSub Mist.kit D.r q6) q38 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q6 D.r) hp q39 :)
                                   have q41 := Mist.Rule.bridge_pn D.r q6 false q40 (@And.left _ _ (@Model.rho_basic _ w _))
                                   have q43 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
                                   have q47 := Tropic.spot_intro Mist.kit q14 14 (Real.log q6) 27 rfl rfl
                                   have q48 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q6)
                                   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 13 q13 27 rfl rfl) _ _ q47 _ _ q16 q48
                                   have q50 := Tropic.spot_intro Mist.kit q14 15 (Tropic.Op.sub Mist.kit q8 (Real.log q6)) 27 rfl rfl
                                   have q51 := Tropic.Lin.radd _ _ _ _ q50 _ _ q47 _ _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q6))
                                   have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ q51
                                   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q16 q22) _ q52
                                   have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q32)
                                   have q61 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q12)) (Tropic.Op.leSub Mist.kit q2 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                   have q62 := Mist.Rule.eq_sign _ q12 true (@World.loss_ultra _ qi1 2)
                                   have q68 := Mist.Rule.eq_sign _ q12 false (@World.loss_ultra _ qi1 2)
                                   let q70 := Model.rho E.toModel w D.center
                                   have q71 := @Iff.mp (q70 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q70 q12)) (Tropic.Op.leSub Mist.kit q70 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                   have q73 := fun (q69 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q70 q12 true q71 q69 (@And.left _ _ (@Model.rho_basic _ w _))
                                   have q74 := @Iff.mpr (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q12) q68 (Classical.byContradiction q73)
                                   have q104 := fun (q102 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q3)) => have q103 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q3))
                                     (Tropic.Op.leSub Mist.kit D.r q3) q102 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q3 D.r) h' q103 :)
                                   have q112 := fun (q1 : ¬q2 < D.r) => have q36 := (fun (q34 : ¬Tropic.Op.le Mist.kit D.r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 D.r) q34) :); have q37 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                     (Tropic.Op.sub Mist.kit D.r q2)) (Tropic.Op.leSub Mist.kit D.r q2) (Classical.byContradiction q36) :); have q42 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q20
                                     (Mist.Rule.bridge_lr D.r q2 false q37 q41) :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                     (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q26 q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q33) _ q44 :); have q55 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q20
                                     (Mist.Rule.bridge_lr D.r q2 false q37 q41) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q26 q43) :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q54) _ q56 :); have q66 := (fun (q60 : Tropic.Good Mist.kit false false q10) =>
                                     have q63 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) q62 (Tropic.Step.of_zero Mist.kit q10 true q60) :); have q64 := (Mist.Rule.bridge_nn D.r q2 true q37
                                     (Mist.Rule.bridge_nn q2 q12 true q61 q63) :); (Mist.Rule.bridge_pn D.r q6 false q40 (@And.left _ _ (@Model.rho_basic _ w _)) q64 :) :); have q78 := (fun (q67 : Tropic.Good Mist.kit false false q7) =>
                                     have q75 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q74 (Tropic.Step.of_zero _ _ true q67) :); have q76 := (Mist.Rule.bridge_nn q2 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11) (@And.left _ _
                                     (@Model.rho_add_rules _ w _ _))) q75 :); (Mist.Rule.bridge_pn D.r q6 false q40 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn D.r q2 true q37 q76) :) :);
                                     have q79 := (Tropic.Step.prod_nz Mist.kit q10 q7 q11 (@Eq.refl ℝ q11) q66 q78 :); have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8)
                                     (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q79) :); have q81 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) q80 :); have q84 := (fun
                                     (q82 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn D.r q6 false q40 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn D.r q2 true q37 q82) :);
                                     have q85 := (Mist.Rule.bridge_lr q2 q11 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 27 9)) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q29 q85) :); have q95 := (fun (q46 : ¬Tropic.Good Mist.kit false false
                                     (Tropic.Op.sub Mist.kit q7 q3)) => have q58 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q6 q46) :); have q59 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8
                                     (Real.log q6)) true q58 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q50 q59) _ q86 :);
                                     have q89 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q6 q46) :); have q93 := (fun (q88 : Tropic.Good Mist.kit true true q6) =>
                                     have q90 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q74 (Mist.Rule.bridge_nn q7 q6 true q89 q88) :); have q91 := (Mist.Rule.bridge_nn q2 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11)
                                     (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q90 :); (Mist.Rule.bridge_pn D.r q6 false q40 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn D.r q2 true q37 q91) :) :);
                                     (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro Mist.kit q14 13 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                     (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q87) 0 (@Tropic.checked _ q14 _ 27 rfl rfl)
                                     (Mist.Rule.bridge_s D.r q6 false q40 q93) :) :); have q96 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q95) :); have q97 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8
                                     (Real.log q3)) true q96 :); have q98 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q14 5 _ 27 rfl rfl) q97 :); have q99 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _
                                     (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) q80 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))
                                     (Tropic.Lin.ofGood _ _ true q5 true _ _ q29 q85) :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q98 _ q100 :); have q106 := (Tropic.Step.of_zero _ _ true
                                     (Classical.byContradiction q95) :); have q110 := (fun (q105 : Tropic.Good Mist.kit true true q3) => have q107 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q74
                                     (Mist.Rule.bridge_nn q7 q3 true q106 q105) :); have q108 := (Mist.Rule.bridge_nn q2 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q107 :);
                                     (Mist.Rule.bridge_pn D.r q6 false q40 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn D.r q2 true q37 q108) :) :);
                                     (Tropic.Lin.finish Mist.kit q14 true q5 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                        (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q101) 0
                                        (@Tropic.checked _ q14 _ 27 rfl rfl) (Mist.Rule.bridge_s D.r q3 false q104 q110) :)
                                   exact Classical.byContradiction q112))

private lemma shell_neBot_fin : D.shell.NeBot := by
  have := E.rim_neBot w D.pos D.le_one
  apply Filter.Tendsto.neBot (f := fun z => pr z + D.center) (x := E.rim w D.r)
  rw [shell, tendsto_comap_iff]
  simpa [Function.comp_def, dist] using
    (show Tendsto (fun z => E.rho w (pr z)) (E.rim w D.r) (𝓝[<] D.r) from tendsto_comap)

lemma delta_const (hQ : Q ∉ D) (hp : P ∈ D) :
    E.delta w (P-Q) = E.delta w (D.center-Q) := by
  have h : D.r ≤ E.rho w (Q-D.center) := le_of_not_gt hQ
  have h' : D.r ≤ E.rho w (Q-P) := le_of_not_gt ((D.eq_disk hp Q).not.mp hQ)
  rw [D.mem_iff] at hp
  apply le_antisymm
  · rw [show P-Q = D.center-Q + (P-D.center) by abel]
    exact delta_add_lt (by rw [E.rho_sub_swap w D.center]; exact hp.trans_le h)
  · rw [show D.center-Q = P-Q + (D.center-P) by abel]
    exact delta_add_lt (by rw [E.rho_sub_swap w D.center, E.rho_sub_swap w P Q]; exact hp.trans_le h')

lemma delta_shell (hp : P ∈ D) (hQ : Q ∈ D) :
    ∀ᶠ X in D.shell, E.delta w (P-Q) ≤ E.delta w (X-Q) := by
  have hp' := (D.eq_disk hQ P).mp hp
  filter_upwards [D.near, D.far hp', D.far (D.mem_iff.mp hQ)] with X hx hx' hx''
  rw [E.delta_small w (hp'.trans_le D.le_one),
    E.delta_small w (((D.eq_disk hQ X).mp hx).trans_le D.le_one)]
  rw [show X-D.center = (X-Q)+(Q-D.center) by abel] at hx' hx''
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Model.rho E.toModel w (P - Q)
   let q3 := Model.rho E.toModel w (X - Q)
   let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   let q5 := Model.rho E.toModel w (X - Q + (Q - D.center))
   let q6 := Model.rho E.toModel w (Q - D.center)
   let q7 := Tropic.Op.sup Mist.kit q3 q6
   let q8 := Real.log q7
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := World.loss w 2
   let q11 := Tropic.Op.mul Mist.kit q10 q7
   let q12 := Tropic.Step.one Mist.kit
   let q13 := Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q6)
   let q14 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                            fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q2))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q3))
                                            (Tropic.fork Mist.kit 6 (fun h => q8) fun h => Real.log q10))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q10) q8) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q11))) (Tropic.fork Mist.kit 13
     (Tropic.fork Mist.kit 12 (fun h => Real.log q12) fun h => q13) (Tropic.fork Mist.kit 14 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q6)))) }
   have q15 := Tropic.spot_intro Mist.kit q14 3 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q2)) 27 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit q14 2 (Real.log q2) 27 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit q14 4 (Real.log q5) 27 rfl rfl
   have q18 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q2)
   have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18)
   have q20 := Tropic.spot_intro Mist.kit q14 1 (Real.log q3) 27 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 5 _ 27 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q3))
   have q22 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q4 27 rfl rfl) _ _ q20 _ _ q16 q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 7 _ 27 rfl rfl) q8 _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q26 := Tropic.spot_intro Mist.kit q14 7 (Real.log q10) 27 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit q14 12 (Real.log q12) 27 rfl rfl
   have q28 := Mist.Rule.eq_log _ q12 (@World.loss_ultra _ qi1 2)
   have q29 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q26 _ _ q27 q28)
   have q30 := Tropic.spot_intro Mist.kit q14 11 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q11)) 27 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q14 10 (Real.log q11) 27 rfl rfl
   have q32 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q11)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q17 q32) _ q29
   have q34 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q33)
   have q37 := fun (q35 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q5 q2)) => have q36 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q2)) (Tropic.Op.leSub Mist.kit q5 q2)
     (@Tropic.Step.sign_cover _ _ q35) :); (Iff.mp (Tropic.Op.ltNot Mist.kit q2 q5) hx' q36 :)
   have q43 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
   have q47 := Tropic.spot_intro Mist.kit q14 14 (Real.log q6) 27 rfl rfl
   have q48 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q6)
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 13 q13 27 rfl rfl) _ _ q47 _ _ q17 q48
   have q50 := Tropic.spot_intro Mist.kit q14 15 (Tropic.Op.sub Mist.kit q8 (Real.log q6)) 27 rfl rfl
   have q51 := Tropic.Lin.radd _ _ _ _ q50 _ _ q47 _ _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q6))
   have q52 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q14 6 q8 27 rfl rfl) _ _ (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) rfl
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) _ _ q31 _ _ (@Tropic.spot_intro _ q14 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q33
   have q55 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54)
   have q56 := Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q27 q43)
   have q62 := fun (q60 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q6)) => have q61 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q6)) (Tropic.Op.leSub Mist.kit q5 q6) q60 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q6 q5) hx'' q61 :)
   have q63 := @Iff.mp (q5 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q12)) (Tropic.Op.leSub Mist.kit q5 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q64 := Mist.Rule.eq_sign _ q12 true (@World.loss_ultra _ qi1 2)
   have q67 := fun (q59 : Tropic.Good Mist.kit false false q10) => have q65 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) q64 (Tropic.Step.of_zero Mist.kit q10 true q59) :);
     (Mist.Rule.bridge_pn q5 q6 false q62 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn q5 q12 true q63 q65) :)
   have q69 := Mist.Rule.eq_sign _ q12 false (@World.loss_ultra _ qi1 2)
   let q71 := Model.rho E.toModel w D.center
   have q72 := @Iff.mp (q71 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q71 q12)) (Tropic.Op.leSub Mist.kit q71 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q74 := fun (q70 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q71 q12 true q72 q70 (@And.left _ _ (@Model.rho_basic _ w _))
   have q75 := @Iff.mpr (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q12) q69 (Classical.byContradiction q74)
   have q79 := fun (q68 : Tropic.Good Mist.kit false false q7) => have q76 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q75 (Tropic.Step.of_zero _ _ true q68) :); have q77 := (Mist.Rule.bridge_nn q5 q11 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q5 q11) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q76 :); (Mist.Rule.bridge_pn q5 q6 false q62 (@And.left _ _ (@Model.rho_basic _ w _)) q77 :)
   have q80 := Tropic.Step.prod_nz Mist.kit q10 q7 q11 (@Eq.refl ℝ q11) q67 q79
   have q81 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q80)
   have q82 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) q81
   have q83 := Mist.Rule.bridge_pn q5 q6 false q62 (@And.left _ _ (@Model.rho_basic _ w _))
   have q84 := Mist.Rule.bridge_lr q5 q11 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q5 q11) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q83
   have q85 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q30 q84)
   have q94 := fun (q46 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q3)) => have q57 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q6 q46) :); have q58 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q8 (Real.log q6)) true q57 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q50 q58) _ q85 :);
     have q88 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q6 q46) :); have q92 := (fun (q87 : Tropic.Good Mist.kit true true q6) => have q89 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q75
     (Mist.Rule.bridge_nn q7 q6 true q88 q87) :); have q90 := (Mist.Rule.bridge_nn q5 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q5 q11) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q89 :); (Mist.Rule.bridge_pn q5 q6 false q62
     (@And.left _ _ (@Model.rho_basic _ w _)) q90 :) :); (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro Mist.kit q14 13 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))))))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q86) 0 (@Tropic.checked _ q14 _ 27 rfl rfl) (Mist.Rule.bridge_s q5 q6 false q62 q92) :)
   have q95 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q94)
   have q96 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 (Real.log q3)) true q95
   have q97 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q14 5 _ 27 rfl rfl) q96
   have q98 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q14 9 _ 27 rfl rfl) q81
   have q99 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q30 q84)
   have q100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q97 _ q99
   have q102 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q94)
   have q106 := fun (q101 : Tropic.Good Mist.kit true true q3) => have q103 := (Tropic.Step.prod_sign _ _ q7 q11 rfl _ true q75 (Mist.Rule.bridge_nn q7 q3 true q102 q101) :); have q104 := (Mist.Rule.bridge_nn q5 q11 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q5 q11) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q103 :); (Mist.Rule.bridge_pn q5 q6 false q62 (@And.left _ _ (@Model.rho_basic _ w _)) q104 :)
   have q108 := fun (q1 : ¬q2 ≤ q3) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q39 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
     (Tropic.Op.leSub Mist.kit q2 q3) q38 :); (q1 q39 :) :); have q41 := (Mist.Rule.bridge_pn q2 q3 false q40 (@And.left _ _ (@Model.rho_basic _ w _)) :); have q42 := (Mist.Rule.bridge_l q5 q2 false (Classical.byContradiction q37) q41 :);
     have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q15 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q27 q43) :);
     have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q34) _ q44 :); (Tropic.Lin.finish Mist.kit q14 true q4 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                                               (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
                                                                                               (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))))))
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
                                                                                               (Tropic.Lin.plus _ _ _ _ _ q45 _ q100) 0 (@Tropic.checked _ q14 _ 27 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q40 q106) :)
   exact Classical.byContradiction q108)

lemma max_shell_fin (hf : ∀ Q ∈ D, f.Reg Q) (hp : P ∈ D) :
    ∀ᶠ X in D.shell, w.v (f.eval P) ≤ w.v (f.eval X) := by
  rcases eq_or_ne (f.eval P) 0 with h|h
  · exact Eventually.of_forall fun X => by rw [h, map_zero]; exact w.v.nonneg _
  obtain ⟨d,hd⟩ := exists_div (jump_zero_iff.mpr h).ne
  have hp0 := (hd P).unique (jump_zero_iff.mpr h)
  obtain ⟨c,hc,hf'⟩ := hd.green_eq w
  let cost (Q X : Pt) := d Q • Real.log (E.delta w (X-Q))
  have : ∀ᶠ X in D.shell, ∀ Q ∈ d.support, cost Q P ≤ cost Q X := by
    rw [eventually_all_finset]
    intro Q hQ
    have ne : P ≠ Q := by rintro rfl; exact Finsupp.mem_support_iff.mp hQ hp0
    by_cases hQ' : Q ∈ D
    · filter_upwards [D.delta_shell hp hQ'] with X hx
      exact smul_le_smul_of_nonneg_left (Real.log_le_log
        (E.delta_pos w (sub_ne_zero.mpr ne)) hx) ((hd Q).van_iff.mp (hf Q hQ'))
    filter_upwards [D.near] with X hx
    simp only [cost, D.delta_const hQ' hp, D.delta_const hQ' hx, le_refl]
  filter_upwards [this, (Divisor.generic_zero d).filter_mono D.generic] with X hx hx0
  rw [hf' P hp0, hf' X hx0]
  apply mul_le_mul_of_nonneg_left _ hc.le
  simp only [Divisor.green, Real.exp_le_exp, Divisor.extend_apply]
  exact Finset.sum_le_sum hx

end Ultra

private lemma maximum_inf {s : ℂ ≃+* ℂ} (D : Disk E (.inf s))
    (hf : ∀ Q ∈ D, f.Reg Q) (hp : P ∈ D)
    (hb : ∀ᶠ X in D.shell, ‖s (f.eval X)‖ ≤ B) :
    ‖s (f.eval P)‖ ≤ B := by
  obtain ⟨r, hr, hr'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (eventually_comap.mp hb)
  obtain ⟨R, hrR, hR⟩ := exists_between (max_lt (D.mem_iff.mp hp) hr)
  obtain ⟨hpR, hrR⟩ := max_lt_iff.mp hrR
  have Rpos := (E.rho_nonneg ..).trans_lt hpR
  let C := E.T.chart.symm
  let U := C ⁻¹' Metric.closedBall 0 R
  have hU : IsCompact U := C.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall ..)
  let a := E.auto s D.center
  let Q (t : ℂ) := (E.auto s).symm (inc E a t)
  have q t : E.auto s (Q t) = inc E a t := (E.auto s).apply_symm_apply _
  have eq (t) (ht : ‖C t‖ ≤ R) : D.dist (Q t) = ‖C t‖ := by
    rw [dist, E.rho_inf, map_sub, q]
    simp only [inc, a, add_sub_cancel_left]
    apply norm_pr
    have h := D.small
    rw [World.loss_inf] at h
    exact ht.trans (by linarith)
  let F (t : ℂ) := (galois s f).eval (inc E a t)
  have hd : DifferentiableOn ℂ F (closure U) := by
    rw [hU.isClosed.closure_eq]
    intro t ht
    have ht' : ‖C t‖ ≤ R := by simpa [U] using ht
    have hq : D.dist (Q t) < D.r := by rw [eq t ht']; exact ht'.trans_lt hR
    have hf' : (galois s f).Reg (inc E a t) := by rw [← q, reg_galois]; exact hf _ hq
    exact (analytic hf').differentiableAt.differentiableWithinAt
  have hb' (t) (ht : t ∈ frontier U) : ‖F t‖ ≤ B := by
    have h := C.continuous.frontier_preimage_subset _ ht
    rw [frontier_closedBall _ Rpos.ne'] at h
    have ht' : ‖C t‖ = R := by simpa using h
    unfold F
    rw [← q, eval_galois]
    exact hr' (show R ∈ Set.Ioo r D.r from ⟨hrR,hR⟩) _ ((eq t ht'.le).trans ht')
  let t := C.symm (E.auto s (P-D.center)).up
  have ht : t ∈ U := by simpa [U, t, Pt.norm_up, E.rho_inf] using hpR.le
  have h : inc E a t = E.auto s P := by simp [inc, a, t, C, pr_up]
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hU.isBounded
    ⟨hd.mono subset_closure, hd.continuousOn⟩ hb' (subset_closure ht)
  simpa only [F, h, eval_galois] using this

lemma maximum (hf : ∀ Q ∈ D, f.Reg Q) (hp : P ∈ D)
    (hb : ∀ᶠ X in D.shell, w.v (f.eval X) ≤ B) :
    w.v (f.eval P) ≤ B := by
  cases w with
  | inf => exact D.maximum_inf hf hp hb
  | fin =>
    have := D.shell_neBot_fin
    obtain ⟨_,a,b⟩ := ((D.max_shell_fin hf hp).and hb).exists
    exact a.trans b

instance : D.shell.NeBot := by
  by_contra! h
  have := D.maximum (fun Q _ => reg_one Q) D.mem (B := 0) (by simp [h])
  norm_num at this

/-- Regular and bounded on the disk. -/
structure Holds (f : FF E) (B : ℝ) : Prop where
  reg : ∀ {P}, P ∈ D → f.Reg P
  le : ∀ {P}, P ∈ D → w.v (f.eval P) ≤ B

lemma holds_of_shell (hf : ∀ Q ∈ D, f.Reg Q)
    (hb : ∀ᶠ X in D.shell, w.v (f.eval X) ≤ B) :
    D.Holds f B := ⟨hf _, fun hp => D.maximum hf hp hb⟩

variable {D}

lemma Holds.mono (h : D.Holds f A) (hab : A ≤ B) : D.Holds f B :=
  ⟨h.reg, fun hp => (h.le hp).trans hab⟩

lemma Holds.center (h : D.Holds f A) : w.v (f.eval D.center) ≤ A := h.le D.mem

lemma Holds.nonneg (h : D.Holds f A) : 0 ≤ A := (w.v.nonneg _).trans h.center

lemma Holds.mul (h : D.Holds f A) (k : D.Holds g B) : D.Holds (f*g) (A*B) := by
  refine ⟨fun hp => (h.reg hp).times (k.reg hp), ?_⟩
  intro P hp
  rw [eval_mul (h.reg hp) (k.reg hp), map_mul]
  exact mul_le_mul (h.le hp) (k.le hp) (w.v.nonneg _) h.nonneg

lemma Holds.pow (h : D.Holds f A) (n : ℕ) : D.Holds (f^n) (A^n) := by
  refine ⟨fun hp => (h.reg hp).power _, ?_⟩
  intro P hp
  rw [eval_pow, map_pow]
  exact pow_le_pow_left₀ (w.v.nonneg _) (h.le hp) _

lemma holds_constant {c} (hc : w.v c ≤ B) : D.Holds (constant c) B :=
  ⟨fun _ => reg_constant .., fun _ => by simpa⟩

lemma Holds.sub (h : D.Holds f A) (k : D.Holds g A) : D.Holds (f-g) (w.loss 2 * A) := by
  refine ⟨fun hp => (h.reg hp).sub (k.reg hp), ?_⟩
  intro P hp
  rw [eval_sub (h.reg hp) (k.reg hp)]
  exact (w.v_sub ..).trans (mul_le_mul_of_nonneg_left
    (max_le (h.le hp) (k.le hp)) (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := World.loss w 2
                                      have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                      have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
                                      have q18 := fun (q1 : ¬0 ≤ q3) => have q12 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q7 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                                        (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q6) :); have q11 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7)
                                        (Classical.byContradiction q10) :); (q1 q11 :) :); have q13 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q12) :); have q14 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false
                                        (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q13 :); have q16 := (fun (q4 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => have q15 := (Mist.Rule.bridge_nn q3
                                        (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q14) q4 :); (q1 q15 :) :); (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q16) :)
                                      exact Classical.byContradiction q18)))

lemma Holds.restrict (h : D.Holds f A) {D' : Disk E w} (sub : ∀ P ∈ D', P ∈ D) : D'.Holds f A :=
  ⟨fun hp => h.reg (sub _ hp), fun hp => h.le (sub _ hp)⟩

lemma Holds.shift (h : D.Holds f A) (Q) {D' : Disk E w} (sub : ∀ P ∈ D', P+Q ∈ D) :
    D'.Holds (FF.shift Q f) A :=
  ⟨fun hp => (reg_shift ..).mpr (h.reg (sub _ hp)),
    fun hp => by simpa using h.le (sub _ hp)⟩

lemma Holds.over (h : D.Holds f A) {c : ℝ}
    (reg : ∀ P ∈ D, (f/g).Reg P) (hc : 0 < c)
    (hg : ∀ b, b < c → ∀ᶠ X in D.shell, b ≤ w.v (g.eval X)) :
    D.Holds (f/g) (A/c) := by
  refine ⟨reg _, ?_⟩
  intro P hp
  apply (le_div_iff₀ hc).mpr
  apply le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto id (𝓝[<] c) (𝓝 c)).const_mul _)
  filter_upwards [Ioo_mem_nhdsLT hc] with b hb
  apply (le_div_iff₀ hb.1).mp
  apply D.maximum reg hp
  filter_upwards [D.near, hg b hb.2] with X hx hx'
  rw [eval_div (h.reg hx) (jump_zero_iff.mpr (w.v.pos_iff.mp (hb.1.trans_le hx'))), map_div₀]
  exact div_le_div₀ h.nonneg (h.le hx) hb.1 hx'

variable (D)

/-- Disk on the same center with radius divided by 2 at infinity. -/
def half : Disk E w :=
  ⟨D.center, D.r / w.loss 2, div_pos D.pos (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q3 := World.loss w 2
                                                have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                have q9 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
                                                have q19 := fun (q1 : ¬0 < q3) => have q11 := (fun (q8 : ¬Tropic.Good Mist.kit true true q3) => have q10 := (@Iff.mpr (0 < q3) (¬Tropic.Good Mist.kit true true q3) q9 q8 :); (q1 q10 :) :);
                                                  have q13 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q7 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2)))
                                                  (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q6) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7) (Mist.Rule.pos_nat 0)
                                                  (Classical.byContradiction q11) :) :); have q14 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q13) :); have q15 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false
                                                  (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q14 :); have q17 := (fun (q4 : ¬Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q3
                                                  (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q15) q4 (Classical.byContradiction q11) :); (Tropic.Step.pos_one _ (Classical.byContradiction q17) :)
                                                exact Classical.byContradiction q19)), by (set_option backward.isDefEq.respectTransparency false in
                                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                           let q3 := World.loss w 2
                                                                                           let q6 := Tropic.Op.div Mist.kit D.r q3
                                                                                           let q7 := Tropic.Op.mul Mist.kit q3 q6
                                                                                           let q8 := Tropic.Step.one Mist.kit
                                                                                           let q9 := Tropic.Op.sub Mist.kit q7 q8
                                                                                           let q16 := Tropic.Op.inv Mist.kit q3
                                                                                           have q23 := Tropic.Step.inv_good Mist.kit q3 q16 rfl true true
                                                                                           let q30 := Tropic.Op.mul Mist.kit q3 D.r
                                                                                           let q33 := Real.log q3
                                                                                           let q34 := Tropic.Op.add Mist.kit q33 (Real.log q6)
                                                                                           let q35 := Real.log q7
                                                                                           let q36 := Tropic.Op.sub Mist.kit q34 q35
                                                                                           let q37 := Tropic.Op.sub Mist.kit q35 (Real.log q8)
                                                                                           let q38 := Real.log q30
                                                                                           let q39 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q33 (Real.log D.r)) q38
                                                                                           let q40 : (Tropic.Basis Mist.kit) := { base := 9613492967, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2
                                                                                                                                    (Tropic.fork Mist.kit 0 (fun h => Real.log q16) (Tropic.fork Mist.kit 1 (fun h => q33) fun h =>
                                                                                                                                    Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log D.r) (Tropic.fork Mist.kit 4
                                                                                                                                    (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                    (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q16)) (Real.log q6)))) (Tropic.fork Mist.kit 8
                                                                                                                                    (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => q34) fun h => q36))
                                                                                                                                    (Tropic.fork Mist.kit 9 (fun h => q35) (Tropic.fork Mist.kit 10 (fun h => q37) fun h => Real.log q8))))
                                                                                                                                    (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h =>
                                                                                             Tropic.Op.add Mist.kit q33 (Real.log D.r)) (Tropic.fork Mist.kit 13 (fun h => q39) fun h => q38)) (Tropic.fork Mist.kit 15 (fun h =>
                                                                                             Tropic.Op.sub Mist.kit q38 (Real.log q8)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q33 (Real.log q8)) fun h =>
                                                                                             Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Real.log (Mist.Rule.nat 2))
                                                                                             (Tropic.fork Mist.kit 19 (fun h => Mist.Rule.scale 69314 q8) fun h => q8)) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h =>
                                                                                             Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q8)) fun h => Mist.Rule.scale 69315 q8)
                                                                                             (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q8))
                                                                                             fun h => Tropic.Op.sub Mist.kit q33 (Real.log (Mist.Rule.nat 2)))))) }
                                                                                           have q41 := Tropic.spot_intro Mist.kit q40 0 (Real.log q16) 9613492967 rfl rfl
                                                                                           have q42 := Tropic.spot_intro Mist.kit q40 1 q33 9613492967 rfl rfl
                                                                                           have q43 := Tropic.spot_intro Mist.kit q40 2 (Tropic.Step.zero Mist.kit) 9613492967 rfl rfl
                                                                                           have q44 := Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ q43 (Mist.Rule.log_inv q3)
                                                                                           have q45 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) 100000
                                                                                           have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 5 _ 9613492967 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro _ q40 6 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 4 _ 9613492967 rfl rfl) (@Tropic.Op.subRow _ _ _))) 100000
                                                                                           have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q40 _ (@Tropic.Lin.radd _ q40 _ _
                                                                                             (@Tropic.spot_intro _ q40 3 _ 9613492967 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro _ q40 4 _ 9613492967 rfl rfl) rfl) 100000) _ q46
                                                                                           have q48 := Tropic.spot_intro Mist.kit q40 8 q36 9613492967 rfl rfl
                                                                                           have q49 := Tropic.spot_intro Mist.kit q40 9 q35 9613492967 rfl rfl
                                                                                           have q50 := Tropic.spot_intro Mist.kit q40 7 q34 9613492967 rfl rfl
                                                                                           have q51 := Tropic.Lin.radd Mist.kit q40 q36 (Tropic.Pack.spot (Nat.pow 9613492967 8)) q48 q35 (Tropic.Pack.spot (Nat.pow 9613492967 9)) q49 q34
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 7)) q50 (Tropic.Op.subRow Mist.kit q34 q35)
                                                                                           have q52 := Tropic.Lin.rzNeg Mist.kit q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 8)) (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 7)))) q51
                                                                                           have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q40 _ (@Tropic.Lin.radd _ q40 q33 _ q42 _ _
                                                                                             (@Tropic.spot_intro _ q40 6 _ 9613492967 rfl rfl) q34 _ (@Tropic.spot_intro _ q40 7 q34 9613492967 rfl rfl) rfl) 100000) _
                                                                                             (Tropic.Lin.rzTimes _ _ _ q52 100000)
                                                                                           have q54 := Tropic.spot_intro Mist.kit q40 10 q37 9613492967 rfl rfl
                                                                                           have q55 := Tropic.spot_intro Mist.kit q40 11 (Real.log q8) 9613492967 rfl rfl
                                                                                           have q56 := Tropic.Lin.radd _ _ _ _ q54 _ _ q55 _ _ q49 (Tropic.Op.subRow Mist.kit q35 (Real.log q8))
                                                                                           have q57 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q56) 100000
                                                                                           have q58 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 q33 _ q42 _ _
                                                                                             (@Tropic.spot_intro _ q40 3 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 12 _ 9613492967 rfl rfl) rfl)) 100000
                                                                                           have q59 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58)
                                                                                           have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q47) _ q59
                                                                                           have q61 := Tropic.spot_intro Mist.kit q40 13 q39 9613492967 rfl rfl
                                                                                           have q62 := Tropic.spot_intro Mist.kit q40 14 q38 9613492967 rfl rfl
                                                                                           have q63 := Tropic.spot_intro Mist.kit q40 12 (Tropic.Op.add Mist.kit q33 (Real.log D.r)) 9613492967 rfl rfl
                                                                                           have q64 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q33 (Real.log D.r)) q38
                                                                                           have q65 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q62 _ _ q63 q64) 100000
                                                                                           have q66 := Tropic.spot_intro Mist.kit q40 15 (Tropic.Op.sub Mist.kit q38 (Real.log q8)) 9613492967 rfl rfl
                                                                                           have q67 := Tropic.Lin.radd _ _ _ _ q66 _ _ q55 _ _ q62 (Tropic.Op.subRow Mist.kit q38 (Real.log q8))
                                                                                           have q68 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzTimes _ _ _ q67 100000)
                                                                                           have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.rscale _ q40 _ _ (@Tropic.spot_intro _ q40 17 _ 9613492967 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro _ q40 18 _ 9613492967 rfl rfl) 1 100000 (@Mist.Rule.scale_row _ 100000))) _ (@Tropic.Lin.rzTimes _ q40 _
                                                                                             (@Tropic.Lin.rscale _ q40 _ _ (@Tropic.spot_intro _ q40 19 _ 9613492967 rfl rfl) q8 _ (@Tropic.spot_intro _ q40 20 q8 9613492967 rfl rfl) 1 69314
                                                                                             (@Mist.Rule.scale_row q8 69314)) 69315)
                                                                                           have q70 := Tropic.spot_intro Mist.kit q40 19 (Mist.Rule.scale 69314 q8) 9613492967 rfl rfl
                                                                                           have q71 := Tropic.spot_intro Mist.kit q40 17 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9613492967 rfl rfl
                                                                                           have q72 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q8)
                                                                                           have q73 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 21 _ 9613492967 rfl rfl) _ _ q70 _ _ q71 q72
                                                                                           have q74 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q73) 69315
                                                                                           have q75 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.rscale _ q40 _ _ (@Tropic.spot_intro _ q40 22 _ 9613492967 rfl rfl) q8 _
                                                                                             (@Tropic.spot_intro _ q40 20 q8 9613492967 rfl rfl) 1 69315 (@Mist.Rule.scale_row q8 69315))) 69314
                                                                                           have q76 := Tropic.spot_intro Mist.kit q40 18 (Real.log (Mist.Rule.nat 2)) 9613492967 rfl rfl
                                                                                           have q77 := Tropic.Op.subRow Mist.kit q33 (Real.log (Mist.Rule.nat 2))
                                                                                           have q78 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 24 _ 9613492967 rfl rfl) _ _ q76 _ _ q42 q77
                                                                                           have q79 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q78) 100000
                                                                                           have q80 := Tropic.spot_intro Mist.kit q40 22 (Mist.Rule.scale 69315 q8) 9613492967 rfl rfl
                                                                                           have q81 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q8)
                                                                                           have q82 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 23 _ 9613492967 rfl rfl) _ _ q80 _ _ q71 q81
                                                                                           have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q82 69314) _ q79
                                                                                           have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q74 _ q75) _ q83
                                                                                           have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69) _ q84
                                                                                           have q86 := Tropic.Lin.ofZero _ _ true q37 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q85)
                                                                                           have q87 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                                                           have q88 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q43 q87) 100000
                                                                                           have q111 := fun (q109 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2)))
                                                                                             (Mist.Rule.scale 69314 q8))) => Mist.Rule.log_two_lower (@Tropic.Step.sign_cover _ _ q109)
                                                                                           have q112 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q40 21 _ 9613492967 rfl rfl) (Classical.byContradiction q111)
                                                                                           have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 21)) q112 69315
                                                                                           have q114 := Tropic.Lin.ofGood _ _ true q37 true _ _ (@Tropic.spot_intro _ q40 23 _ 9613492967 rfl rfl)
                                                                                             (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                                                                           have q115 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 23))) q114 69314
                                                                                           have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 5 _ 9613492967 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro _ q40 6 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 4 _ 9613492967 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
                                                                                             (@Tropic.Lin.rzPlus _ q40 _ (@Tropic.Lin.radd _ q40 q33 _ q42 _ _ (@Tropic.spot_intro _ q40 6 _ 9613492967 rfl rfl) q34 _ q50 rfl) _ q52)
                                                                                           have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q40 _ (Tropic.Lin.rzNeg _ _ _ q44) _ (@Tropic.Lin.radd _ q40 _ _
                                                                                             (@Tropic.spot_intro _ q40 3 _ 9613492967 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro _ q40 4 _ 9613492967 rfl rfl) rfl)) _ q117
                                                                                           have q119 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q56) _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 q33 _ q42 _ _
                                                                                             (@Tropic.spot_intro _ q40 3 _ 9613492967 rfl rfl) _ _ q63 rfl))
                                                                                           have q120 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 16 _ 9613492967 rfl rfl) _ _ q55 _ _ q42 (Tropic.Op.subRow Mist.kit q33 (Real.log q8))
                                                                                           have q121 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzNeg _ _ _ q120)
                                                                                           have q122 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q62 _ _ q63 q64) _ q121
                                                                                           have q123 := Tropic.Lin.rzPlus _ _ _ q118 _ (Tropic.Lin.rzPlus _ _ _ q119 _ q122)
                                                                                           have q124 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q37 _ q123) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2)))
                                                                                             (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q43 q87)
                                                                                           have q126 := Tropic.Step.of_zero Mist.kit (Real.log q8) false Real.log_one
                                                                                           have q156 := fun (q154 : ¬Tropic.Good Mist.kit true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q154)
                                                                                           have q159 := Tropic.Step.inv_good Mist.kit q3 q16 rfl true false
                                                                                           have q167 := fun (q1 : ¬q3 * (D.r / q3) ≤ 1) => have q11 := (fun (q5 : ¬Tropic.Good Mist.kit true false q9) => q1 (@Iff.mpr _ _
                                                                                             (@Tropic.Op.leSub _ q7 q8) (@Tropic.Step.sign_cover _ q9 q5)) :); have q14 := (fun (q4 : Tropic.Good Mist.kit false false q3) =>
                                                                                             have q12 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left Mist.kit q3 q6 q7 rfl q4) :); (Mist.Rule.bridge_np q7 q8 false
                                                                                             (Classical.byContradiction q11) (Tropic.Step.pos_one Mist.kit) q12 :) :); have q20 := (fun (q15 : Tropic.Good Mist.kit false false D.r) =>
                                                                                             have q17 := (Tropic.Step.prod_left Mist.kit D.r q16 q6 (Tropic.Op.divRow Mist.kit D.r q3) q15 :); have q18 := (Tropic.Step.of_zero _ _ true
                                                                                             (Tropic.Step.prod_right _ q3 _ q7 rfl q17) :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11)
                                                                                             (Tropic.Step.pos_one Mist.kit) q18 :) :); have q92 := (fun (q89 : Tropic.Good Mist.kit false false q6) => have q90 := (Tropic.Step.of_zero _ _ true
                                                                                             (Tropic.Step.prod_right _ q3 _ q7 rfl q89) :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11)
                                                                                             (Tropic.Step.pos_one Mist.kit) q90 :) :); have q93 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit D.r q3) q92 :);
                                                                                             have q94 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q16))
                                                                                             (Real.log q6)) false q93 :); have q95 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q40 5 _ 9613492967 rfl rfl) q94 :);
                                                                                             have q96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 5)) q95 100000 :); have q99 := (fun
                                                                                             (q97 : Tropic.Good Mist.kit false false q7) => Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11) (Tropic.Step.pos_one Mist.kit)
                                                                                             (Tropic.Step.of_zero _ _ true q97) :); have q100 := (Tropic.Step.of_zero Mist.kit q36 false (Mist.Rule.log_mul _ _ _ rfl q99) :);
                                                                                             have q101 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 8)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q48 q100) 100000 :);
                                                                                             have q102 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q88) _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q101) :);
                                                                                             have q103 := (Tropic.Step.prod_nz Mist.kit q3 D.r q30 rfl q14 q20 :); have q104 := (Tropic.Step.of_zero Mist.kit q39 true
                                                                                             (Mist.Rule.log_mul _ _ _ rfl q103) :); have q105 := (Tropic.Lin.ofGood Mist.kit q40 true q37 true q39 (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 13)) q61 q104 :); have q106 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 13))) q105 100000 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 5)) q95 (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 8)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q48 q100) :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 11)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q55 q126) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 13))) q105 :);
                                                                                             have q135 := (fun (q133 : Tropic.Good Mist.kit true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q8) q133) :);
                                                                                             have q136 := (Mist.Rule.bridge_s q7 q8 false q135 (Tropic.Step.pos_one Mist.kit) :); have q146 := (fun
                                                                                             (q32 : ¬Tropic.Good Mist.kit true true q30) => have q107 := (Mist.Rule.bridge_lr q30 q8 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q30 q8)
                                                                                             (@small E w D)) q32 :); have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 15)))
                                                                                             (Tropic.Lin.ofGood _ _ true q37 true _ _ q66 q107) 100000 :); have q138 := (fun (q116 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) =>
                                                                                             have q128 := (Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (Tropic.Op.eqSub Mist.kit q3 q8) (@And.left _ _ (@Tropic.Op.orElim _ _
                                                                                             (World.loss_cases w 2) q116))) :); have q129 := (Mist.Rule.bridge_l q3 q8 false q128 (Tropic.Step.pos_one Mist.kit) :);
                                                                                             have q130 := (Tropic.Lin.ofGood _ _ true q37 false _ _ (@Tropic.spot_intro _ q40 16 _ 9613492967 rfl rfl) q129 :);
                                                                                             have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 15)))
                                                                                             (Tropic.Lin.ofGood _ _ true q37 true _ _ q66 q107) (Tropic.Pack.spot (Nat.pow 9613492967 16)) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ _
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q124 _ q125) _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q131) :); (Tropic.Lin.finish Mist.kit q40 true q37 true
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 10)) q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 0)) (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 3)) (Tropic.Pack.spot (Nat.pow 9613492967 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4))))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 5)) (Tropic.Pack.spot (Nat.pow 9613492967 6)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 1)) (Tropic.Pack.spot (Nat.pow 9613492967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 7)))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 8)) (Tropic.Pack.spot (Nat.pow 9613492967 9))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 10)) (Tropic.Pack.spot (Nat.pow 9613492967 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 1)) (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 13)) (Tropic.Pack.spot (Nat.pow 9613492967 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 15)) (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 16)) (Tropic.Pack.spot (Nat.pow 9613492967 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 1))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 5)) (Tropic.Pack.spot (Nat.pow 9613492967 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 11))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 15)))
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 16))))) q132 0 (@Tropic.checked _ q40 _ 9613492967 rfl rfl) q136 :) :); have q139 := (@Iff.mp (q3 = 2)
                                                                                             (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left
                                                                                             (Classical.byContradiction q138)) :); have q140 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q33 (Real.log (Mist.Rule.nat 2))) false
                                                                                             (Mist.Rule.bridge_eq _ _ q139) :); have q141 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q40 24 _ 9613492967 rfl rfl) q140 :);
                                                                                             have q142 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 24)) q141 100000 :); have q143 := (Tropic.Lin.plus _ _ _ _ _ q113 _
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q115 _ q142) :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q108) _ q143 :);
                                                                                             (Tropic.Lin.finish Mist.kit q40 true q37 true (Tropic.Pack.spot (Nat.pow 9613492967 10)) (@Tropic.spot_intro _ _ 10 _ 9613492967 rfl rfl)
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 0)) (Tropic.Pack.spot (Nat.pow 9613492967 1))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 2))))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 3)) (Tropic.Pack.spot (Nat.pow 9613492967 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4)))) 100000)
                                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 5)) (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4))))) 100000))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 1)) (Tropic.Pack.spot (Nat.pow 9613492967 6)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 7)))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 8)) (Tropic.Pack.spot (Nat.pow 9613492967 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 7))))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 10)) (Tropic.Pack.spot (Nat.pow 9613492967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 9))))) 100000)
                                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 1)) (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 12))))) 100000)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 13)) (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 12)))) 100000) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 15)) (Tropic.Pack.spot (Nat.pow 9613492967 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 14)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 18)) 100000)))) (Tropic.Pack.times
                                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 20)) 69314))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 21)) (Tropic.Pack.spot (Nat.pow 9613492967 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 17))))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 20)) 69315)))) 69314)) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 23)) (Tropic.Pack.spot (Nat.pow 9613492967 22)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 17)))) 69314) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 9613492967 24)) (Tropic.Pack.spot (Nat.pow 9613492967 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 1))))) 100000))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))) 100000)) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 5)) 100000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 8)) 100000)))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 13))) 100000) (Tropic.Pack.times
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 15))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 9613492967 21)) 69315) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 23))) 69314)
                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 24)) 100000))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q144) 99999
                                                                                             (@Tropic.checked _ q40 _ 9613492967 rfl rfl) q136 :) :); have q149 := (fun (q24 : Tropic.Good Mist.kit true false q16) => have q29 := (fun
                                                                                             (q25 : ¬Tropic.Good Mist.kit true false D.r) => have q26 := (Tropic.Step.prod_sign _ D.r _ q6 (Tropic.Op.divRow Mist.kit D.r q3) true _
                                                                                             (Tropic.Step.sign_cover _ _ q25) (@Iff.mpr _ _ (@Tropic.Step.inv_good _ q3 q16 rfl _ _) (@Iff.mp _ _
                                                                                             (@Tropic.Step.inv_good _ q3 q16 rfl _ _) q24)) :); have q27 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ true (@Iff.mp _ _
                                                                                             (@Tropic.Step.inv_good _ q3 q16 rfl _ _) q24) q26 :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11)
                                                                                             (Tropic.Step.pos_one Mist.kit) q27 :) :); have q31 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ (@Iff.mp _ _
                                                                                             (@Tropic.Step.inv_good _ q3 q16 rfl _ _) q24) (Classical.byContradiction q29) :); have q147 := (Tropic.Step.sign_zero _ _ q31
                                                                                             (Classical.byContradiction q146) :); (Tropic.Step.prod_nz Mist.kit q3 D.r q30 (@Eq.refl ℝ q30) q14 q20 q147 :) :); have q151 := (fun
                                                                                             (q21 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q22 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                                                                                             (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q21) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false
                                                                                             (Tropic.Step.of_zero _ _ false q22) (Mist.Rule.pos_nat 0) (Iff.mp q23 (Tropic.Step.sign_cover _ _ q149)) :) :); have q152 := (And.left
                                                                                             (Tropic.Op.orElim _ _ (World.loss_cases w 2) q151) :); have q153 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false
                                                                                             (Tropic.Op.sub Mist.kit q3 q8)) (Tropic.Op.eqSub Mist.kit q3 q8) q152 :); have q157 := (Mist.Rule.bridge_nn q3 q8 false
                                                                                             (Tropic.Step.of_zero _ _ false q153) (Classical.byContradiction q156) :); have q163 := (fun (q158 : ¬Tropic.Good Mist.kit true false D.r) =>
                                                                                             have q160 := (Tropic.Step.prod_sign _ D.r _ q6 (Tropic.Op.divRow Mist.kit D.r q3) true _ (Tropic.Step.sign_cover _ _ q158) (Iff.mpr q159 q157) :);
                                                                                             have q161 := (Tropic.Step.prod_sign Mist.kit q3 q6 q7 (@Eq.refl ℝ q7) false true q157 q160 :); (Mist.Rule.bridge_np q7 q8 false
                                                                                             (Classical.byContradiction q11) (Tropic.Step.pos_one Mist.kit) q161 :) :); have q164 := (Tropic.Step.prod_sign Mist.kit q3 D.r q30
                                                                                             (@Eq.refl ℝ q30) false false q157 (Classical.byContradiction q163) :); have q165 := (Tropic.Step.sign_zero _ _ q164
                                                                                             (Classical.byContradiction q146) :); (Tropic.Step.prod_nz Mist.kit q3 D.r q30 (@Eq.refl ℝ q30) q14 q20 q165 :)
                                                                                           exact Classical.byContradiction q167)⟩

@[simp] lemma half_r : D.half.r = D.r / w.loss 2 := rfl
@[simp] lemma half_center : D.half.center = D.center := rfl

lemma half_sub (P) (hp : P ∈ D.half) : P ∈ D := by
  rw [mem_iff, half_r, half_center] at hp
  rw [mem_iff]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Model.rho E.toModel w (P - D.center)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w 2
   let q5 := Real.log q2
   let q6 := Tropic.Op.inv Mist.kit q4
   let q7 := Real.log q4
   let q8 := Tropic.Op.div Mist.kit D.r q4
   let q9 := Tropic.Op.sub Mist.kit (Real.log q8) q5
   let q10 := Model.rho E.toModel w P
   let q11 := Model.rho E.toModel w D.center
   let q12 := Tropic.Op.sup Mist.kit q10 q11
   let q13 := Real.log q12
   let q14 := Tropic.Op.mul Mist.kit q4 q12
   let q15 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 q13) (Real.log q14)
   let q16 := Tropic.Op.sup Mist.kit q10 q2
   let q17 := Tropic.Op.mul Mist.kit q4 q16
   let q18 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q16)) (Real.log q17)
   let q19 := Tropic.Op.sub Mist.kit q13 (Real.log q10)
   let q20 := Tropic.Op.sup Mist.kit q2 q11
   let q21 := Real.log q20
   let q22 := Tropic.Op.mul Mist.kit q4 q20
   let q23 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 q21) (Real.log q22)
   let q24 := Tropic.Op.sub Mist.kit q21 q5
   let q25 : (Tropic.Basis Mist.kit) := { base := 69, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log D.r) q5)
                                            fun h => q5) (Tropic.fork Mist.kit 2 (fun h => Real.log D.r) fun h => Real.log q6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Tropic.Step.zero Mist.kit)
                                            (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q6)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q6)) (Real.log q8))))
                                            (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit q13 (Real.log q11)) fun h =>
                                            Real.log q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q13) fun h => Tropic.Op.add Mist.kit q7 q13) (Tropic.fork Mist.kit 14 (fun h => q15) fun h => Real.log q14))))
                                            (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q5 (Real.log q14)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q16) q5) (Tropic.fork Mist.kit 18 (fun h => Real.log q16) fun h => Tropic.Op.add Mist.kit q7 (Real.log q16))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => q18) fun h => Real.log q17) (Tropic.fork Mist.kit 22
     (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q17)) fun h => q19))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q16)
     (Real.log q10)) (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.sub Mist.kit q21 (Real.log q11)) fun h => q21)) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.add Mist.kit q7 q21) fun h => q23)
     (Tropic.fork Mist.kit 30 (fun h => Real.log q22) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q22)) fun h => q24))))) }
   have q26 := Tropic.spot_intro Mist.kit q25 3 (Real.log q6) 69 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit q25 5 (Tropic.Step.zero Mist.kit) 69 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q25 4 q7 69 rfl rfl) _ _ q27 (Mist.Rule.log_inv q4)
   have q29 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) 2
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 2 _ 69 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro _ q25 6 _ 69 rfl rfl) rfl) 2)
   have q31 := Tropic.spot_intro Mist.kit q25 2 (Real.log D.r) 69 rfl rfl
   have q32 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 0 _ 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 1 q5 69 rfl rfl) _ _ q31 (Tropic.Op.subRow Mist.kit (Real.log D.r) q5)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q32 2) _ q30
   have q34 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 6 _ 69 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 2
   have q35 := Tropic.spot_intro Mist.kit q25 8 (Real.log q8) 69 rfl rfl
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 1 q5 69 rfl rfl) _ _ q35 (Tropic.Op.subRow Mist.kit (Real.log q8) q5)
   have q37 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) 2
   have q38 := Tropic.spot_intro Mist.kit q25 24 (Real.log q10) 69 rfl rfl
   have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 23 q19 69 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro Mist.kit q25 12 q13 69 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log q10))
   have q40 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
   have q41 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q25 q15 _ (@Tropic.spot_intro _ q25 14 q15 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 15 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 13 _ 69 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q42 := Tropic.spot_intro Mist.kit q25 16 (Tropic.Op.sub Mist.kit q5 (Real.log q14)) 69 rfl rfl
   have q43 := Tropic.spot_intro Mist.kit q25 15 (Real.log q14) 69 rfl rfl
   have q44 := Tropic.Lin.radd _ _ _ _ q42 _ _ q43 _ _ (Tropic.spot_intro Mist.kit q25 1 q5 69 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q14))
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 q7 _ (Tropic.spot_intro Mist.kit q25 4 q7 69 rfl rfl) q13 _ (Tropic.spot_intro Mist.kit q25 12 q13 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 13 _ 69 rfl rfl) rfl) _
     (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
   have q46 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q25 q23 _ (@Tropic.spot_intro _ q25 29 q23 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 30 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 28 _ 69 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q47 := Tropic.spot_intro Mist.kit q25 31 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q22)) 69 rfl rfl
   have q48 := Tropic.spot_intro Mist.kit q25 30 (Real.log q22) 69 rfl rfl
   have q49 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q22)
   have q50 := Tropic.Lin.rzPlus _ _ _ q46 _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q38 q49)
   have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 32 q24 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 1 q5 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 27 q21 69 rfl rfl) (Tropic.Op.subRow Mist.kit q21 q5)
   have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.radd _ q25 q7 _ (Tropic.spot_intro Mist.kit q25 4 q7 69 rfl rfl) q21 _ (Tropic.spot_intro Mist.kit q25 27 q21 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 28 _ 69 rfl rfl) rfl)
   have q53 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q50)
   have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q40) _ q53
   have q55 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q55) 2
   have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q54) _ q56
   have q65 := fun (q63 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q2)) => Iff.mp (Tropic.Op.ltNot Mist.kit q2 q8) hp (@Iff.mpr _ _ (@Tropic.Op.leSub _ q8 q2) q63)
   have q66 := Tropic.Step.inv_good Mist.kit q4 q6 rfl true false
   let q67 := Tropic.Step.one Mist.kit
   have q70 := Tropic.Step.inv_good Mist.kit q4 q6 rfl true true
   have q80 := fun (q78 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) (Tropic.Step.of_zero _ _ true q78)
   have q81 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit D.r q4) q80
   have q82 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q6)) (Real.log q8)) false q81
   have q83 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q25 7 _ 69 rfl rfl) q82
   have q84 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 7)) q83 2
   let q86 := Tropic.Op.sub Mist.kit q12 q10
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 69 rfl rfl) _ _ q35 _ _ (@Tropic.spot_intro _ q25 6 _ 69 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
     (Tropic.Lin.rzNeg _ _ _ q36)
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ q31 _ _ q26 _ _ (@Tropic.spot_intro _ q25 6 _ 69 rfl rfl) rfl) _ q87
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ q32 _ (Tropic.Lin.rzNeg _ _ _ q28)) _ q88
   have q90 := Tropic.spot_intro Mist.kit q25 11 (Real.log q11) 69 rfl rfl
   have q91 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 10 _ 69 rfl rfl) _ _ q90 _ _ (Tropic.spot_intro Mist.kit q25 12 q13 69 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log q11))
   have q92 := Tropic.spot_intro Mist.kit q25 25 (Tropic.Op.sub Mist.kit (Real.log q16) (Real.log q10)) 69 rfl rfl
   have q93 := Tropic.spot_intro Mist.kit q25 18 (Real.log q16) 69 rfl rfl
   have q94 := Tropic.Op.subRow Mist.kit (Real.log q16) (Real.log q10)
   have q95 := Tropic.Lin.rzPlus _ _ _ q91 _ (Tropic.Lin.radd _ _ _ _ q92 _ _ q38 _ _ q93 q94)
   have q96 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ q95
   have q97 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q25 q18 _ (@Tropic.spot_intro _ q25 20 q18 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 21 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 19 _ 69 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q98 := Tropic.spot_intro Mist.kit q25 22 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q17)) 69 rfl rfl
   have q99 := Tropic.spot_intro Mist.kit q25 21 (Real.log q17) 69 rfl rfl
   have q100 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q17)
   have q101 := Tropic.Lin.rzPlus _ _ _ q97 _ (Tropic.Lin.radd _ _ _ _ q98 _ _ q99 _ _ q90 q100)
   have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 q7 _ (Tropic.spot_intro Mist.kit q25 4 q7 69 rfl rfl) _ _ q93 _ _ (@Tropic.spot_intro _ q25 19 _ 69 rfl rfl) rfl) _ q101
   have q103 := Tropic.Lin.rzPlus _ _ _ q89 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q102)
   have q104 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q103) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q55)
   let q112 := Tropic.Op.sub Mist.kit q16 q10
   have q113 := Tropic.spot_intro Mist.kit q25 17 (Tropic.Op.sub Mist.kit (Real.log q16) q5) 69 rfl rfl
   have q114 := Tropic.Lin.radd _ _ _ _ q113 _ _ (Tropic.spot_intro Mist.kit q25 1 q5 69 rfl rfl) _ _ q93 (Tropic.Op.subRow Mist.kit (Real.log q16) q5)
   have q115 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 4 q7 69 rfl rfl) _ _ q93 _ _ (@Tropic.spot_intro _ q25 19 _ 69 rfl rfl) rfl
   have q116 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q114 _ q115) _ q101
   have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ q33 _ (@Tropic.Lin.rzPlus _ q25 _ q34 _ (@Tropic.Lin.rzPlus _ q25 _ q37 _ q91))) _ (Tropic.Lin.rzPlus _ _ _ q45 _ q116)
   have q118 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q117) _ q56
   have q119 := Tropic.spot_intro Mist.kit q25 10 (Tropic.Op.sub Mist.kit q13 (Real.log q11)) 69 rfl rfl
   have q125 := Tropic.Step.inv_good Mist.kit q4 q6 rfl false false
   have q128 := fun (q124 : Tropic.Good Mist.kit false false q4) => have q126 := (Tropic.Step.prod_right _ D.r _ q8 (Tropic.Op.divRow Mist.kit D.r q4) (Iff.mpr q125 q124) :);
     (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) (Tropic.Step.of_zero _ _ true q126) :)
   have q149 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q17)) (Tropic.Op.leSub Mist.kit q11 q17) (@And.right _ _ (@And.right _ _ (@Model.rho_sub_rules _ w P _)))
   let q180 := Tropic.Op.sub Mist.kit q20 q2
   have q181 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 26 _ 69 rfl rfl) _ _ q90 _ _ (Tropic.spot_intro Mist.kit q25 27 q21 69 rfl rfl) (Tropic.Op.subRow Mist.kit q21 (Real.log q11))
   have q182 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q91) _ q181
   have q183 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q182) _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.radd _ q25 q7 _ (Tropic.spot_intro Mist.kit q25 4 q7 69 rfl rfl) q21 _
     (Tropic.spot_intro Mist.kit q25 27 q21 69 rfl rfl) _ _ (@Tropic.spot_intro _ q25 28 _ 69 rfl rfl) rfl) _ q50)
   have q184 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q183)
   have q185 := Tropic.Lin.plus _ _ _ _ _ q184 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q55)
   have q199 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q22)) (Tropic.Op.leSub Mist.kit q10 q22) (@And.left _ _ (@And.right _ _ (@Model.rho_sub_rules _ w P _)))
   have q209 := Tropic.spot_intro Mist.kit q25 26 (Tropic.Op.sub Mist.kit q21 (Real.log q11)) 69 rfl rfl
   have q227 := @Iff.mp (q11 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q67)) (Tropic.Op.leSub Mist.kit q11 q67) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q229 := fun (q226 : ¬Tropic.Good Mist.kit true false q67) => Mist.Rule.bridge_np q11 q67 true q227 q226 (@And.left _ _ (@Model.rho_basic _ w _))
   have q331 := fun (q1 : ¬q2 < D.r) => have q60 := (fun (q58 : ¬Tropic.Op.le Mist.kit D.r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 D.r) q58) :); have q61 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q2))
     (Tropic.Op.leSub Mist.kit D.r q2) (Classical.byContradiction q60) :); have q221 := (fun (q71 : Tropic.Good Mist.kit true false q6) => have q75 := (fun (q72 : Tropic.Good Mist.kit true true D.r) =>
     have q73 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit D.r q4) _ _ q72 (@Iff.mpr _ _ q66 (@Iff.mp _ _ q66 q71)) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) q73 :) :);
     have q76 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q25 0 _ 69 rfl rfl) (Mist.Rule.bridge_lr D.r q2 false q61 q75) :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 0))) q76 2 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) q76 (Tropic.Pack.spot (Nat.pow 69 7)) q83 :); have q110 := (fun (q107 : Tropic.Good Mist.kit true true q2) =>
     have q108 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q107) (Iff.mpr q66 (@Iff.mp _ _ q66 q71)) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _
     (@Model.rho_basic _ w _)) q108 :) :); have q134 := (fun (q129 : Tropic.Good Mist.kit false false q12) => have q130 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (@Iff.mp _ _ q66 q71) (Tropic.Step.of_zero _ _ true q129) :);
     have q131 := (Mist.Rule.bridge_nn q2 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q14) (@And.left _ _ (@Model.rho_sub_rules _ w P _))) q130 :); have q132 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8
     (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q131) (Iff.mpr q66 (@Iff.mp _ _ q66 q71)) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) q132 :) :);
     have q135 := (Tropic.Step.prod_nz Mist.kit q4 q12 q14 (@Eq.refl ℝ q14) q128 q134 :); have q136 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q135) :); have q137 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (Tropic.spot_intro Mist.kit q25 14 q15 69 rfl rfl) q136 :); have q138 := (Mist.Rule.bridge_lr q2 q14 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q14) (@And.left _ _ (@Model.rho_sub_rules _ w P _))) q110 :);
     have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 14)) q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q42 q138) :); have q140 := (Mist.Rule.bridge_np q16 q2 false
     (Tropic.Op.maxY Mist.kit q10 q2) q110 :); have q145 := (fun (q143 : Tropic.Good Mist.kit false false q16) => Mist.Rule.bridge_np q16 q2 false (Tropic.Op.maxY Mist.kit q10 q2) q110 (Tropic.Step.of_zero _ _ true q143) :);
     have q146 := (Tropic.Step.prod_nz Mist.kit q4 q16 q17 (@Eq.refl ℝ q17) q128 q145 :); have q147 := (Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q146) :); have q148 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (Tropic.spot_intro Mist.kit q25 20 q18 69 rfl rfl) q147 :); have q174 := (fun (q85 : ¬Tropic.Good Mist.kit false false q86) => have q120 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q10 q11 q85) :);
     have q121 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q13 (Real.log q11)) true q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))
     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q119 q121) :); have q123 := (Tropic.Lin.plus _ _ _ _ _ q118 _ (Tropic.Lin.plus _ _ _ _ _ q77 _ q122) :); have q151 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q10 q11 q85) :);
     have q156 := (fun (q150 : Tropic.Good Mist.kit true true q11) => have q152 := (Tropic.Step.prod_sign _ _ q12 q14 rfl _ true (@Iff.mp _ _ q66 q71) (Mist.Rule.bridge_nn q12 q11 true q151 q150) :);
     have q153 := (Mist.Rule.bridge_nn q2 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q14) (@And.left _ _ (@Model.rho_sub_rules _ w P _))) q152 :); have q154 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8
     (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q153) (Iff.mpr q66 (@Iff.mp _ _ q66 q71)) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) q154 :) :);
     have q157 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q98 (Mist.Rule.bridge_lr q11 q17 false q149 q156) :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 20)) q148 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 22))) q157 :); have q162 := (fun (q111 : ¬Tropic.Good Mist.kit false false q112) => have q141 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q10 q2 q111) :);
     have q142 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q113 (Mist.Rule.bridge_lr q16 q2 false q141 q140) :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q142 _ q158 :);
     have q160 := (Tropic.Lin.plus _ _ _ _ _ q123 _ (Tropic.Lin.plus _ _ _ _ _ q139 _ q159) :); (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 5))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) 2)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) 2) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 10)) (Tropic.Pack.spot (Nat.pow 69 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4))
     (Tropic.Pack.spot (Nat.pow 69 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.spot (Nat.pow 69 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 16)) (Tropic.Pack.spot (Nat.pow 69 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 20))
     (Tropic.Pack.spot (Nat.pow 69 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22)) (Tropic.Pack.spot (Nat.pow 69 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 11)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 69 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 22))))))) q160 1 (@Tropic.checked _ q25 _ 69 rfl rfl)
     (Mist.Rule.bridge_s q8 q2 false q65 q110) :) :); have q163 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q162) :); have q165 := (fun (q106 : Tropic.Good Mist.kit true true q10) => Mist.Rule.bridge_np q16 q2 false
     (Tropic.Op.maxY Mist.kit q10 q2) q110 (Mist.Rule.bridge_nn q16 q10 true q163 q106) :); have q166 := (Mist.Rule.bridge_l q12 q10 false (Tropic.Op.maxX Mist.kit q10 q11) q165 :); have q167 := (Tropic.Lin.ofGood _ _ true q9 false _ _
     (Tropic.spot_intro Mist.kit q25 23 q19 69 rfl rfl) q166 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 23)) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))
     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q119 q121) :); have q169 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q162) :); have q170 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q16) (Real.log q10)) true q169 :);
     have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q92 q170) _ q158 :); have q172 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q105) _
     (Tropic.Lin.plus _ _ _ _ _ q168 _ q171) :); (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot
     (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 10)) (Tropic.Pack.spot (Nat.pow 69 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot
     (Nat.pow 69 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.Pack.spot (Nat.pow 69 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22)) (Tropic.Pack.spot (Nat.pow 69 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 11)))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) (Tropic.Pack.spot (Nat.pow 69 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 22))))))) q172 0
     (@Tropic.checked _ q25 _ 69 rfl rfl) (Mist.Rule.bridge_s q8 q2 false q65 q110) :) :); have q175 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q174) :); have q176 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (Tropic.spot_intro Mist.kit q25 23 q19 69 rfl rfl) (Tropic.Step.of_zero Mist.kit q19 true q175) :); have q177 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23))) q176 :);
     have q178 := (Tropic.Lin.plus _ _ _ _ _ q57 _ (Tropic.Lin.plus _ _ _ _ _ q77 _ q177) :); have q195 := (fun (q193 : Tropic.Good Mist.kit false false q20) => Mist.Rule.bridge_np q20 q2 false (Tropic.Op.maxX Mist.kit q2 q11) q110
     (Tropic.Step.of_zero _ _ true q193) :); have q196 := (Tropic.Step.prod_nz Mist.kit q4 q20 q22 (@Eq.refl ℝ q22) q128 q195 :); have q197 := (Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q196) :);
     have q198 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q25 29 q23 69 rfl rfl) q197 :); have q201 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q174) :); have q206 := (fun
     (q200 : Tropic.Good Mist.kit true true q10) => have q202 := (Tropic.Step.prod_sign _ _ q12 q14 rfl _ true (@Iff.mp _ _ q66 q71) (Mist.Rule.bridge_nn q12 q10 true q201 q200) :); have q203 := (Mist.Rule.bridge_nn q2 q14 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q2 q14) (@And.left _ _ (@Model.rho_sub_rules _ w P _))) q202 :); have q204 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q203)
     (Iff.mpr q66 (@Iff.mp _ _ q66 q71)) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) q204 :) :); have q207 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q47
     (Mist.Rule.bridge_lr q10 q22 false q199 q206) :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 29)) q198 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 31))) q207 :); have q215 := (fun
     (q179 : ¬Tropic.Good Mist.kit false false q180) => have q187 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q2 q11 q179) :); have q189 := (fun (q186 : Tropic.Good Mist.kit true true q11) =>
     Mist.Rule.bridge_np q20 q2 false (Tropic.Op.maxX Mist.kit q2 q11) q110 (Mist.Rule.bridge_nn q20 q11 true q187 q186) :); have q190 := (Mist.Rule.bridge_l q12 q11 false (Tropic.Op.maxY Mist.kit q10 q11) q189 :);
     have q191 := (Tropic.Lin.ofGood _ _ true q9 false _ _ q119 q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23))) q176 (Tropic.Pack.spot (Nat.pow 69 10)) q191 :);
     have q210 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q2 q11 q179) :); have q211 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q21 (Real.log q11)) true q210 :); have q212 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q209 q211) _ q208 :); have q213 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q185 _ q105) _ (Tropic.Lin.plus _ _ _ _ _ q192 _ q212) :);
     (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 10)) (Tropic.Pack.spot (Nat.pow 69 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.Pack.spot (Nat.pow 69 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29)) (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 31)) (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 0))) (Tropic.Pack.spot (Nat.pow 69 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 31))))))) q213 0 (@Tropic.checked _ q25 _ 69 rfl rfl)
     (Mist.Rule.bridge_s q8 q2 false q65 q110) :) :); have q216 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q215) :); have q217 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q25 32 q24 69 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q24 true q216) :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 32))) q217 _ q208 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ q178 _
     (Tropic.Lin.plus _ _ _ _ _ q139 _ q218) :); (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) 2)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))))) 2)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23))
     (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.spot (Nat.pow 69 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 16)) (Tropic.Pack.spot (Nat.pow 69 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 32)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4))
     (Tropic.Pack.spot (Nat.pow 69 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29)) (Tropic.Pack.spot (Nat.pow 69 30)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 31)) (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24))))))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 69 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 32))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 31))))))) q219 1 (@Tropic.checked _ q25 _ 69 rfl rfl)
     (Mist.Rule.bridge_s q8 q2 false q65 q110) :) :); have q223 := (fun (q68 : q4 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q69 := (@Iff.mp (q4 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 (Mist.Rule.nat 2)))
     (Tropic.Op.eqSub Mist.kit q4 (Mist.Rule.nat 2)) (And.left q68) :); (Mist.Rule.bridge_np q4 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q69) (Mist.Rule.pos_nat 0) (Iff.mp q70 (Tropic.Step.sign_cover _ _ q221)) :) :);
     have q224 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q223) :); have q225 := (@Iff.mp (q4 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 q67)) (Tropic.Op.eqSub Mist.kit q4 q67) q224 :);
     have q230 := (Mist.Rule.bridge_nn q4 q67 false (Tropic.Step.of_zero _ _ false q225) (Classical.byContradiction q229) :); have q233 := (fun (q62 : Tropic.Good Mist.kit true true D.r) => have q231 := (Tropic.Step.prod_sign _ _ _ q8
     (Tropic.Op.divRow Mist.kit D.r q4) _ _ q62 (Iff.mpr q66 q230) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) q231 :) :); have q234 := (Tropic.Lin.ofGood _ _ true q9 true _ _
     (@Tropic.spot_intro _ q25 0 _ 69 rfl rfl) (Mist.Rule.bridge_lr D.r q2 false q61 q233) :); have q235 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) q234 2 :); have q241 := (fun
     (q238 : Tropic.Good Mist.kit true true q2) => have q239 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q238) (Iff.mpr q66 q230) :);
     (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) q239 :) :); have q252 := (fun (q247 : Tropic.Good Mist.kit false false q12) => have q248 := (Tropic.Step.prod_sign Mist.kit q4 q12 q14
     (@Eq.refl ℝ q14) false true q230 (Tropic.Step.of_zero _ _ true q247) :); have q249 := (Mist.Rule.bridge_nn q2 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q14) (@And.left _ _ (@Model.rho_sub_rules _ w P _))) q248 :);
     have q250 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q249) (Iff.mpr q66 q230) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _
     (@Model.rho_basic _ w _)) q250 :) :); have q253 := (Tropic.Step.prod_nz Mist.kit q4 q12 q14 (@Eq.refl ℝ q14) q128 q252 :); have q254 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q253) :);
     have q255 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q25 14 q15 69 rfl rfl) q254 :); have q256 := (Mist.Rule.bridge_lr q2 q14 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q14) (@And.left _ _
     (@Model.rho_sub_rules _ w P _))) q241 :); have q257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 14)) q255 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q42 q256) :);
     have q258 := (Mist.Rule.bridge_np q16 q2 false (Tropic.Op.maxY Mist.kit q10 q2) q241 :); have q263 := (fun (q261 : Tropic.Good Mist.kit false false q16) => Mist.Rule.bridge_np q16 q2 false (Tropic.Op.maxY Mist.kit q10 q2) q241
     (Tropic.Step.of_zero _ _ true q261) :); have q264 := (Tropic.Step.prod_nz Mist.kit q4 q16 q17 (@Eq.refl ℝ q17) q128 q263 :); have q265 := (Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q264) :);
     have q266 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q25 20 q18 69 rfl rfl) q265 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) q234 (Tropic.Pack.spot
     (Nat.pow 69 7)) q83 :); have q292 := (fun (q236 : ¬Tropic.Good Mist.kit false false q86) => have q243 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q10 q11 q236) :); have q244 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q13 (Real.log q11)) true q243 :); have q245 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q119 q244) :);
     have q246 := (Tropic.Lin.plus _ _ _ _ _ q118 _ (Tropic.Lin.plus _ _ _ _ _ q235 _ q245) :); have q268 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q10 q11 q236) :); have q273 := (fun
     (q267 : Tropic.Good Mist.kit true true q11) => have q269 := (Tropic.Step.prod_sign Mist.kit q4 q12 q14 rfl false true q230 (Mist.Rule.bridge_nn q12 q11 true q268 q267) :); have q270 := (Mist.Rule.bridge_nn q2 q14 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q2 q14) (@And.left _ _ (@Model.rho_sub_rules _ w P _))) q269 :); have q271 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q270)
     (Iff.mpr q66 q230) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _ (@Model.rho_basic _ w _)) q271 :) :); have q274 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q98 (Mist.Rule.bridge_lr q11 q17 false q149 q273) :);
     have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 20)) q266 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 22))) q274 :); have q279 := (fun (q242 : ¬Tropic.Good Mist.kit false false q112) =>
     have q259 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q10 q2 q242) :); have q260 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q113 (Mist.Rule.bridge_lr q16 q2 false q259 q258) :); have q276 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q260 _ q275 :); have q277 := (Tropic.Lin.plus _ _ _ _ _ q246 _ (Tropic.Lin.plus _ _ _ _ _ q257 _ q276) :); (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot
     (Nat.pow 69 9)) (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot (Nat.pow 69 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 10)) (Tropic.Pack.spot (Nat.pow 69 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.spot (Nat.pow 69 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 16)) (Tropic.Pack.spot
     (Nat.pow 69 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.Pack.spot (Nat.pow 69 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22))
     (Tropic.Pack.spot (Nat.pow 69 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 11)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 0))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 22))))))) q277 1 (@Tropic.checked _ q25 _ 69 rfl rfl) (Mist.Rule.bridge_s q8 q2 false q65 q241) :) :); have q280 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q279) :); have q282 := (fun
     (q237 : Tropic.Good Mist.kit true true q10) => Mist.Rule.bridge_np q16 q2 false (Tropic.Op.maxY Mist.kit q10 q2) q241 (Mist.Rule.bridge_nn q16 q10 true q280 q237) :); have q283 := (Mist.Rule.bridge_l q12 q10 false
     (Tropic.Op.maxX Mist.kit q10 q11) q282 :); have q284 := (Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro Mist.kit q25 23 q19 69 rfl rfl) q283 :); have q285 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 23)) q284
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q119 q244) :); have q286 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q279) :); have q287 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Real.log q16) (Real.log q10)) true q286 :); have q288 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q92 q287) _ q275 :);
     have q290 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q289) _ (Tropic.Lin.plus _ _ _ _ _ q285 _ q288) :); (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 69 9))
     (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0))
     (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 10)) (Tropic.Pack.spot (Nat.pow 69 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.Pack.spot (Nat.pow 69 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22)) (Tropic.Pack.spot
     (Nat.pow 69 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) (Tropic.Pack.spot
     (Nat.pow 69 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 22))))))) q290 0 (@Tropic.checked _ q25 _ 69 rfl rfl) (Mist.Rule.bridge_s q8 q2 false q65 q241) :) :); have q293 := (Mist.Rule.bridge_eq _ _
     (Classical.byContradiction q292) :); have q294 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q25 23 q19 69 rfl rfl) (Tropic.Step.of_zero Mist.kit q19 true q293) :); have q295 := (Tropic.Lin.plus _ _ _ _ _ q84
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23))) q294 :); have q296 := (Tropic.Lin.plus _ _ _ _ _ q57 _ (Tropic.Lin.plus _ _ _ _ _ q235 _ q295) :); have q307 := (fun (q305 : Tropic.Good Mist.kit false false q20) =>
     Mist.Rule.bridge_np q20 q2 false (Tropic.Op.maxX Mist.kit q2 q11) q241 (Tropic.Step.of_zero _ _ true q305) :); have q308 := (Tropic.Step.prod_nz Mist.kit q4 q20 q22 (@Eq.refl ℝ q22) q128 q307 :);
     have q309 := (Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q308) :); have q310 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q25 29 q23 69 rfl rfl) q309 :);
     have q312 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q292) :); have q317 := (fun (q311 : Tropic.Good Mist.kit true true q10) => have q313 := (Tropic.Step.prod_sign Mist.kit q4 q12 q14 rfl false true q230
     (Mist.Rule.bridge_nn q12 q10 true q312 q311) :); have q314 := (Mist.Rule.bridge_nn q2 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q14) (@And.left _ _ (@Model.rho_sub_rules _ w P _))) q313 :);
     have q315 := (Tropic.Step.prod_sign Mist.kit D.r q6 q8 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q61 q314) (Iff.mpr q66 q230) :); (Mist.Rule.bridge_pn q8 q2 false q65 (@And.left _ _
     (@Model.rho_basic _ w _)) q315 :) :); have q318 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q47 (Mist.Rule.bridge_lr q10 q22 false q199 q317) :); have q319 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 29)) q310
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 31))) q318 :); have q325 := (fun (q297 : ¬Tropic.Good Mist.kit false false q180) => have q299 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q2 q11 q297) :);
     have q301 := (fun (q298 : Tropic.Good Mist.kit true true q11) => Mist.Rule.bridge_np q20 q2 false (Tropic.Op.maxX Mist.kit q2 q11) q241 (Mist.Rule.bridge_nn q20 q11 true q299 q298) :); have q302 := (Mist.Rule.bridge_l q12 q11 false
     (Tropic.Op.maxY Mist.kit q10 q11) q301 :); have q303 := (Tropic.Lin.ofGood _ _ true q9 false _ _ q119 q302 :); have q304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23))) q294 (Tropic.Pack.spot
     (Nat.pow 69 10)) q303 :); have q320 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q2 q11 q297) :); have q321 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q21 (Real.log q11)) true q320 :);
     have q322 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q209 q321) _ q319 :); have q323 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.plus _ q25 _ q9 _ q185 _ q289) _
     (Tropic.Lin.plus _ _ _ _ _ q304 _ q322) :); (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.spot_intro Mist.kit q25 9 q9 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot
     (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 69 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 10)) (Tropic.Pack.spot (Nat.pow 69 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.Pack.spot (Nat.pow 69 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot
     (Nat.pow 69 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29)) (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 31)) (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24)))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 69 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) (Tropic.Pack.spot (Nat.pow 69 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23)))
     (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 31))))))) q323 0
     (@Tropic.checked _ q25 _ 69 rfl rfl) (Mist.Rule.bridge_s q8 q2 false q65 q241) :) :); have q326 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q325) :); have q327 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (Tropic.spot_intro Mist.kit q25 32 q24 69 rfl rfl) (Tropic.Step.of_zero Mist.kit q24 true q326) :); have q328 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 32))) q327 _ q319 :);
     have q329 := (Tropic.Lin.plus _ _ _ _ _ q296 _ (Tropic.Lin.plus _ _ _ _ _ q257 _ q328) :);
     (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 69 9)) (@Tropic.spot_intro _ _ 9 _ 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23))
        (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot
        (Nat.pow 69 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.spot (Nat.pow 69 15)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 16)) (Tropic.Pack.spot (Nat.pow 69 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 32)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 27)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Pack.spot (Nat.pow 69 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29))
        (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 31)) (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 69 24)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) 2) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 69 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 32))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 31))))))) q329 1
        (@Tropic.checked _ q25 _ 69 rfl rfl) (Mist.Rule.bridge_s q8 q2 false q65 q241) :)
   exact Classical.byContradiction q331)

def recenter (P : Pt) : Disk E w := { D with center := P }

@[simp] lemma recenter_r (P) : (D.recenter P).r = D.r := rfl
@[simp] lemma recenter_center (P) : (D.recenter P).center = P := rfl

lemma half_sub' (hp : P ∈ D.half) (Q) (hq : Q ∈ D.half.recenter P) : Q ∈ D := by
  simp only [mem_iff, recenter_center, recenter_r, half_center, half_r] at hp hq ⊢
  rw [show Q-D.center = Q-P + (P-D.center) by abel]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Model.rho E.toModel w (Q - P + (P - D.center))
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w 2
   let q5 := Tropic.Op.inv Mist.kit q4
   let q6 := Tropic.Op.div Mist.kit D.r q4
   let q7 := Real.log q6
   let q8 := Model.rho E.toModel w (P - D.center)
   let q9 := Tropic.Op.sub Mist.kit q7 (Real.log q8)
   let q10 := Model.rho E.toModel w (Q - P)
   let q11 := Tropic.Op.sup Mist.kit q10 q8
   let q12 := Real.log q11
   let q13 := Tropic.Op.mul Mist.kit q4 q11
   let q14 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) q12) (Real.log q13)
   let q15 := Tropic.Op.sub Mist.kit q7 (Real.log q10)
   let q16 := Tropic.Op.sub Mist.kit q12 (Real.log q10)
   let q17 : (Tropic.Basis Mist.kit) := { base := 35, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)) fun h => Real.log q2)
                                            (Tropic.fork Mist.kit 2 (fun h => Real.log D.r) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) fun h => Real.log q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                            Tropic.Step.zero Mist.kit) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q5)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
                                            (Real.log q5)) q7) (Tropic.fork Mist.kit 8 (fun h => q7) fun h => q9)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h =>
     Tropic.Op.sub Mist.kit q12 (Real.log q8)) (Tropic.fork Mist.kit 12 (fun h => q12) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit (Real.log q4) q12) fun h => q14))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
     Real.log q13) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 17 (fun h => q15) (Tropic.fork Mist.kit 18 (fun h => Real.log q10) fun h => q16)))) }
   have q18 := Tropic.spot_intro Mist.kit q17 0 (Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)) 35 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q17 1 (Real.log q2) 35 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit q17 2 (Real.log D.r) 35 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q2)
   have q22 := Tropic.spot_intro Mist.kit q17 3 (Real.log q5) 35 rfl rfl
   have q23 := Tropic.spot_intro Mist.kit q17 4 (Real.log q4) 35 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit q17 5 (Tropic.Step.zero Mist.kit) 35 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (Mist.Rule.log_inv q4)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21) _ (Tropic.Lin.rzNeg _ _ _ q25)
   have q27 := Tropic.Lin.radd _ _ _ _ q20 _ _ q22 _ _ (@Tropic.spot_intro _ q17 6 _ 35 rfl rfl) rfl
   have q28 := Tropic.spot_intro Mist.kit q17 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q5)) q7) 35 rfl rfl
   have q29 := Tropic.spot_intro Mist.kit q17 6 (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q5)) 35 rfl rfl
   have q30 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q5)) q7
   have q31 := Tropic.Lin.radd _ _ _ _ q28 _ _ (Tropic.spot_intro Mist.kit q17 8 q7 35 rfl rfl) _ _ q29 q30
   have q32 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzNeg _ _ _ q31)
   have q33 := Tropic.spot_intro Mist.kit q17 18 (Real.log q10) 35 rfl rfl
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 19 q16 35 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro Mist.kit q17 12 q12 35 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log q10))
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 17 q15 35 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro Mist.kit q17 8 q7 35 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q10))
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q34
   have q37 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q17 q14 _ (@Tropic.spot_intro _ q17 14 q14 35 rfl rfl) _ _ (@Tropic.spot_intro _ q17 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ q17 13 _ 35 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q38 := Tropic.spot_intro Mist.kit q17 16 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) 35 rfl rfl
   have q39 := Tropic.spot_intro Mist.kit q17 15 (Real.log q13) 35 rfl rfl
   have q40 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q13)
   have q41 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q39 _ _ q19 q40)
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 _ _ q23 q12 _ (Tropic.spot_intro Mist.kit q17 12 q12 35 rfl rfl) _ _ (@Tropic.spot_intro _ q17 13 _ 35 rfl rfl) rfl) _ q41
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q32) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q42)
   have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q52 := fun (q50 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q10)) => Iff.mp (Tropic.Op.ltNot Mist.kit q10 q6) hq (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q10) q50)
   have q53 := Tropic.Step.inv_good Mist.kit q4 q5 rfl true false
   let q54 := Tropic.Step.one Mist.kit
   have q57 := Tropic.Step.inv_good Mist.kit q4 q5 rfl true true
   have q68 := fun (q66 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) (Tropic.Step.of_zero _ _ true q66)
   have q69 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit D.r q4) q68
   have q70 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q5)) q7) false q69
   let q72 := Tropic.Op.sub Mist.kit q11 q10
   have q73 := Tropic.spot_intro Mist.kit q17 10 (Real.log q8) 35 rfl rfl
   have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 9 q9 35 rfl rfl) _ _ q73 _ _ (Tropic.spot_intro Mist.kit q17 8 q7 35 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q8))
   have q75 := Tropic.spot_intro Mist.kit q17 11 (Tropic.Op.sub Mist.kit q12 (Real.log q8)) 35 rfl rfl
   have q76 := Tropic.Lin.radd _ _ _ _ q75 _ _ q73 _ _ (Tropic.spot_intro Mist.kit q17 12 q12 35 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log q8))
   have q77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q74) _ q76
   have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q32) _ (Tropic.Lin.rzPlus _ _ _ q77 _ q42)
   have q86 := Tropic.Step.inv_good Mist.kit q4 q5 rfl false false
   have q89 := fun (q85 : Tropic.Good Mist.kit false false q4) => have q87 := (Tropic.Step.prod_right _ D.r _ q6 (Tropic.Op.divRow Mist.kit D.r q4) (Iff.mpr q86 q85) :);
     (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) (Tropic.Step.of_zero _ _ true q87) :)
   have q108 := fun (q106 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q8)) => Iff.mp (Tropic.Op.ltNot Mist.kit q8 q6) hp (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q8) q106)
   let q138 := Model.rho E.toModel w Q
   have q139 := @Iff.mp (q138 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q138 q54)) (Tropic.Op.leSub Mist.kit q138 q54) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w Q)))
   have q141 := fun (q137 : ¬Tropic.Good Mist.kit true false q54) => Mist.Rule.bridge_np q138 q54 true q139 q137 (@And.left _ _ (@Model.rho_basic _ w Q))
   have q195 := fun (q1 : ¬q2 < D.r) => have q47 := (fun (q45 : ¬Tropic.Op.le Mist.kit D.r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 D.r) q45) :); have q48 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q2))
     (Tropic.Op.leSub Mist.kit D.r q2) (Classical.byContradiction q47) :); have q132 := (fun (q58 : Tropic.Good Mist.kit true false q5) => have q62 := (fun (q59 : Tropic.Good Mist.kit true true D.r) =>
     have q60 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit D.r q4) _ _ q59 (@Iff.mpr _ _ q53 (@Iff.mp _ _ q53 q58)) :); (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) q60 :) :);
     have q63 := (Tropic.Lin.ofGood _ _ true q15 true _ _ q18 (Mist.Rule.bridge_lr D.r q2 false q48 q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))
     (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q24 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q43) _ q64 :);
     have q79 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q18 (Mist.Rule.bridge_lr D.r q2 false q48 q62) :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q44)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q78) _ q80 :); have q95 := (fun (q90 : Tropic.Good Mist.kit false false q11) =>
     have q91 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _ (@Iff.mp _ _ q53 q58) (Tropic.Step.of_zero _ _ true q90) :); have q92 := (Mist.Rule.bridge_nn q2 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _
     (@Model.rho_add_rules _ w _ _))) q91 :); have q93 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q92) (Iff.mpr q53 (@Iff.mp _ _ q53 q58)) :);
     (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) q93 :) :); have q96 := (Tropic.Step.prod_nz Mist.kit q4 q11 q13 (@Eq.refl ℝ q13) q89 q95 :); have q97 := (Tropic.Step.of_zero Mist.kit q14 false
     (Mist.Rule.log_mul _ _ _ rfl q96) :); have q98 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q17 14 q14 35 rfl rfl) q97 :); have q102 := (fun (q99 : Tropic.Good Mist.kit true true q2) =>
     have q100 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q99) (Iff.mpr q53 (@Iff.mp _ _ q53 q58)) :); (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _
     (@Model.rho_basic _ w _)) q100 :) :); have q103 := (Mist.Rule.bridge_lr q2 q13 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 35 14)) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q38 q103) :); have q117 := (fun (q71 : ¬Tropic.Good Mist.kit false false q72) =>
     have q82 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q10 q8 q71) :); have q83 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q12 (Real.log q8)) true q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 7)) (@Tropic.Lin.ofGood _ q17 _ q9 _ _ _ q28 q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q75 q83) :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q81 _
     (Tropic.Lin.plus _ _ _ _ _ q84 _ q104) :); have q110 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q10 q8 q71) :); have q115 := (fun (q109 : Tropic.Good Mist.kit true true q8) =>
     have q111 := (Tropic.Step.prod_sign _ _ q11 q13 rfl _ true (@Iff.mp _ _ q53 q58) (Mist.Rule.bridge_nn q11 q8 true q110 q109) :); have q112 := (Mist.Rule.bridge_nn q2 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _
     (@Model.rho_add_rules _ w _ _))) q111 :); have q113 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q112) (Iff.mpr q53 (@Iff.mp _ _ q53 q58)) :);
     (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) q113 :) :); (Tropic.Lin.finish Mist.kit q17 true q9 true (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro Mist.kit q17 9 q9 35 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot
     (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot
     (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) q105 0
     (@Tropic.checked _ q17 _ 35 rfl rfl) (Mist.Rule.bridge_s q6 q8 false q108 q115) :) :); have q118 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q117) :); have q119 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (Tropic.spot_intro Mist.kit q17 19 q16 35 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 true q118) :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q28 q70) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 19))) q119 :); have q121 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q17 14 q14 35 rfl rfl) q97 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q121
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Lin.ofGood _ _ true q15 true _ _ q38 q103) :); have q123 := (Tropic.Lin.plus _ _ _ _ _ q65 _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q122) :);
     have q125 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q117) :); have q130 := (fun (q124 : Tropic.Good Mist.kit true true q10) => have q126 := (Tropic.Step.prod_sign _ _ q11 q13 rfl _ true (@Iff.mp _ _ q53 q58)
     (Mist.Rule.bridge_nn q11 q10 true q125 q124) :); have q127 := (Mist.Rule.bridge_nn q2 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q126 :);
     have q128 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q127) (Iff.mpr q53 (@Iff.mp _ _ q53 q58)) :); (Mist.Rule.bridge_pn q6 q10 false q52
     (@And.left _ _ (@Model.rho_basic _ w _)) q128 :) :); (Tropic.Lin.finish Mist.kit q17 true q15 true (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.spot_intro Mist.kit q17 17 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) q123 0 (@Tropic.checked _ q17 _ 35 rfl rfl)
     (Mist.Rule.bridge_s q6 q10 false q52 q130) :) :); have q134 := (fun (q55 : q4 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q56 := (@Iff.mp (q4 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 (Mist.Rule.nat 2)))
     (Tropic.Op.eqSub Mist.kit q4 (Mist.Rule.nat 2)) (And.left q55) :); (Mist.Rule.bridge_np q4 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q56) (Mist.Rule.pos_nat 0) (Iff.mp q57 (Tropic.Step.sign_cover _ _ q132)) :) :);
     have q135 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q134) :); have q136 := (@Iff.mp (q4 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 q54)) (Tropic.Op.eqSub Mist.kit q4 q54) q135 :);
     have q142 := (Mist.Rule.bridge_nn q4 q54 false (Tropic.Step.of_zero _ _ false q136) (Classical.byContradiction q141) :); have q145 := (fun (q49 : Tropic.Good Mist.kit true true D.r) => have q143 := (Tropic.Step.prod_sign _ _ _ q6
     (Tropic.Op.divRow Mist.kit D.r q4) _ _ q49 (Iff.mpr q53 q142) :); (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) q143 :) :); have q146 := (Tropic.Lin.ofGood _ _ true q15 true _ _ q18
     (Mist.Rule.bridge_lr D.r q2 false q48 q145) :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q24 q44) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 0))) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q43) _ q147 :); have q158 := (fun (q153 : Tropic.Good Mist.kit false false q11) =>
     have q154 := (Tropic.Step.prod_sign Mist.kit q4 q11 q13 (@Eq.refl ℝ q13) false true q142 (Tropic.Step.of_zero _ _ true q153) :); have q155 := (Mist.Rule.bridge_nn q2 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _
     (@Model.rho_add_rules _ w _ _))) q154 :); have q156 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q155) (Iff.mpr q53 q142) :);
     (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) q156 :) :); have q159 := (Tropic.Step.prod_nz Mist.kit q4 q11 q13 (@Eq.refl ℝ q13) q89 q158 :); have q160 := (Tropic.Step.of_zero Mist.kit q14 false
     (Mist.Rule.log_mul _ _ _ rfl q159) :); have q161 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q17 14 q14 35 rfl rfl) q160 :); have q165 := (fun (q162 : Tropic.Good Mist.kit true true q2) =>
     have q163 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q162) (Iff.mpr q53 q142) :); (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _
     (@Model.rho_basic _ w _)) q163 :) :); have q166 := (Mist.Rule.bridge_lr q2 q13 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 35 14)) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q38 q166) :); have q168 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q18
     (Mist.Rule.bridge_lr D.r q2 false q48 q145) :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q44) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 0))) q168 :); have q170 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q78) _ q169 :); have q180 := (fun (q149 : ¬Tropic.Good Mist.kit false false q72) => have q150 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q10 q8 q149) :); have q151 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q12 (Real.log q8)) true q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7))
     (@Tropic.Lin.ofGood _ q17 _ q9 _ _ _ q28 q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q75 q151) :); have q171 := (Tropic.Lin.plus _ _ _ _ _ q170 _
     (Tropic.Lin.plus _ _ _ _ _ q152 _ q167) :); have q173 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q10 q8 q149) :); have q178 := (fun (q172 : Tropic.Good Mist.kit true true q8) =>
     have q174 := (Tropic.Step.prod_sign Mist.kit q4 q11 q13 rfl false true q142 (Mist.Rule.bridge_nn q11 q8 true q173 q172) :); have q175 := (Mist.Rule.bridge_nn q2 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _
     (@Model.rho_add_rules _ w _ _))) q174 :); have q176 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q175) (Iff.mpr q53 q142) :);
     (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) q176 :) :); (Tropic.Lin.finish Mist.kit q17 true q9 true (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro Mist.kit q17 9 q9 35 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot
     (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot
     (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) q171 0
     (@Tropic.checked _ q17 _ 35 rfl rfl) (Mist.Rule.bridge_s q6 q8 false q108 q178) :) :); have q181 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q180) :); have q182 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (Tropic.spot_intro Mist.kit q17 19 q16 35 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 true q181) :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q28 q70) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 19))) q182 :); have q184 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q17 14 q14 35 rfl rfl) q160 :); have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q184
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Lin.ofGood _ _ true q15 true _ _ q38 q166) :); have q186 := (Tropic.Lin.plus _ _ _ _ _ q148 _ (Tropic.Lin.plus _ _ _ _ _ q183 _ q185) :);
     have q188 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q180) :); have q193 := (fun (q187 : Tropic.Good Mist.kit true true q10) => have q189 := (Tropic.Step.prod_sign Mist.kit q4 q11 q13 rfl false true q142
     (Mist.Rule.bridge_nn q11 q10 true q188 q187) :); have q190 := (Mist.Rule.bridge_nn q2 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q13) (@And.left _ _ (@Model.rho_add_rules _ w _ _))) q189 :);
     have q191 := (Tropic.Step.prod_sign Mist.kit D.r q5 q6 (Tropic.Op.divRow Mist.kit D.r q4) true false (Mist.Rule.bridge_nn D.r q2 true q48 q190) (Iff.mpr q53 q142) :); (Mist.Rule.bridge_pn q6 q10 false q52 (@And.left _ _
     (@Model.rho_basic _ w _)) q191 :) :); (Tropic.Lin.finish Mist.kit q17 true q15 true (Tropic.Pack.spot (Nat.pow 35 17)) (@Tropic.spot_intro _ _ 17 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))))) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) q186 0
                                              (@Tropic.checked _ q17 _ 35 rfl rfl) (Mist.Rule.bridge_s q6 q10 false q52 q193) :)
   exact Classical.byContradiction q195)

end Disk

end OAI.NumberTheory.ShaFiniteness.Jets
