-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.FQ.Mill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi Input.pair Input.pairShape Input.reg

/-- Same system at higher precision (through a larger scale). -/
structure Zoom (z : Input) where
  scale : Scale
  le : z.G ≤ scale
  big : 1 ≺ₐ[scale.v] z.Gbig

namespace Zoom
variable {z : Input} (r : Zoom z)

@[implicit_reducible] def high : Input :=
  { z with G := r.scale
           L_mod := by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                        have q10 := fun (q3 : ShelfModel.Stage) => have q8 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q3 z.f q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
                          (@Transfer.Prog.models_empty q3) q5 :); have q7 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.L) _ (fixed ℝ) _ q6 (@Transfer.tr_std q3 Type ℝ) :); (Transfer.doneBase q3 _ q7 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q3 (Type 2) Frame) q8 :)
                        have q11 := Transfer.doneClose _ _ q10
                        have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q13 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                        let q14 := Tropic.Step.cost q13 (Scale.v z.G)
                        let q15 := Tropic.Step.one q13
                        have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q17 := Tropic.spot_intro q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q14) (Tropic.fork q13 1 (fun h => q15) fun h => Scale.v z.G)) (Tropic.fork q13 3 (fun h => Transfer.Prog.read
                          ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) (Tropic.fork q13 4 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v z.G))) }) 1 q15 11 rfl rfl
                        have q18 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q17)
                        have q20 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q13 _ _ (@Tropic.Lin.rscale q13 _ _ _ (@Tropic.spot_intro q13 _ 4 _ 11 rfl rfl) q15 _ q17 1 2 (@Tropic.Op.castRow q13 2)) _ (@Tropic.Lin.radd q13 _ _ _
                          (@Tropic.spot_intro q13 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
                        have q21 := Tropic.spot_intro q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q14) (Tropic.fork q13 1 (fun h => q15) fun h => Scale.v z.G)) (Tropic.fork q13 3 (fun h => Transfer.Prog.read
                          ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) (Tropic.fork q13 4 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v z.G))) }) 2 (Scale.v z.G) 11 rfl rfl
                        have q22 := Tropic.spot_intro q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q14) (Tropic.fork q13 1 (fun h => q15) fun h => Scale.v z.G)) (Tropic.fork q13 3 (fun h => Transfer.Prog.read
                          ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) (Tropic.fork q13 4 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v z.G))) }) 5 (Tropic.Op.sub q13 2 (Scale.v z.G)) 11 rfl rfl
                        have q23 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 2 (Scale.v z.G))) (Tropic.Op.leSub q13 2 (Scale.v z.G)) (Scale.two_le z.G)
                        have q26 := fun (q19 : ¬Tropic.Promo q13 true q15 (Scale.v z.G)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q19)
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q22 q23) :);
                          (Tropic.Lin.finish q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q14) (Tropic.fork q13 1 (fun h => q15) fun h => Scale.v z.G)) (Tropic.fork q13 3 (fun h => Transfer.Prog.read
                             ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) (Tropic.fork q13 4 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v z.G))) }) true q15 true (Tropic.Pack.spot (Nat.pow 11 1)) q17
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 1 (@Tropic.checked q13 _ _ 11 rfl rfl) (Tropic.Step.pos_one q13) :)
                        have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26)
                        let q28 := Tropic.Step.two q13
                        have q34 := fun (q32 : Tropic.Good q13 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                        have q36 := Tropic.Mag.ofUnit q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q14) (Tropic.fork q13 1 (fun h => q15) fun h => Scale.v z.G)) (Tropic.fork q13 3 (fun h => Transfer.Prog.read
                          ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) (Tropic.fork q13 4 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v z.G))) }) (Scale.v r.scale) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 11 1))) q18
                        have q44 := Tropic.spot_intro q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q14) (Tropic.fork q13 1 (fun h => q15) fun h => Scale.v z.G)) (Tropic.fork q13 3 (fun h => Transfer.Prog.read
                          ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) (Tropic.fork q13 4 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v z.G))) }) 3 (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ =>
                          ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) 11 rfl rfl
                        have q48 := Tropic.checked q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q14) (Tropic.fork q13 1 (fun h => q15) fun h => Scale.v z.G)) (Tropic.fork q13 3 (fun h => Transfer.Prog.read
                          ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) (Tropic.fork q13 4 (fun h => 2) fun h => Tropic.Op.sub q13 2 (Scale.v z.G))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                        have q50 := fun (q1 : ¬Grow (Scale.v r.scale) (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) 1) => have q29 := (Tropic.Step.cmp_link _ q28 _ _ q27
                          (@Tropic.Step.cmp_link q13 _ _ q15 (Input.L_mod z) (@Tropic.Step.cmp_z q13 _ _ q15 q1)) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 2 _ 11 rfl rfl) _ _ q17 (@le z r) q29
                          (Tropic.Mag.rootMark q13 (Scale.v r.scale)) :); have q40 := (fun (q31 : Tropic.Cmp q13 q28 q14 q15) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 0 q14 11 rfl rfl) _ _ q17 q31 q34
                          (Tropic.Mag.twoMark q13 (Scale.v r.scale)) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 0 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q35) (@Tropic.checked q13 _ _ 11 rfl rfl) :);
                          have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 3 _ 11 rfl rfl) _ _ q17 (Input.L_mod z) (@Tropic.Step.cmp_z q13 _ _ q15 q1) q37 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                          (@Tropic.spot_intro q13 _ 3 _ 11 rfl rfl) q1 (@Tropic.Step.cmp_link q13 _ _ q15 (Input.L_mod z) (@Tropic.Step.cmp_z q13 _ _ q15 q1)) _ q38 (@Tropic.checked q13 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :);
                          have q41 := (Tropic.Mag.weak _ _ _ q28 _ _ (@Tropic.spot_intro q13 _ 0 q14 11 rfl rfl) _ _ q21 (Tropic.Step.cost_ub _ _ q40) q34 (Tropic.Mag.twoMark q13 (Scale.v r.scale)) :);
                          have q42 := (Tropic.Mag.plus _ _ _ _ q30 _ q41 :); have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q42) (@Tropic.checked q13 _ _ 11 rfl rfl) :);
                          have q45 := (Tropic.Step.cmp_z q13 (Scale.v r.scale) (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) q15 q1 :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q17
                          (Input.L_mod z) q45 q43 :); have q47 := (Tropic.Step.cmp_link q13 (Scale.v z.G) (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => ρ.2.s.L) q2 (fixed ℝ) q11) q15 (Input.L_mod z) q45 :);
                          have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q44 q1 q47 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :)
                        exact Classical.byContradiction q50)
           g_large := r.big
           marks_light := ⟨by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                               let q3 := HFinset (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) q2)
                               have q14 := fun (q4 : ShelfModel.Stage) => have q12 := (fun (q5 : ShelfModel.Sample → Frame) (q6 : Rep q4 z.f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q5
                                 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                 (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) q2) _ (fun i => (q5 i).Label) (@Transfer.Prog.models_empty q4) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 Finset ρ.2) _ _ q9 :); have q11 := (@Transfer.Prog.fits q4 ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 (fun i => ⟨PUnit.unit, q5 i⟩) q7 q10 :);
                                 (Transfer.doneBase q4 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Frame) q12 :)
                               have q15 := Transfer.doneClose _ _ q14
                               have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q17 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q16 }
                               let q18 := Tropic.Step.cost q17 (Scale.v z.G)
                               let q19 := Tropic.Step.one q17
                               have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q21 := Tropic.spot_intro q17 ({ base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q18) (Tropic.fork q17 1 (fun h => q19) fun h => Scale.v z.G)) (Tropic.fork q17 3 (fun h => hnatCast
                                 (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) (Tropic.fork q17 4 (fun h => 2) fun h => Tropic.Op.sub q17 2
                                 (Scale.v z.G))) }) 1 q19 11 rfl rfl
                               have q22 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q21)
                               have q24 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q17 _ _ (@Tropic.Lin.rscale q17 _ _ _ (@Tropic.spot_intro q17 _ 4 _ 11 rfl rfl) q19 _ q21 1 2 (@Tropic.Op.castRow q17 2)) _
                                 (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q17 _ _)))
                               have q25 := Tropic.spot_intro q17 ({ base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q18) (Tropic.fork q17 1 (fun h => q19) fun h => Scale.v z.G)) (Tropic.fork q17 3 (fun h => hnatCast
                                 (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) (Tropic.fork q17 4 (fun h => 2) fun h => Tropic.Op.sub q17 2 (Scale.v z.G))) }) 2
                                 (Scale.v z.G) 11 rfl rfl
                               have q26 := Tropic.spot_intro q17 ({ base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q18) (Tropic.fork q17 1 (fun h => q19) fun h => Scale.v z.G)) (Tropic.fork q17 3 (fun h => hnatCast
                                 (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) (Tropic.fork q17 4 (fun h => 2) fun h => Tropic.Op.sub q17 2 (Scale.v z.G))) }) 5
                                 (Tropic.Op.sub q17 2 (Scale.v z.G)) 11 rfl rfl
                               have q27 := @Iff.mp _ (Tropic.Good q17 true true (Tropic.Op.sub q17 2 (Scale.v z.G))) (Tropic.Op.leSub q17 2 (Scale.v z.G)) (Scale.two_le z.G)
                               have q30 := fun (q23 : ¬Tropic.Promo q17 true q19 (Scale.v z.G)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q23)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q26 q27) :);
                                 (Tropic.Lin.finish q17 ({ base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q18) (Tropic.fork q17 1 (fun h => q19) fun h => Scale.v z.G)) (Tropic.fork q17 3 (fun h => hnatCast (HFinset.card
                                    (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) (Tropic.fork q17 4 (fun h => 2) fun h => Tropic.Op.sub q17 2 (Scale.v z.G))) }) true q19 true
                                    (Tropic.Pack.spot (Nat.pow 11 1)) q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 1 (@Tropic.checked q17 _ _ 11 rfl rfl)
                                    (Tropic.Step.pos_one q17) :)
                               have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                               let q32 := Tropic.Step.two q17
                               have q38 := fun (q36 : Tropic.Good q17 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                               have q40 := Tropic.Mag.ofUnit q17 ({ base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q18) (Tropic.fork q17 1 (fun h => q19) fun h => Scale.v z.G)) (Tropic.fork q17 3 (fun h => hnatCast
                                 (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) (Tropic.fork q17 4 (fun h => 2) fun h => Tropic.Op.sub q17 2 (Scale.v z.G))) })
                                 (Scale.v r.scale) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q22
                               have q48 := Tropic.spot_intro q17 ({ base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q18) (Tropic.fork q17 1 (fun h => q19) fun h => Scale.v z.G)) (Tropic.fork q17 3 (fun h => hnatCast
                                 (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) (Tropic.fork q17 4 (fun h => 2) fun h => Tropic.Op.sub q17 2 (Scale.v z.G))) }) 3
                                 (hnatCast (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) 11 rfl rfl
                               have q52 := Tropic.checked q17 ({ base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q18) (Tropic.fork q17 1 (fun h => q19) fun h => Scale.v z.G)) (Tropic.fork q17 3 (fun h => hnatCast
                                 (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) (Tropic.fork q17 4 (fun h => 2) fun h => Tropic.Op.sub q17 2 (Scale.v z.G))) })
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                               have q54 := fun (q1 : ¬Scale.Mod r.scale (hnatCast (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15)))) =>
                                 have q33 := (Tropic.Step.cmp_link _ q32 _ _ q31 (@Tropic.Step.cmp_link q17 _ _ q19 (@Scale.Light.bound _ _ _ (@Input.marks_light z)) (@Tropic.Step.cmp_z q17 _ _ q19 q1)) :);
                                 have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 2 _ 11 rfl rfl) _ _ q21 (@le z r) q33 (Tropic.Mag.rootMark q17 (Scale.v r.scale)) :); have q44 := (fun (q35 : Tropic.Cmp q17 q32 q18 q19) =>
                                 have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 0 q18 11 rfl rfl) _ _ q21 q35 q38 (Tropic.Mag.twoMark q17 (Scale.v r.scale)) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _
                                 (@Tropic.spot_intro q17 _ 0 q18 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q39) (@Tropic.checked q17 _ _ 11 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (@Tropic.spot_intro q17 _ 3 _ 11 rfl rfl) _ _ q21 (@Scale.Light.bound _ _ _ (@Input.marks_light z)) (@Tropic.Step.cmp_z q17 _ _ q19 q1) q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _
                                 (@Tropic.spot_intro q17 _ 3 _ 11 rfl rfl) q1 (@Tropic.Step.cmp_link q17 _ _ q19 (@Scale.Light.bound _ _ _ (@Input.marks_light z)) (@Tropic.Step.cmp_z q17 _ _ q19 q1)) _ q42
                                 (@Tropic.checked q17 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Mag.weak _ _ _ q32 _ _ (@Tropic.spot_intro q17 _ 0 q18 11 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q44) q38
                                 (Tropic.Mag.twoMark q17 (Scale.v r.scale)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q34 _ q45 :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _
                                 (Tropic.Mag.plus _ _ _ _ q40 _ q46) (@Tropic.checked q17 _ _ 11 rfl rfl) :); have q49 := (Tropic.Step.cmp_z q17 (Scale.v r.scale) (hnatCast (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame)
                                 (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) q19 q1 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q21 (@Scale.Light.bound _ _ _ (Input.marks_light z)) q49 q47 :);
                                 have q51 := (Tropic.Step.cmp_link q17 (Scale.v z.G) (hnatCast (HFinset.card (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) q2 q3 q15))) q19
                                 (@Scale.Light.bound _ _ _ (Input.marks_light z)) q49 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q48 q1 q51 _ q50 q52 :); (Tropic.Mag.finish _ _ q53 :)
                               exact Classical.byContradiction q54)⟩ }

attribute [local reducible] high

abbrev up (a : z.Reg) : r.high.Reg :=
  ⟨a.val, by
    change r.scale.Mod (z.vol a)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Subtype.property (NSA.Obj.El (Input.shapes z)) (fun a => Input.Active z a) a
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q8 := Tropic.Step.cost q4 (Scale.v z.G)
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v z.G)) (Tropic.fork q4 3 (fun h => Input.vol z a.val) (Tropic.fork q4 4 (fun h =>
       2) fun h => Tropic.Op.sub q4 2 (Scale.v z.G))) }) 1 q5 11 rfl rfl
     have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
     have q13 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q5 _ q10 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
       (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v z.G)) (Tropic.fork q4 3 (fun h => Input.vol z a.val) (Tropic.fork q4 4 (fun h =>
       2) fun h => Tropic.Op.sub q4 2 (Scale.v z.G))) }) 2 (Scale.v z.G) 11 rfl rfl
     have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v z.G)) (Tropic.fork q4 3 (fun h => Input.vol z a.val) (Tropic.fork q4 4 (fun h =>
       2) fun h => Tropic.Op.sub q4 2 (Scale.v z.G))) }) 5 (Tropic.Op.sub q4 2 (Scale.v z.G)) 11 rfl rfl
     have q16 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v z.G))) (Tropic.Op.leSub q4 2 (Scale.v z.G)) (Scale.two_le z.G)
     have q19 := fun (q12 : ¬Tropic.Promo q4 true q5 (Scale.v z.G)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q12) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 q16) :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v z.G)) (Tropic.fork q4 3
                                                                          (fun h => Input.vol z a.val) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v z.G))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q10
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                          (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q20 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19)
     let q21 := Tropic.Step.two q4
     have q26 := fun (q24 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
     have q28 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v z.G)) (Tropic.fork q4 3 (fun h => Input.vol z a.val) (Tropic.fork q4 4 (fun h =>
       2) fun h => Tropic.Op.sub q4 2 (Scale.v z.G))) }) (Scale.v r.scale) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q11
     have q36 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v z.G)) (Tropic.fork q4 3 (fun h => Input.vol z a.val) (Tropic.fork q4 4 (fun h =>
       2) fun h => Tropic.Op.sub q4 2 (Scale.v z.G))) }) 3 (Input.vol z a.val) 11 rfl rfl
     have q38 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v z.G)) (Tropic.fork q4 3 (fun h => Input.vol z a.val) (Tropic.fork q4 4 (fun h => 2)
       fun h => Tropic.Op.sub q4 2 (Scale.v z.G))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
     have q40 := fun (q1 : ¬Scale.Mod r.scale (Input.vol z a.val)) => have q6 := (Tropic.Step.cmp_z q4 (Scale.v r.scale) (Input.vol z a.val) q5 q1 :); have q7 := (Tropic.Step.cmp_link q4 (Scale.v z.G) (Input.vol z a.val) q5 q2 q6 :);
       have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ q10 (@le z r) (Tropic.Step.cmp_link _ q21 _ _ q20 q7) (Tropic.Mag.rootMark q4 (Scale.v r.scale)) :); have q32 := (fun
       (q23 : Tropic.Cmp q4 q21 q8 q5) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q8 11 rfl rfl) _ _ q10 q23 q26 (Tropic.Mag.twoMark q4 (Scale.v r.scale)) :); have q29 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro q4 _ 0 q8 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q27) (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q10 q2 q6 q29 :);
       have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q1 q7 _ q30 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Mag.weak _ _ _ q21 _ _
       (@Tropic.spot_intro q4 _ 0 q8 11 rfl rfl) _ _ q14 (Tropic.Step.cost_ub _ _ q32) q26 (Tropic.Mag.twoMark q4 (Scale.v r.scale)) :); have q34 := (Tropic.Mag.plus _ _ _ _ q22 _ q33 :); have q35 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q34) (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ q10 q2 q6 q35 :);
       have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q36 q1 q7 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
     exact Classical.byContradiction q40)⟩

theorem legal_up : Legal r.up := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Input.Reg z), Plot x → Plot fun i => up r (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun J a ha => (?_ : Plot fun i => up r (a i))
  exact ha

theorem fine_up {a} {x : z.Ore a} (h : z.Fine x) : r.high.Fine (a := r.up a) x := by
  change r.scale.Mod (z.countOre x)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Tropic.Step.one q3
   let q7 := Tropic.Step.cost q3 (Scale.v z.G)
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v z.G)) (Tropic.fork q3 3 (fun h => Input.countOre z x) (Tropic.fork q3 4 (fun h => 2)
     fun h => Tropic.Op.sub q3 2 (Scale.v z.G))) }) 1 q4 11 rfl rfl
   have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
   have q12 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
     (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v z.G)) (Tropic.fork q3 3 (fun h => Input.countOre z x) (Tropic.fork q3 4 (fun h => 2)
     fun h => Tropic.Op.sub q3 2 (Scale.v z.G))) }) 2 (Scale.v z.G) 11 rfl rfl
   have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v z.G)) (Tropic.fork q3 3 (fun h => Input.countOre z x) (Tropic.fork q3 4 (fun h => 2)
     fun h => Tropic.Op.sub q3 2 (Scale.v z.G))) }) 5 (Tropic.Op.sub q3 2 (Scale.v z.G)) 11 rfl rfl
   have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v z.G))) (Tropic.Op.leSub q3 2 (Scale.v z.G)) (Scale.two_le z.G)
   have q18 := fun (q11 : ¬Tropic.Promo q3 true q4 (Scale.v z.G)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q11) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q15) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v z.G)) (Tropic.fork q3 3
                                                                        (fun h => Input.countOre z x) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v z.G))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) q9
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                        (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
   have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
   let q20 := Tropic.Step.two q3
   have q25 := fun (q23 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
   have q27 := Tropic.Mag.ofUnit q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v z.G)) (Tropic.fork q3 3 (fun h => Input.countOre z x) (Tropic.fork q3 4 (fun h => 2)
     fun h => Tropic.Op.sub q3 2 (Scale.v z.G))) }) (Scale.v r.scale) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10
   have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v z.G)) (Tropic.fork q3 3 (fun h => Input.countOre z x) (Tropic.fork q3 4 (fun h => 2)
     fun h => Tropic.Op.sub q3 2 (Scale.v z.G))) }) 3 (Input.countOre z x) 11 rfl rfl
   have q36 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v z.G)) (Tropic.fork q3 3 (fun h => Input.countOre z x) (Tropic.fork q3 4 (fun h => 2)
     fun h => Tropic.Op.sub q3 2 (Scale.v z.G))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
   have q38 := fun (q1 : ¬Scale.Mod r.scale (Input.countOre z x)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v r.scale) (Input.countOre z x) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.v z.G) (Input.countOre z x) q4 h q5 :);
     have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ q9 (@le z r) (Tropic.Step.cmp_link _ q20 _ _ q19 q6) (Tropic.Mag.rootMark q3 (Scale.v r.scale)) :); have q31 := (fun
     (q22 : Tropic.Cmp q3 q20 q7 q4) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q9 q22 q25 (Tropic.Mag.twoMark q3 (Scale.v r.scale)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q26) (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q9 h q5 q28 :);
     have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q1 q6 _ q29 (@Tropic.checked q3 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _
     (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q13 (Tropic.Step.cost_ub _ _ q31) q25 (Tropic.Mag.twoMark q3 (Scale.v r.scale)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q21 _ q32 :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q33) (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q35 q1 q6 _
     (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q9 h q5 q34) q36 :); (Tropic.Mag.finish _ _ q37 :)
   exact Classical.byContradiction q38)

variable {I : NSA.Obj.{0}}

abbrev upFamily (a : I → z.Reg) := fun i => r.up (a i)

/-- Collapse upstairs wire pi onto the downstairs shape. -/
def fold (a : I → z.Reg) :
    r.high.Map (r.high.many (r.upFamily a)) (r.up (z.many a)) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Input.want (Shape.Hom (delta% (delta% ρ.1).2)
    (delta% ρ.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
    (delta% ρ.2).g) (Input.shapes (high r)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (Input.many (high r) (upFamily r a)).1)) (delta% (Input.many z a).1)) (Input.Map (high r)
    (Input.many (high r) (upFamily r a)) (up r (Input.many z a))) ((by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage
         (Input.many z a).val q5) => have q18 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage (Input.many (high r) (upFamily r a)).val q8) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _
         (fun ρ => Shape ρ.2.g) (Input.shapes (high r)) _ ((Input.many (high r) (upFamily r a)).val) _ q8 q10 q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q5
         (q7.run i)) q11 (@Rep.reidx _ _ _ _ q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
         (Rep.reidx q3 q4) q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (high r)) _ ((Input.many (high r) (upFamily r a)).val) _ q8 q13 q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.1.2.g) (Input.shapes (high r)) _ ((up r (Input.many z a)).val) _ (fun i => q5 (q7.run i)) q14 (Rep.reidx q6 q7) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q15 :);
         have q17 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape
         (Frame.toPalette ρ.1.2).g) => Input.want (Shape.Hom (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2 ρ.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.2).g)) (Shape.Sig
         (g := (Frame.toPalette ρ.1.1.2).g) ρ.2) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z)
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes (high r)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Input.many (high r) (upFamily r a)).val)
         (Input.many z a).val) (Input.Map (high r) (Input.many (high r) (upFamily r a)) (up r (Input.many z a))) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q8 i⟩, q5 (q7.run i)⟩) q12 q16 :); (Transfer.doneBase q7.stage _ q17 :) :);
         (Transfer.discharge _ _ (Input.shapes (high r)) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q18 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q22 :)
       exact Transfer.doneClose _ _ q24)) : @Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => @Input.want (Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) _ (@LinearMap (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _)) (delta% ρ.2).Sig (delta% ρ.2).Sig _ _ _ _) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes (high r)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (Input.many (high r) (upFamily r a)).1)) (delta% (Input.many z a).1)) (Input.Map (high r) (Input.many (high r) (upFamily r a)) (up r (Input.many z a))))

def spread (a : I → z.Reg) :
    r.high.Map (r.up (z.many a)) (r.high.many (r.upFamily a)) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Input.want (Shape.Hom (delta% (delta% ρ.1).2)
    (delta% ρ.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes (high r)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
    (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (Input.many z a).1)) (delta% (Input.many (high r) (upFamily r a)).1)) (Input.Map (high r) (up r
    (Input.many z a)) (Input.many (high r) (upFamily r a))) ((by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage
         (Input.many z a).val q5) => have q18 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage (Input.many (high r) (upFamily r a)).val q8) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _
         (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ _ q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes (high r)) _
         ((Input.many (high r) (upFamily r a)).val) _ q8 q11 q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
         (Rep.reidx q3 q4) q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (high r)) _ ((up r (Input.many z a)).val) _ (fun i => q5 (q7.run i)) q13 (@Rep.reidx _ _ _ _ q5 q6 q7) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes (high r)) _ ((Input.many (high r) (upFamily r a)).val) _ q8 q14 q9 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Shape.Hom ρ.1.2 ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
         (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Input.want (Shape.Hom (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2 ρ.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.2).g) (RingHom.id (Grid.𝕜
         (Frame.toPalette ρ.1.1.2).g)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
         Shape ρ.1.2.g) (Input.shapes (high r)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
         (Input.many z a).val) (Input.many (high r) (upFamily r a)).val) (Input.Map (high r) (up r (Input.many z a)) (Input.many (high r) (upFamily r a))) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q16 :);
         (Transfer.doneBase q7.stage _ q17 :) :); (Transfer.discharge _ _ (Input.shapes (high r)) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q18 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q22 :)
       exact Transfer.doneClose _ _ q24)) : @Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => @Input.want (Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) _ (@LinearMap (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _)) (delta% (delta% ρ.1).2).Sig (delta% (delta% ρ.1).2).Sig _ _ _ _) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes (high r)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (Input.many z a).1)) (delta% (Input.many (high r) (upFamily r a)).1)) (Input.Map (high r) (up r (Input.many z a)) (Input.many (high r) (upFamily r a))))

instance [h : z.G.Small I] : r.high.G.Small I := h.mono r.le

theorem legal_fold :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @fold _ r I) := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => Transfer.Prog.plot_read
                                                                       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun ρ => Input.want (Shape.Hom ρ.1.2 ρ.2) LinearMap.id)
                                                                       (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
      (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.app (Plot.app (Input.legal_many (high r) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
      (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (plot_proof fun i => instSmallGHigh r)) (plot_fun fun J_3 r_4 x_3 a => Plot.app (legal_up r J_3) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
      (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))) ‹Plot x_3›))))) (plot_val (Plot.app (Plot.app (Plot.app (Input.legal_many z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
      (legal_ieval_const r_3 J_2) (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_3 i))) ‹Plot x_2›)))
theorem legal_spread :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @spread _ r I) := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => Transfer.Prog.plot_read
                                                                         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun ρ => Input.want (Shape.Hom ρ.1.2 ρ.2) LinearMap.id)
                                                                         (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ =>
      Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app (Plot.app (Plot.app (Input.legal_many z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
      (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_3 i))) ‹Plot x_2›))) (plot_val (Plot.app (Plot.app (Plot.app (Input.legal_many (high r) J_2) (Plot.app
      (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (plot_proof fun i => instSmallGHigh r)) (plot_fun fun J_3 r_4 x_3 a => Plot.app (legal_up r J_3) (Plot.app
      (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))) ‹Plot x_3›)))))

variable [z.G.Small I]

theorem many_val {a : I → z.Reg} (ha : Legal a) :
    (r.high.many (r.upFamily a)).val = (z.many a).val := by
  rw [r.high.many_base _ (by unfold upFamily; exact fun I_1 => plot_fun fun J r_1 x a_1 => Plot.app (legal_up r J) (Plot.app (ha J) ‹Plot x›)), z.many_base _ ha]
  rfl

abbrev upMap {a b : z.Reg} (f : z.Map a b) : r.high.Map (r.up a) (r.up b) := f

theorem legal_upMap : Legal (@upMap z r) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => ‹Plot x_2›

theorem fold_spread {a : I → z.Reg} (ha : Legal a) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.fold a) (r.spread a) = Knobs.id _ := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g), capture_1 = capture_2 → Eq (α := Shape.Hom capture_2 capture_2) (Input.want (Shape.Hom capture_1 capture_2) (B := LinearMap (R := Grid.𝕜 capture.g) (RingHom.id
     (Grid.𝕜 capture.g)) capture_2.Sig capture_2.Sig) LinearMap.id ∘ₗ Input.want (Shape.Hom capture_2 capture_1) (B := LinearMap (R := Grid.𝕜 capture.g) (RingHom.id
     (Grid.𝕜 capture.g)) capture_2.Sig capture_2.Sig) LinearMap.id) LinearMap.id from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q7 := Input.shapes (high r)
      let q8 := Input.many (high r) (upFamily r a)
      let q14 := up r (Input.many z a)
      have q15 := @Input.knobs._proof_3 (high r) q14 q8 q14 (fold r a) (spread r a)
      let q36 := Input.Map (high r) q8 q14
      have q44 := fun (q20 : ShelfModel.Stage) => have q42 := (fun (q21 : ShelfModel.Sample → Frame) (q22 : Rep q20 z.f q21) => have q40 := (fun (q23 : Reidx q20) (q24 : (i : ShelfModel.Sample) → Shape (q21 (q23.run i)).g)
        (q25 : Rep q23.stage (Input.many z a).val q24) => have q38 := (fun (q26 : Reidx q23.stage) (q27 : (i : ShelfModel.Sample) → Shape (q21 (q23.run (q26.run i))).g) (q28 : Rep q26.stage q8.val q27) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q21 (q23.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q22 q23) q26) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ q27 q29 q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q24
        (q26.run i)) q30 (@Rep.reidx _ _ _ _ q24 q25 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q21 (q23.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
        (Rep.reidx q22 q23) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ q27 q32 q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q14.val _ (fun i => q24
        (q26.run i)) q33 (Rep.reidx q25 q26) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q34 :); have q37 := (@Transfer.Prog.fits q26.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Input.want
        (Shape.Hom (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2 ρ.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.2).g)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.2) (Shape.Sig
        (g := (Frame.toPalette ρ.1.1.2).g) ρ.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q8.val) (Input.many z a).val) q36 (fun i => ⟨⟨⟨PUnit.unit, q21 (q23.run (q26.run i))⟩, q27 i⟩, q24 (q26.run i)⟩) q31 q35 :);
        (Transfer.doneBase q26.stage _ q37 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q20 _ _ z.f q21 q22 q23))) q38 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ z.f _ q21
        (@Transfer.Prog.models_empty q20) q22)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Frame) q42 :)
      let q66 := Input.Map (high r) q14 q8
      have q74 := fun (q50 : ShelfModel.Stage) => have q72 := (fun (q51 : ShelfModel.Sample → Frame) (q52 : Rep q50 z.f q51) => have q70 := (fun (q53 : Reidx q50) (q54 : (i : ShelfModel.Sample) → Shape (q51 (q53.run i)).g)
        (q55 : Rep q53.stage (Input.many z a).val q54) => have q68 := (fun (q56 : Reidx q53.stage) (q57 : (i : ShelfModel.Sample) → Shape (q51 (q53.run (q56.run i))).g) (q58 : Rep q56.stage q8.val q57) =>
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q51 (q53.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q52 q53) q56) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q54 (q56.run i)) q59 (@Rep.reidx _ _ _ _ q54 q55 q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q7 _ q8.val _ q57 q60 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q51 (q53.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx
        (Rep.reidx q52 q53) q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q14.val _ (fun i => q54 (q56.run i)) q62 (@Rep.reidx _ _ _ _ q54 q55 q56) :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q7 _ q8.val _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q64 :); have q67 := (@Transfer.Prog.fits q56.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Input.want
        (Shape.Hom (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2 ρ.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.2).g)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2) (Shape.Sig
        (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
        (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Input.many z a).val) q8.val) q66 (fun i => ⟨⟨⟨PUnit.unit, q51 (q53.run (q56.run i))⟩, q54 (q56.run i)⟩, q57 i⟩) q61 q65 :);
        (Transfer.doneBase q56.stage _ q67 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q50 _ _ z.f q51 q52 q53))) q68 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q50 _ _ _ _ (@Transfer.Prog.models_push q50 (PUnit.{1}) _ _ _ z.f _ q51
        (@Transfer.Prog.models_empty q50) q52)) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 2) Frame) q72 :)
      have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q87 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage q8.val q5) => have q85 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q9.run i))).g) (q11 : Rep q9.stage (Input.many z a).val q10) => have q83 := (fun (q12 : Reidx q9.stage)
        (q13 : ∀ (i : ShelfModel.Sample), q5 (q9.run (q12.run i)) = q10 (q12.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q2 (q4.run (q9.run (q12.run i))))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q14.val _ (fun i => q10 (q12.run i)) q16
        (@Rep.reidx _ _ _ _ q10 q11 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q8.val _ (fun i => q5 (q9.run (q12.run i))) q17 (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ q5 q6 q9) q12) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ q14.val _ (fun i => q10 (q12.run i)) q18 (@Rep.reidx _ _ _ _ q10 q11 q12) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q12) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ (fun i => q5
        (q9.run (q12.run i))) q45 (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ q5 q6 q9) q12) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q10 (q12.run i)) q46
        (Rep.reidx q11 q12) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q47 :); have q49 := (@Transfer.Prog.models_push q12.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q36 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty (high r).f) q14.val) q8.val) q14.val) (fold r a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q9.run (q12.run i)))⟩, q10 (q12.run i)⟩, q5 (q9.run (q12.run i))⟩, q10 (q12.run i)⟩) (fun
        (i : ShelfModel.Sample) => Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q5 (q9.run (q12.run i))) (q10 (q12.run i))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2
        (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)))) LinearMap.id) q19 q48 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q45 (Rep.reidx q11 q12)) (@Rep.reidx _ q7 _ _ _
        (@Rep.reidx _ q7 _ _ q5 q6 q9) q12)) :); have q76 := (@Transfer.Prog.models_push q12.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q66 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q36 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (high r).f) q14.val) q8.val) q14.val) (fold r a)) (spread r a) (fun (i : ShelfModel.Sample) =>
        Sigma.mk (β := fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Shape (Frame.toPalette ρ.1.1.2).g) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ρ.2)
        (Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Shape (Frame.toPalette ρ.1.1.2).g) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
        (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q4.run (q9.run
        (q12.run i))))) (q10 (q12.run i))) (q5 (q9.run (q12.run i)))) (q10 (q12.run i))) (Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q5 (q9.run (q12.run i))) (q10 (q12.run i))) (B := LinearMap (R := Grid.𝕜 (q2
        (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10
        (q12.run i)))) LinearMap.id)) (fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)) (q5 (q9.run (q12.run i)))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run
        (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10
        (q12.run i)))) LinearMap.id) q49 q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 (high r) q14) _ q17 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q76 :); have q79 := (@Transfer.tr_eq
        ((q12.stage : ShelfModel.Stage) :) (((Input.Map (high r) q14 q14) : Obj) :) (((fun i => Shape.Hom (q10 (q12.run i)) (q10 (q12.run i))) : (ShelfModel.Sample → Type)) :) (((Knobs.Arr.comp (fold r a) (spread r a)) : ((Input.knobs
        (high r)).Arr q14 q14)) :) (((@Knobs.id (Input.knobs (high r)) q14) : ((Input.knobs (high r)).Arr q14 q14)) :) (((fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q5 (q9.run
        (q12.run i))) (q10 (q12.run i))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)))
        (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)))) LinearMap.id ∘ₗ Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)) (q5 (q9.run (q12.run i)))) (B := LinearMap (R := Grid.𝕜
        (q2 (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10
        (q12.run i)))) LinearMap.id) : ((i : ShelfModel.Sample) → (q10 (q12.run i)).Sig →ₗ[Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g] (q10 (q12.run i)).Sig)) :) (((fun i => LinearMap.id) : ((i : ShelfModel.Sample) → (q10
        (q12.run i)).Sig →ₗ[Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g] (q10 (q12.run i)).Sig)) :) q78 q77 :); have q81 := (fun (q80 : ShelfModel.Sample) => q0 _ _ _ (q13 q80) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q79 q81) :) :); (Transfer.dischargeProof _ _ _ (@many_val _ r _ qi1 _ ha) _ (@Transfer.tr_eq _ q7 _ _ _ _ q10 (@Rep.reidx _ q7 _ _ q5 q6 q9) q11) q83 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q85 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q89 :)
      exact Transfer.doneClose _ _ q91); intro capture capture capture e)
  cases e; simp

theorem spread_fold {a : I → z.Reg} (ha : Legal a) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.spread a) (r.fold a) = Knobs.id _ := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g), capture_1 = capture_2 → Eq (α := Shape.Hom capture_1 capture_1) (Input.want (Shape.Hom capture_2 capture_1) (B := LinearMap (R := Grid.𝕜 capture.g) (RingHom.id
     (Grid.𝕜 capture.g)) capture_2.Sig capture_2.Sig) LinearMap.id ∘ₗ Input.want (Shape.Hom capture_1 capture_2) (B := LinearMap (R := Grid.𝕜 capture.g) (RingHom.id
     (Grid.𝕜 capture.g)) capture_2.Sig capture_2.Sig) LinearMap.id) LinearMap.id from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q7 := Input.shapes (high r)
      let q8 := Input.many (high r) (upFamily r a)
      have q14 := @Input.knobs._proof_3 (high r) q8 (up r (Input.many z a)) q8 (spread r a) (fold r a)
      let q35 := Input.Map (high r) (up r (Input.many z a)) q8
      have q43 := fun (q19 : ShelfModel.Stage) => have q41 := (fun (q20 : ShelfModel.Sample → Frame) (q21 : Rep q19 z.f q20) => have q39 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → Shape (q20 (q22.run i)).g)
        (q24 : Rep q22.stage (Input.many z a).val q23) => have q37 := (fun (q25 : Reidx q22.stage) (q26 : (i : ShelfModel.Sample) → Shape (q20 (q22.run (q25.run i))).g) (q27 : Rep q25.stage q8.val q26) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q20 (q22.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q21 q22) q25) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q23 (q25.run i)) q28 (@Rep.reidx _ _ _ _ q23 q24 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q7 _ q8.val _ q26 q29 q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q20 (q22.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
        (Rep.reidx q21 q22) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((up r (Input.many z a)).val) _ (fun i => q23 (q25.run i)) q31 (@Rep.reidx _ _ _ _ q23 q24 q25) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q8.val _ q26 q32 q27 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q33 :); have q36 := (@Transfer.Prog.fits q25.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Input.want
        (Shape.Hom (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2 ρ.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.2).g)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2) (Shape.Sig
        (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
        (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Input.many z a).val) q8.val) q35 (fun i => ⟨⟨⟨PUnit.unit, q20 (q22.run (q25.run i))⟩, q23 (q25.run i)⟩, q26 i⟩) q30 q34 :);
        (Transfer.doneBase q25.stage _ q36 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q19 _ _ z.f q20 q21 q22))) q37 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ _ _ z.f _ q20
        (@Transfer.Prog.models_empty q19) q21)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Frame) q41 :)
      let q62 := Input.Map (high r) q8 (up r (Input.many z a))
      have q70 := fun (q46 : ShelfModel.Stage) => have q68 := (fun (q47 : ShelfModel.Sample → Frame) (q48 : Rep q46 z.f q47) => have q66 := (fun (q49 : Reidx q46) (q50 : (i : ShelfModel.Sample) → Shape (q47 (q49.run i)).g)
        (q51 : Rep q49.stage (Input.many z a).val q50) => have q64 := (fun (q52 : Reidx q49.stage) (q53 : (i : ShelfModel.Sample) → Shape (q47 (q49.run (q52.run i))).g) (q54 : Rep q52.stage q8.val q53) =>
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q47 (q49.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q48 q49) q52) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ q53 q55 q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q50
        (q52.run i)) q56 (@Rep.reidx _ _ _ _ q50 q51 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q47 (q49.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx
        (Rep.reidx q48 q49) q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ q53 q58 q54 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ ((up r (Input.many z a)).val) _
        (fun i => q50 (q52.run i)) q59 (Rep.reidx q51 q52) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q60 :); have q63 := (@Transfer.Prog.fits q52.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Input.want
        (Shape.Hom (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2 ρ.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.2).g)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.2) (Shape.Sig
        (g := (Frame.toPalette ρ.1.1.2).g) ρ.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q8.val) (Input.many z a).val) q62 (fun i => ⟨⟨⟨PUnit.unit, q47 (q49.run (q52.run i))⟩, q53 i⟩, q50 (q52.run i)⟩) q57 q61 :);
        (Transfer.doneBase q52.stage _ q63 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q46 _ _ z.f q47 q48 q49))) q64 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q46 _ _ _ _ (@Transfer.Prog.models_push q46 (PUnit.{1}) _ _ _ z.f _ q47
        (@Transfer.Prog.models_empty q46) q48)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 2) Frame) q68 :)
      have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q86 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage q8.val q5) => have q84 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q9.run i))).g) (q11 : Rep q9.stage (Input.many z a).val q10) => have q82 := (fun (q12 : Reidx q9.stage)
        (q13 : ∀ (i : ShelfModel.Sample), q5 (q9.run (q12.run i)) = q10 (q12.run i)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q2 (q4.run (q9.run (q12.run i))))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ (fun i => q5 (q9.run (q12.run i))) q15 (@Rep.reidx _ q7 _ _ _
        (@Rep.reidx _ q7 _ _ q5 q6 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ ((up r (Input.many z a)).val) _ (fun i => q10 (q12.run i)) q16 (@Rep.reidx _ _ _ _ q10 q11 q12) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ q8.val _ (fun i => q5 (q9.run (q12.run i))) q17 (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ q5 q6 q9) q12) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q9) q12)) (@Rep.reidx _ _ _ _ q10 q11 q12)) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ q5 q6 q9) q12)) :); have q45 := (@Transfer.Prog.models_push q12.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q35 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty (high r).f) q8.val) (up r (Input.many z a)).val) q8.val) (spread r a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q9.run (q12.run i)))⟩, q5 (q9.run (q12.run i))⟩, q10 (q12.run i)⟩, q5 (q9.run
        (q12.run i))⟩) (fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)) (q5 (q9.run (q12.run i)))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)
        (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10
        (q12.run i)))) LinearMap.id) q18 q44 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q9) q12) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ (fun i => q5 (q9.run (q12.run i))) q71 (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ q5 q6 q9) q12) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ ((Input.many z a).val) _ (fun i => q10 (q12.run i)) q72 (Rep.reidx q11 q12) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q70) _ q73 :); have q75 := (@Transfer.Prog.models_push q12.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q62 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q35 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (high r).f) q8.val) (up r (Input.many z a)).val) q8.val) (spread r a)) (fold r a) (fun
        (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Shape (Frame.toPalette ρ.1.1.2).g) => Shape.Hom
        (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ρ.2) (Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Shape (Frame.toPalette ρ.1.1.2).g) (Sigma.mk
        (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun
        (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q4.run (q9.run (q12.run i))))) (q5 (q9.run (q12.run i)))) (q10 (q12.run i))) (q5 (q9.run (q12.run i)))) (Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))
        (q5 (q9.run (q12.run i)))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)))
        (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)))) LinearMap.id)) (fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q5 (q9.run (q12.run i))) (q10 (q12.run i)))
        (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig (g := (q2 (q4.run
        (q9.run (q12.run i)))).g) (q10 (q12.run i)))) LinearMap.id) q45 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 (high r) q8) _ q16 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q75 :);
        have q78 := (@Transfer.tr_eq ((q12.stage : ShelfModel.Stage) :) (((Input.Map (high r) q8 q8) : Obj) :) (((fun i => Shape.Hom (q5 (q9.run (q12.run i))) (q5 (q9.run (q12.run i)))) : (ShelfModel.Sample → Type)) :) (((Knobs.Arr.comp
        (spread r a) (fold r a)) : ((Input.knobs (high r)).Arr q8 q8)) :) (((@Knobs.id (Input.knobs (high r)) q8) : ((Input.knobs (high r)).Arr q8 q8)) :) (((fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (g := (q2 (q4.run (q9.run
        (q12.run i)))).g) (q10 (q12.run i)) (q5 (q9.run (q12.run i)))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run
        (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)))) LinearMap.id ∘ₗ Input.want (Shape.Hom (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q5 (q9.run (q12.run i))) (q10
        (q12.run i))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g)) (Shape.Sig (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i))) (Shape.Sig
        (g := (q2 (q4.run (q9.run (q12.run i)))).g) (q10 (q12.run i)))) LinearMap.id) : ((i : ShelfModel.Sample) → (q5 (q9.run (q12.run i))).Sig →ₗ[Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g] (q5 (q9.run (q12.run i))).Sig)) :) (((fun i =>
        LinearMap.id) : ((i : ShelfModel.Sample) → (q5 (q9.run (q12.run i))).Sig →ₗ[Grid.𝕜 (q2 (q4.run (q9.run (q12.run i)))).g] (q5 (q9.run (q12.run i))).Sig)) :) q77 q76 :); have q80 := (fun (q79 : ShelfModel.Sample) => q0 _ _ _
        (q13 q79) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q78 q80) :) :); (Transfer.dischargeProof _ _ _ (@many_val _ r _ qi1 _ ha) _ (@Transfer.tr_eq _ q7 _ _ _ _ q10 (@Rep.reidx _ q7 _ _ q5 q6 q9) q11) q82 :) :);
        (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q84 :) :);
        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q86 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q88 :)
      exact Transfer.doneClose _ _ q90); intro capture capture capture e)
  cases e; simp

theorem eval_fold {a : I → z.Reg} (i : I) (ha : Legal a) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.upMap (z.eval a i)) (r.fold a) =
    @Knobs.eval r.high.knobs I (r.upFamily a) i := by
  obtain ⟨a,h,rfl⟩ := z.unpack ha
  (suffices q0 : ∀ (capture : Frame), ∀ (x12 : Shape capture.g), ∀ (x13 : Shape capture.g), (x12 = x13) → ∀ {x15 : Type}, ∀ (x16 : x15 → Shape capture.g), ∀ (x17 : x15), @Eq (Shape.Hom x12 (x16 x17)) (@LinearMap.comp (Grid.𝕜 capture.g)
     (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) x12.Sig x13.Sig ((x16 x17).Sig) _ _ _ _ _ _ x12.mod x13.mod ((x16 x17).mod) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (@Input.knobs._proof_2
     (@Sigma.mk ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (@Sigma.mk
     ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x16 x17⟩) (@Input.want (Shape.Hom x13 (x16 x17)) _ (@LinearMap
     (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) _ _ (@RingHom.id (Grid.𝕜 capture.g) (@Semiring.toNonAssocSemiring (Grid.𝕜 capture.g) _)) ((i : x15) → ((fun i => x16 i) i).Sig) (((fun i => x16 i) x17).Sig) (@Pi.addCommMonoid x15 (fun j =>
     ((fun i => x16 i) j).Sig) (fun i => ((fun i => x16 i) i).add.toAddCommMonoid)) _ (@Pi.module x15 (fun j => ((fun i => x16 i) j).Sig) (Grid.𝕜 capture.g) Pi.semiring (fun i => ((fun i => x16 i) i).add.toAddCommMonoid) (fun i =>
     ((fun i => x16 i) i).mod)) _) (LinearMap.proj x17))) (@Input.want (Shape.Hom x12 x13) _ (@LinearMap (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) _ _ (@RingHom.id (Grid.𝕜 capture.g) (@Semiring.toNonAssocSemiring
     (Grid.𝕜 capture.g) _)) x13.Sig x13.Sig _ _ _ _) LinearMap.id))) (@Input.want (Shape.Hom x13 (x16 x17)) _ (@LinearMap (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) _ _ (@RingHom.id (Grid.𝕜 capture.g) (@Semiring.toNonAssocSemiring
     (Grid.𝕜 capture.g) _)) ((i : x15) → ((fun i => x16 i) i).Sig) (((fun i => x16 i) x17).Sig) (@Pi.addCommMonoid x15 (fun j => ((fun i => x16 i) j).Sig) (fun i => ((fun i => x16 i) i).add.toAddCommMonoid)) _ (@Pi.module x15 (fun j =>
     ((fun i => x16 i) j).Sig) (Grid.𝕜 capture.g) Pi.semiring (fun i => ((fun i => x16 i) i).add.toAddCommMonoid) (fun i => ((fun i => x16 i) i).mod)) _) (LinearMap.proj x17)) (@Input.want (Shape.Hom x12 x13) _ (@LinearMap
     (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) _ _ (@RingHom.id (Grid.𝕜 capture.g) (@Semiring.toNonAssocSemiring (Grid.𝕜 capture.g) _)) x13.Sig x13.Sig _ _ _ _) LinearMap.id)) (@Input.want (Shape.Hom x12 (x16 x17)) _ (@LinearMap
     (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) _ _ (@RingHom.id (Grid.𝕜 capture.g) (@Semiring.toNonAssocSemiring (Grid.𝕜 capture.g) _)) ((i : x15) → ((fun i => x16 i) i).Sig) (((fun i => x16 i) x17).Sig) (@Pi.addCommMonoid x15 (fun j =>
     ((fun i => x16 i) j).Sig) (fun i => ((fun i => x16 i) i).add.toAddCommMonoid)) _ (@Pi.module x15 (fun j => ((fun i => x16 i) j).Sig) (Grid.𝕜 capture.g) Pi.semiring (fun i => ((fun i => x16 i) i).add.toAddCommMonoid) (fun i =>
     ((fun i => x16 i) i).mod)) _) (LinearMap.proj x17)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q7 := Input.shapes (high r)
      let q8 := Input.reg z a h
      let q9 := upFamily r q8
      let q13 := Input.shapes z
      let q26 := Arr I q13
      let q30 := up r (Input.many z q8)
      let q31 := upMap r (Input.eval z q8 i)
      let q32 := fold r q8
      have q33 := @Input.knobs._proof_3 (high r) (Input.many (high r) q9) q30 (up r (Input.reg z a h i)) q31 q32
      let q83 := Input.Map (high r) (Input.many (high r) q9) q30
      have q91 := fun (q67 : ShelfModel.Stage) => have q89 := (fun (q68 : ShelfModel.Sample → Frame) (q69 : Rep q67 z.f q68) => have q87 := (fun (q70 : Reidx q67) (q71 : (i : ShelfModel.Sample) → Shape (q68 (q70.run i)).g)
        (q72 : Rep q70.stage (Input.many z q8).val q71) => have q85 := (fun (q73 : Reidx q70.stage) (q74 : (i : ShelfModel.Sample) → Shape (q68 (q70.run (q73.run i))).g) (q75 : Rep q73.stage (Input.many (high r) q9).val q74) =>
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q68 (q70.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q69 q70) q73) :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((Input.many (high r) q9).val) _ q74 q76 q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ ((Input.many z q8).val) _ (fun i => q71
        (q73.run i)) q77 (@Rep.reidx _ q13 _ _ q71 q72 q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((high r).f) _ (fun i => q68 (q70.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx
        (Rep.reidx q69 q70) q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((Input.many (high r) q9).val) _ q74 q79 q75 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q30.val _
        (fun i => q71 (q73.run i)) q80 (Rep.reidx q72 q73) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q81 :); have q84 := (@Transfer.Prog.fits q73.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Input.want
        (Shape.Hom (g := (Frame.toPalette ρ.1.1.2).g) ρ.1.2 ρ.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.2).g)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.2).g) ρ.2) (Shape.Sig
        (g := (Frame.toPalette ρ.1.1.2).g) ρ.2)) LinearMap.id) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Input.many (high r) q9).val) (Input.many z q8).val) q83 (fun i => ⟨⟨⟨PUnit.unit, q68 (q70.run (q73.run i))⟩, q74 i⟩, q71
        (q73.run i)⟩) q78 q82 :); (Transfer.doneBase q73.stage _ q84 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q67 _ _ z.f q68 q69 q70))) q85 :) :); (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType q67 _ _ _ _ (@Transfer.Prog.models_push q67 (PUnit.{1}) _ _ _ z.f _ q68
        (@Transfer.Prog.models_empty q67) q69)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 2) Frame) q89 :)
      have q122 := fun (q1 : ShelfModel.Stage) => have q120 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q118 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage
        (Input.many (high r) q9).val q5) => have q116 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q10.run i))).g) (q12 : Rep q10.stage (Input.many z q8).val q11) => have q114 := (fun
        (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q5 (q10.run (q14.run i)) = q11 (q14.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q14.run i))))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q19 :); have q112 := (fun (q16 : ShelfModel.Sample → Type)
        (q17 : Rep q14.stage I q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q16 (@Transfer.Prog.models_empty q14.stage) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Shape (q2 (q4.run (q10.run (q14.run i)))).g) q18 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q111 := (fun (q23 : Reidx q14.stage)
        (q24 : (i : ShelfModel.Sample) → q16 (q23.run i) → Shape (q2 (q4.run (q10.run (q14.run (q23.run i))))).g) (q25 : Rep q23.stage a q24) => have q109 := (fun (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q16 (q23.run
        (q27.run i))) (q29 : Rep q27.stage i q28) => have q34 := (Rep.reidx (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ q5 q6 q10) q14) q23) q27 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ ((high r).f) _ (fun i => q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q14) q23) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((Input.many (high r) q9).val) _ (fun i => q5 (q10.run (q14.run (q23.run (q27.run i))))) q35 q34 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q30.val _ (fun i => q11 (q14.run (q23.run (q27.run i)))) q36 (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q14) q23) q27) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q23.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q17 q23) q27) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q14) q23) q27) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ q13 _ (fun i => Shape (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) q38 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ a _ (fun i => q24 (q27.run i)) q41
        (@Rep.reidx _ q26 _ a q24 q25 q27) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q28 q42 q29 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q13 a i) _ q43 :);
        have q45 := (@Transfer.Prog.models_push q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
        Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (high r).f) (Input.many (high r) q9).val) q30.val) ((up r
        (Input.reg z a h i)).val) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))⟩, q5 (q10.run (q14.run (q23.run (q27.run i))))⟩, q11 (q14.run (q23.run (q27.run i)))⟩) (fun i => q24 (q27.run i)
        (q28 i)) q37 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ ((Input.many z q8).val) _ (fun i => q11 (q14.run (q23.run (q27.run i)))) q39 (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ _
        (@Rep.reidx _ q13 _ _ q11 q12 q14) q23) q27) :); have q47 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Input.many z q8).val) ((Input.reg z a h i).val) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q14.run (q23.run
        (q27.run i)))))⟩, q11 (q14.run (q23.run (q27.run i)))⟩) (fun i => q24 (q27.run i) (q28 i)) q46 q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q23.run (q27.run i))) q47
        (Rep.reidx (Rep.reidx q17 q23) q27) :); have q61 := (fun (q49 : NSA.Obj.El I) (q50 : Reidx q27.stage) (q51 : (i : ShelfModel.Sample) → q16 (q23.run (q27.run (q50.run i)))) (q52 : Rep q50.stage q49 q51) => have q53 := (Rep.reidx
        (Rep.reidx (Rep.reidx q17 q23) q27) q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q23.run (q27.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q14.run (q23.run (q27.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ z.f _
        (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q14) q23) q27) q50) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Shape (q2 (q4.run (q10.run (q14.run (q23.run (q27.run (q50.run i))))))).g) q54 q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ a _ (fun i => q24 (q27.run (q50.run i))) q57 (@Rep.reidx _ q26 _ a _ (@Rep.reidx _ q26 _ a q24 q25 q27) q50) :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q49 _ q51 q58 q52 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q13 a q49) _ q59 :) :); have q62 := (opack_rep _ q13 (fun i => (Input.reg z a h i).val) _ _ (fun i i_1 => q24 (q27.run i) i_1)
        (Rep.reidx (Rep.reidx q17 q23) q27) q40 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) q26 _ (opack fun i => (Input.reg z a h i).val) _ (fun i i_1 => q24 (q27.run i) i_1) q48 q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q28 q63 q29 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.eval._proof_1 z I q8 i) _ q64 :); have q66 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (high r) q30 (up r (Input.reg z a h i))) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (high r).f) (Input.many (high r) q9).val) q30.val) (up r (Input.reg z a h i)).val) q31 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))⟩, q5 (q10.run (q14.run (q23.run (q27.run i))))⟩, q11 (q14.run (q23.run (q27.run i)))⟩, q24 (q27.run i) (q28 i)⟩) (fun (i : ShelfModel.Sample) => Input.want
        (Shape.Hom (q11 (q14.run (q23.run (q27.run i)))) (q24 (q27.run i) (q28 i))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run
        (q27.run i)))))).g)) ((i_1 : q16 (q23.run (q27.run i))) → (q24 (q27.run i) i_1).Sig) (q24 (q27.run i) (q28 i)).Sig) (LinearMap.proj (φ := fun (j : q16 (q23.run (q27.run i))) => (q24 (q27.run i) j).Sig) (q28 i))) q45 q65 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((Input.many (high r) q9).val) _ (fun i => q5 (q10.run (q14.run (q23.run (q27.run i))))) q39 q34 :); have q93 := (Rep.reidx (@Rep.reidx _ q13 _ _ _
        (@Rep.reidx _ q13 _ _ q11 q12 q14) q23) q27 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ ((Input.many z q8).val) _ (fun i => q11 (q14.run (q23.run (q27.run i)))) q92 q93 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ q94 :); have q96 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q83 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (high r) q30 (up r (Input.reg z a h i))) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (high r).f) (Input.many (high r) q9).val) q30.val) (up r (Input.reg z a h i)).val) q31) q32 (fun
        (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Shape (Frame.toPalette ρ.1.1.2).g) => Shape.Hom
        (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ρ.2) (Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Shape (Frame.toPalette ρ.1.1.2).g) (Sigma.mk
        (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun
        (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i))))))) (q5 (q10.run (q14.run (q23.run (q27.run i)))))) (q11 (q14.run (q23.run (q27.run i))))) (q24 (q27.run i) (q28 i))) (Input.want (Shape.Hom
        (q11 (q14.run (q23.run (q27.run i)))) (q24 (q27.run i) (q28 i))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g))
        ((i_1 : q16 (q23.run (q27.run i))) → (q24 (q27.run i) i_1).Sig) (q24 (q27.run i) (q28 i)).Sig) (LinearMap.proj (φ := fun (j : q16 (q23.run (q27.run i))) => (q24 (q27.run i) j).Sig) (q28 i)))) (fun (i : ShelfModel.Sample) =>
        Input.want (Shape.Hom (g := (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (q5 (q10.run (q14.run (q23.run (q27.run i))))) (q11 (q14.run (q23.run (q27.run i))))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q10.run (q14.run
        (q23.run (q27.run i)))))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g)) (Shape.Sig (g := (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (q11 (q14.run (q23.run (q27.run i)))))
        (Shape.Sig (g := (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (q11 (q14.run (q23.run (q27.run i)))))) LinearMap.id) q66 q95 :); have q97 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
        (high r).f) (Input.many (high r) q9).val) ((upFamily r q8 i).val) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))⟩, q5 (q10.run (q14.run (q23.run (q27.run i))))⟩) (fun i => q24 (q27.run i)
        (q28 i)) q36 q44 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q23.run (q27.run i))) q97 (Rep.reidx (Rep.reidx q17 q23) q27) :); have q99 := (opack_rep _ q7 (fun i =>
        (upFamily r q8 i).val) _ _ (fun i i_1 => q24 (q27.run i) i_1) (Rep.reidx (Rep.reidx q17 q23) q27) (@Transfer.Prog.rep_readType _ _ _ _ _ q35) q61 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g)
        (Arr I q7) _ (opack fun i => (upFamily r q8 i).val) _ (fun i i_1 => q24 (q27.run i) i_1) q98 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q28 q100 q29 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Input.eval._proof_1 (high r) I q9 i) _ q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q96 :); have q104 := (@Transfer.tr_eq ((q27.stage : ShelfModel.Stage) :) (((Input.Map (high r) (Input.many (high r) q9) (up r
        (Input.reg z a h i))) : Obj) :) (((fun i => Shape.Hom (q5 (q10.run (q14.run (q23.run (q27.run i))))) (q24 (q27.run i) (q28 i))) : (ShelfModel.Sample → Type)) :) (((Knobs.Arr.comp q31 q32) : ((Input.knobs (high r)).Arr (Input.many
        (high r) q9) (up r (Input.reg z a h i)))) :) (((@Knobs.eval (Input.knobs (high r)) I q9 i) : ((Input.knobs (high r)).Arr (Knobs.pi q9) (upFamily r q8 i))) :) (((fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (q11 (q14.run
        (q23.run (q27.run i)))) (q24 (q27.run i) (q28 i))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g)) ((i_1 : q16
        (q23.run (q27.run i))) → (q24 (q27.run i) i_1).Sig) (q24 (q27.run i) (q28 i)).Sig) (LinearMap.proj (φ := fun (j : q16 (q23.run (q27.run i))) => (q24 (q27.run i) j).Sig) (q28 i)) ∘ₗ Input.want (Shape.Hom (g := (q2 (q4.run (q10.run
        (q14.run (q23.run (q27.run i)))))).g) (q5 (q10.run (q14.run (q23.run (q27.run i))))) (q11 (q14.run (q23.run (q27.run i))))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (RingHom.id (Grid.𝕜
        (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g)) (Shape.Sig (g := (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g) (q11 (q14.run (q23.run (q27.run i))))) (Shape.Sig (g := (q2 (q4.run (q10.run (q14.run (q23.run
        (q27.run i)))))).g) (q11 (q14.run (q23.run (q27.run i)))))) LinearMap.id) : ((i : ShelfModel.Sample) → (q5 (q10.run (q14.run (q23.run (q27.run i))))).Sig →ₗ[Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g] (q24
        (q27.run i) (q28 i)).Sig)) :) (((fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (q5 (q10.run (q14.run (q23.run (q27.run i))))) (q24 (q27.run i) (q28 i))) (B := LinearMap (R := Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run
        (q27.run i)))))).g) (RingHom.id (Grid.𝕜 (q2 (q4.run (q10.run (q14.run (q23.run (q27.run i)))))).g)) ((i_1 : q16 (q23.run (q27.run i))) → (q24 (q27.run i) i_1).Sig) (q24 (q27.run i) (q28 i)).Sig) (LinearMap.proj (φ := fun (j : q16
        (q23.run (q27.run i))) => (q24 (q27.run i) j).Sig) (q28 i))) : ((i : ShelfModel.Sample) → Shape.Hom (q5 (q10.run (q14.run (q23.run (q27.run i))))) (q24 (q27.run i) (q28 i)))) :) q103 q102 :); have q107 := (fun
        (q105 : ShelfModel.Sample) => @q0 _ _ _ (q15 (q23.run (q27.run q105))) (q16 (q23.run (q27.run q105))) (q24 (q27.run q105)) (q28 q105) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q104 q107) :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q17 q23) q109 :) :); (Transfer.discharge _ _ q26 _ _ q22 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q112 :) :); (Transfer.dischargeProof _ _ _
        (@many_val _ r _ qi1 _ ha) _ (@Transfer.tr_eq _ q7 _ _ _ _ q11 (@Rep.reidx _ q7 _ _ q5 q6 q10) q12) q114 :) :); (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q116 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3)) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q120 :)
      exact Transfer.doneClose _ _ q122); rename_i qc0; clear I qc0 eval_fold i a h ha; intro capture capture capture e I a i)
  cases e; simp

end Zoom

/-- Cold zone quotient. -/
structure Chute {z : Input} (r : Zoom z) (m : Mill z) (m' : Mill r.high) where
  drop {a : z.Reg} : m'.C.Zone (r.up a) → m.C.Zone a
  legal_drop : Legal (@drop)
  dim_drop {a} (U : m'.C.Zone (r.up a)) :
    U.dim.val =ₐ[z.G.v] (drop U).dim.val
  ht_drop {a} (U : m'.C.Zone (r.up a)) :
    (m'.ht U).val =ₐ[z.G.v] (m.ht (drop U)).val
  onto {P : Probe} {a : P → z.Reg} (ha : Legal a)
    {V : ∀ i, m.C.Zone (a i)} (h : Legal V) :
    ∃ U : ∀ i, m'.C.Zone (r.up (a i)), Legal U ∧ ∀ i, drop (U i) = V i
  drop_image {a b} (U : m'.C.Zone (r.up a)) (f : z.Map a b) :
    drop (U.image (r.upMap f)) = (drop U).image f
  drop_ker {a b} (U : m'.C.Zone (r.up a)) (f : z.Map a b) :
    drop (U.ker (r.upMap f)) = (drop U).ker f
  drop_prod {a b} (U : m'.C.Zone (r.up a)) (V : m'.C.Zone (r.up b)) :
    @drop (z.pair a b) (U.prod V) = (drop U).prod (drop V)
  drop_ingot {a} {x : z.Ore a} (hx : z.Fine x) :
    drop (m'.ingot (a := r.up a) x) = m.ingot x
  drop_bot {a} : @drop a ⊥ = ⊥
  drop_sup {a} (U V : m'.C.Zone (r.up a)) :
    drop (U ⊔ V) = drop U ⊔ drop V
  drop_inf {a} (U V : m'.C.Zone (r.up a)) :
    drop (U ⊓ V) = drop U ⊓ drop V
  drop_pi {I : NSA.Obj.{0}} [z.G.Small I] {a : I → z.Reg} (ha : Legal a)
    {U : ∀ i, m'.C.Zone (r.up (a i))} (hU : Legal U) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    drop ((Zone.pi U).image (r.fold a)) = Zone.pi (fun i => drop (U i))

