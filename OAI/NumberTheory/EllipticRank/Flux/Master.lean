-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.Shine
public import OAI.NumberTheory.EllipticRank.FQ.Mill
public import OAI.NumberTheory.EllipticRank.Flux.Quote

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open scoped BigOperators

def dust (z : Input) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Inv.Scale.dust (delta% ρ.2).s) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.dust ρ.2.s) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                                  exact Transfer.doneClose _ _ q8))

theorem tiny_dust : z.G.Tiny (dust z) := by
  have : 0 ≤ dust z ∧ dust z ≤ z.M⁻¹ := by
    have h : 1 ≤ z.M := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Input.Gbig z
                            let q5 := Tropic.Step.one q3
                            have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                            have q9 := fun (q7 : Tropic.Good q3 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                            let q11 := Tropic.Op.sub q3 q5 (Input.M z)
                            let q12 := Tropic.Op.sub q3 q4 (Input.M z)
                            let q13 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => q11) (Tropic.fork q3 3 (fun h => Input.M z) fun h => q12)) }
                            have q14 := Tropic.spot_intro q3 q13 3 (Input.M z) 11 rfl rfl
                            have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q13 2 q11 11 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q3 q13 0 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 (Input.M z))
                            have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q13 4 q12 11 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q3 q13 1 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (Input.M z))
                            have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                            have q24 := @Iff.mp _ (Tropic.Good q3 true true q12) (Tropic.Op.leSub q3 q4 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                            have q25 := Tropic.Lin.ofGood q3 q13 true q4 true q12 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q3 q13 4 q12 11 rfl rfl) q24
                            have q29 := fun (q27 : Tropic.Good q3 true true q4) => have q28 := (Tropic.Step.sign_zero q3 q4 (@And.left _ _ (@Input.g_size z)) q27 :); (Tropic.Step.cmp_z _ _ _ _ q6 q28 :)
                            have q33 := Tropic.checked q3 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                            have q35 := fun (q1 : ¬1 ≤ Input.M z) => have q22 := (fun (q20 : ¬Tropic.Good q3 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 _) (@Tropic.Step.sign_cover q3 q11 q20)) :);
                              have q23 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q13 2 q11 11 rfl rfl) (Classical.byContradiction q22) :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 2)) q23
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q25 :); have q31 := (fun (q10 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 q5) => have q18 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q3 q13 0 q5 11 rfl rfl) q10 :); have q19 := (@Tropic.Lin.plus.{0} q3 q13 true q4 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                              (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q4 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q18 :); (Tropic.Lin.finish q3 q13 true q4 true (Tropic.Pack.spot
                              (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                              (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q26) 0 (@Tropic.checked q3 q13 _ 11 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 1 q4 11 rfl rfl) _ _
                              (Tropic.spot_intro q3 q13 0 q5 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 (Scale.v z.G)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q3 q13 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q13 1 q4 11 rfl rfl) q6 q9 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                            exact Classical.byContradiction q35)
    (suffices q0 : ∀ (F : Frame), (@LE.le ℝ _ 1 (Nat.cast F.s.M)) → 0 ≤ Inv.Scale.dust F.s ∧ Inv.Scale.dust F.s ≤ (Nat.cast F.s.M)⁻¹ from (by
        set_option backward.isDefEq.respectTransparency false in
        have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q15
          (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.dust ρ.2.s) _ (fixed ℝ) _ q17 (@Transfer.tr_std q14 Type ℝ) :); (Transfer.doneBase q14 _ q18 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q19 :)
        have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q33 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q7 :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run i)).s.M) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q32 := (fun (q11 : Reidx q4.stage)
          (q12 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (q2 (q4.run (q11.run i))).s.M)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage)
          (@Transfer.tr_std q11.stage ℝ 0) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (dust z) _ (fun i => Inv.Scale.dust (q2 (q4.run (q11.run i))).s) q13 q23 :);
          have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ q22)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (dust z) _ (fun i => Inv.Scale.dust (q2 (q4.run
          (q11.run i))).s) (@Transfer.Prog.models_empty q11.stage) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q11.run i))).s.M)⁻¹) q27 q26 :);
          have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q25 q29) (fun (q30 : ShelfModel.Sample) => q0 _ (q12 q30)) :);
          (Transfer.doneBase q11.stage _ q31 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q32 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q33 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q35 :)
        exact Transfer.doneClose _ _ q37); clear h; intro F h)
    unfold Inv.Scale.dust Inv.Scale.H
    refine ⟨by positivity, inv_anti₀ (by positivity) (le_self_pow₀ h ?_)⟩
    have : 0 < F.s.J := lt_of_lt_of_le (by decide) F.s.large
    positivity
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v z.G
   let q5 := Input.Gbig z
   let q6 := Tropic.Step.one q3
   have q7 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q6) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
   have q10 := fun (q8 : Tropic.Good q3 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q11 := Tropic.Op.sub q3 (dust z) (Input.M z)⁻¹
   let q12 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => dust z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Input.M z) fun h => (Input.M z)⁻¹)
     (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 q5 (Input.M z)) fun h => q11)) }
   have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl)
   have q14 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q4 _ q13) 2
   have q18 := Tropic.spot_intro q3 q12 3 (Input.M z) 13 rfl rfl
   have q19 := Tropic.spot_intro q3 q12 4 ((Input.M z)⁻¹) 13 rfl rfl
   have q21 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q5 (Input.M z))) (Tropic.Op.leSub q3 q5 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
   have q22 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q3 q12 5 _ 13 rfl rfl) q21
   have q27 := fun (q25 : Tropic.Good q3 true true q5) => have q26 := (Tropic.Step.sign_zero q3 q5 (@And.left _ _ (@Input.g_size z)) q25 :); (Tropic.Step.cmp_z _ _ _ _ q7 q26 :)
   have q29 := fun (q20 : ¬Tropic.Promo q3 true q5 (Input.M z)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q20) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5))) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q12 _ q5 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 5 _ 13 rfl rfl) _ _ q18 q5 _ (Tropic.spot_intro q3 q12 1 q5 13 rfl rfl)
     (@Tropic.Op.subRow q3 q5 _))) _ q23 :); (Tropic.Lin.finish q3 q12 true q5 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q3 q12 1 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q24 0 (@Tropic.checked q3 q12 _ 13 rfl rfl) q27 :)
   have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
   let q31 := Tropic.Step.two q3
   have q32 := Tropic.Step.cmp_link _ q31 _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q7)
   have q33 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q18 _ _ q19 rfl q32)
   have q34 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q3 q12 1 q5 13 rfl rfl) _ _ q18 q30 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q3 q4)
   have q36 := @Iff.mp _ (Tropic.Good q3 true true q11) (Tropic.Op.leSub q3 (dust z) ((Input.M z)⁻¹)) (And.right this)
   have q37 := Tropic.Lin.ofGood _ _ _ (dust z) _ _ _ (Tropic.spot_intro q3 q12 6 q11 13 rfl rfl) q36
   have q48 := Tropic.Mag.ofUnit _ _ q4 _ q33
   have q51 := Tropic.checked q3 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 13 0)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
     (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 2)))))))) 13 rfl rfl
   have q53 := fun (q1 : ¬Scale.Tiny z.G (dust z)) => have q16 := (fun (q15 : ¬Tropic.Cmp q3 q4 q6 (dust z)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl) _ _
     (Tropic.spot_intro q3 q12 2 (dust z) 13 rfl rfl) (Classical.byContradiction q16) q10 (Tropic.Mag.rootMark q3 q4) :); have q43 := (fun (q40 : Tropic.Good q3 true true (dust z)) => have q41 := (Tropic.Step.sign_zero q3 (dust z)
     (And.left this) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q10 q41 :) :); have q45 := (fun (q35 : ¬Tropic.Cmp q3 q31 (dust z) (Input.M z)⁻¹) => have q38 := (Tropic.Lin.plus q3 q12 true (dust z)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q12 _ _ _
     (@Tropic.Lin.radd q3 q12 q11 _ (@Tropic.spot_intro q3 q12 6 q11 13 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q3 q12 2 (dust z) 13 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q38 :); (Tropic.Lin.finish q3 q12 true (dust z) true
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q3 q12 2 (dust z) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q39 0 (@Tropic.checked q3 q12 _ 13 rfl rfl) q43 :) :);
     have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q10 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 2 (dust z) 13 rfl rfl) _ _ q19 (Classical.byContradiction q45) q46
     (Tropic.Mag.twoMark q3 q4) :); have q49 := (Tropic.Mag.plus _ _ _ _ q34 _ q47 :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (Tropic.Mag.plus _ _ _ _ q48 _ q49) :);
     have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q5 13 rfl rfl) q7 q10 _ q50 q51 :); (Tropic.Mag.finish _ _ q52 :)
   exact Classical.byContradiction q53)

namespace Quote

set_option allowUnsafeReducibility true
attribute [local reducible] Input.pair Input.pairShape Input.reg

variable (m : Mill z) {a b c : z.Reg} [z.G.Small z.Ω]

theorem roll_pos : 0 < z.G.res (hcard z.Ω) := by
  have h : 1 ≤ (hcard z.Ω : ℝˢ) := by (suffices q0 : ∀ (F : Frame), @LE.le ℝ _ 1 (Nat.cast (Nat.card F.roll.Ω)) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q7 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Input.Ω z))
                                          have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q16 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                            (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :);
                                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q2 (q4.run i)).roll.Ω) (@Transfer.Prog.models_empty q4.stage)
                                            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :);
                                            have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Input.Ω z)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Input.Ω z)) _ (fun i => Nat.card (q2
                                            (q4.run i)).roll.Ω) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard (Input.Ω z))) _ (fun i => Nat.cast (Nat.card
                                            (q2 (q4.run i)).roll.Ω)) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q10) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun
                                            (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.dischargeProof _ _ _ rfl _
                                            (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q18 :)
                                          exact Transfer.doneClose _ _ q20); intro F); exact_mod_cast Nat.card_pos
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (hcard (Input.Ω z))
   let q3 := Scale.res z.G q2
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 := Scale.R.val q3
   let q9 := q2 - q8
   let q10 := Tropic.Op.sub q6 q7 q2
   let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h => q8)) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) (Tropic.Op.subRow q6 q7 q2)
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 q8)
   have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
   have q20 := @Iff.mp (1 ≤ q2) (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q7 q2) h
   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q11 2 q10 11 rfl rfl) q20
   have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ q2) (@Scale.small_mod _ _ qi1))
   let q28 := Tropic.Step.two q6
   have q31 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
   have q33 := fun (q1 : ¬0 < q3) => have q17 := (fun (q15 : ¬Tropic.Good q6 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q8) q15)) :); have q18 := (Tropic.Lin.ofGood q6 q11 true q7 true q8
     (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q11 4 q8 11 rfl rfl) (Classical.byContradiction q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q18 :); have q25 := (fun
     (q4 : ¬Tropic.Promo q6 true q7 q9) => have q22 := (Tropic.Lin.ofNotPromo q6 q11 q7 true q9 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) q4 :); have q23 := (Tropic.Lin.plus q6 q11 true q7
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q22 :); (Tropic.Lin.finish q6 q11 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :) :);
     have q26 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25) :); have q29 := (Tropic.Step.cmp_link _ q28 _ _ q26 (Tropic.Step.cmp_z _ _ _ _ q27) :); have q30 := (Tropic.Mag.weak _ _ _ q28 _ _
     (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) q26 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 (Scale.v z.G)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) q27 q29 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
   exact Classical.byContradiction q33)

def hexpec (f : z.Ω ⟶ᵢ ℝˢ) : ℝˢ := @Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).roll.Ω → ℝ)) (fun ρ => ℝ) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).roll.Ω → ℝ)) => @Finset.expect
  (delta% (delta% ρ.1).2).roll.Ω ℝ _ (@Algebra.toModule (ℚ≥0) ℝ instCommSemiringNNRat Real.semiring (@DivisionSemiring.toNNRatAlgebra ℝ _ (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        exact @FloorSemiring.instCharZero ℝ Real.semiring Real.partialOrder FloorRing.toFloorSemiring)))) Finset.univ (fun i => (delta% ρ.2) i)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).roll.Ω → ℝ) (Arr (Input.Ω z) (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) f) (fixed ℝ) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q12 := @FloorSemiring.instCharZero ℝ Real.semiring Real.partialOrder FloorRing.toFloorSemiring
                                        have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                          (Input.Ω z) _ (fun i => (q2 i).roll.Ω) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6
                                          (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → (q2
                                          (q9.run i)).roll.Ω → ℝ) (q11 : Rep q9.stage f q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                          (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.roll.Ω → ℝ) (Arr (Input.Ω z) (fixed ℝ)) _ f _ q10 q13 q11 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                          𝔼 i, ρ.2 i) _ (fixed ℝ) _ q14 (@Transfer.tr_std q9.stage Type ℝ) :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.discharge _ _ (Arr (Input.Ω z) (fixed ℝ)) _ _ q8 q16 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q18 :)
                                        exact Transfer.doneClose _ _ q20))

theorem meanRoll_approx (f : z.Ω ⟶ᵢ ℝˢ) (g : z.Ω → z.G.R) (h : ∀ i, f i =ₐ[z.G.v] (g i).val) :
    (hexpec f) =ₐ[z.G.v] (z.meanRoll g).val := by
  have := z.G.small_hFinite z.Ω
  have e : (hexpec f) = hsum f / hcard z.Ω := by
    (suffices q0 : ∀ (capture : Frame), ∀ (x8 : capture.roll.Ω → ℝ), ∀ (x9 : Finite capture.roll.Ω), @Eq ℝ (@Finset.expect capture.roll.Ω ℝ _ (@Algebra.toModule (ℚ≥0) ℝ instCommSemiringNNRat Real.semiring
       (@DivisionSemiring.toNNRatAlgebra ℝ _ hexpec._proof_1)) Finset.univ (fun i => x8 i)) (@HDiv.hDiv ℝ ℝ ℝ _ (@FMeasure.eval capture.roll.Ω (@FMeasure.count capture.roll.Ω (@Finset.univ capture.roll.Ω (@Fintype.ofFinite capture.roll.Ω
       (HFinset.univ._proof_1 ⟨⟨PUnit.unit, capture.roll.Ω⟩, x9⟩)))) (fun x => x8 x)) (Nat.cast (Nat.card capture.roll.Ω))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := GermKit.U.standard Type
        let q8 := fixed ℝ
        let q14 := Arr (Input.Ω z) q8
        have q32 := @FloorSemiring.instCharZero ℝ Real.semiring Real.partialOrder FloorRing.toFloorSemiring
        have q37 := fun (q19 : ShelfModel.Stage) => have q35 := (fun (q20 : ShelfModel.Sample → Frame) (q21 : Rep q19 z.f q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q20
          (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.Ω z) _ (fun i => (q20 i).roll.Ω)
          (@Transfer.Prog.models_empty q19) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q8 _ (fun i => ℝ) q24 (@Transfer.tr_std q19 Type ℝ) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q25 :); have q34 := (fun (q27 : Reidx q19) (q28 : (i : ShelfModel.Sample) → (q20 (q27.run i)).roll.Ω → ℝ) (q29 : Rep q27.stage f q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q20 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q21 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.roll.Ω → ℝ) q14 _ f _ q28 q30 q29 :);
          have q33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => 𝔼 i, ρ.2 i) _ q8 _ q31 (@Transfer.tr_std q27.stage Type ℝ) :); (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.discharge _ _ q14 _ _ q26 q34 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Frame) q35 :)
        have q41 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hsum (ieval f)) (hnatCast (hcard (Input.Ω z)))
        let q42 := HMeasure.count (HFinset.univ (Input.Ω z))
        let q43 := opackOn (HFinset.pred (HMeasure.supp q42)) (ieval f)
        have q44 := @HMeasure.count._proof_1 (Input.Ω z) (HFinset.univ (Input.Ω z))
        let q45 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty (Input.Ω z)
        have q65 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Input.Ω z))
        have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.Ω z) _ (fun i => (q2 i).roll.Ω)
          (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q8 _ (fun i => ℝ) q7 (@Transfer.tr_std q1 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
          have q75 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → (q2 (q11.run i)).roll.Ω → ℝ) (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.Ω z) _ (fun i => (q2
          (q11.run i)).roll.Ω) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q11.stage)
          (@Rep.reidx q1 _ _ z.f q2 q3 q11))) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q15 :); have q73 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), Finite (q2 (q11.run
          (q17.run i))).roll.Ω) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.roll.Ω → ℝ) q14 _ f _ (fun i => q12 (q17.run i)) q38 (@Rep.reidx _ q14 _ f q12 q13 q17) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q37) _ q39 :); have q46 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q45 this (fun i => ⟨PUnit.unit, (q2 (q11.run (q17.run i))).roll.Ω⟩) q18
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q38)) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.univ._proof_2 _ this) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.Ω z) _ (fun i => (q2 (q11.run (q17.run i))).roll.Ω) (@Transfer.Prog.models_empty q17.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q38) :); have q49 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Input.Ω z)) q45 (HFinset.univ (Input.Ω z)) (fun i => ⟨PUnit.unit, (q2
          (q11.run (q17.run i))).roll.Ω⟩) (fun (i : ShelfModel.Sample) => @Finset.univ ((q2 (q11.run (q17.run i))).roll.Ω) (Fintype.ofFinite (q2 (q11.run (q17.run i))).roll.Ω)) q48 q47 :); have q50 := (@Transfer.Prog.models_push q17.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (Input.Ω z)) q45 q42 (fun i => ⟨PUnit.unit, (q2 (q11.run (q17.run i))).roll.Ω⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count ((q2 (q11.run (q17.run i))).roll.Ω)
          (@Finset.univ ((q2 (q11.run (q17.run i))).roll.Ω) (Fintype.ofFinite (q2 (q11.run (q17.run i))).roll.Ω))) q48 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q49) :); have q60 := (fun (q51 : NSA.Obj.El (Input.Ω z)) (q52 : Reidx q17.stage)
          (q53 : (i : ShelfModel.Sample) → (q2 (q11.run (q17.run (q52.run i)))).roll.Ω) (q54 : Rep q52.stage q51 q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.Ω z) _ (fun i => (q2 (q11.run (q17.run
          (q52.run i)))).roll.Ω) (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ _ _ z.f _
          (Rep.reidx (Rep.reidx q3 q11) q17) q52))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q8 _ (fun i => ℝ) q55 (@Transfer.tr_std q52.stage Type ℝ) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q17.run (q52.run i))) q56 (@Rep.reidx _ q14 _ f _ (@Rep.reidx _ q14 _ f q12 q13 q17) q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ q51 _ q53 q57 q54 :);
          (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.Ω z) q8 f q51) _ q58 :) :); have q61 := (opackOn_rep (Input.Ω z) _ (ieval f) _ _ (fun i x => q12 (q17.run i) x) (@Transfer.Prog.rep_readType _ _ _ _ _ q38)
          (@Transfer.tr_std q17.stage Type ℝ) q60 (HFinset.pred (HMeasure.supp q42)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ q43 _ (fun i x => q12 (q17.run i) x) q50 q61 :);
          have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (Input.Ω z) q42 q43) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hsum (ieval f)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval
          ((q2 (q11.run (q17.run i))).roll.Ω) (@FMeasure.count ((q2 (q11.run (q17.run i))).roll.Ω) (@Finset.univ ((q2 (q11.run (q17.run i))).roll.Ω) (Fintype.ofFinite (q2 (q11.run (q17.run i))).roll.Ω))) (fun x => q12 (q17.run i) x))
          (@Transfer.Prog.models_empty q17.stage) q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Input.Ω z)) _ q48 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Input.Ω z)) _ (fun i =>
          Nat.card (q2 (q11.run (q17.run i))).roll.Ω) (@Transfer.Prog.models_empty q17.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast (hcard (Input.Ω z))) _ (fun i => Nat.cast (Nat.card (q2 (q11.run
          (q17.run i))).roll.Ω)) q64 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q67) :); have q69 := (Transfer.tr_eq _ _ (hexpec f) _ _ _ q40 (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q68) :); have q71 := (fun (q70 : ShelfModel.Sample) => q0 _
          (q12 (q17.run q70)) (q18 q70) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q69 q71) :) :); (Transfer.dischargeProof _ _ _ this _ (Transfer.tr_fact (IsHFinite (Input.Ω z)) _ q16) q73 :) :);
          (Transfer.discharge _ _ q14 _ _ q10 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q76 :)
        exact Transfer.doneClose _ _ q78); clear f h this; intro capture f this)
    simp [Finset.expect_eq_sum_div_card]
    congr 1
    ext; simp
  rw [e]
  unfold Input.meanRoll
  exact Shine.div (a := Scale.sum g) (Scale.sum_approx (by exact fun I => legal_ieval_const f I) h)
    (Shine.of_mod (z.G.small_mod z.Ω)) roll_pos.ne'

omit [z.G.Small z.Ω] in
private theorem numeric
    (S N A H : ℝˢ) (d a h : z.G.R)
    (hS : 2 * z.L * A ≤ z.L * (N + z.M⁻¹) - H + dust z - S)
    (hn : N =ₐ[z.G.v] d.val) (ha : A =ₐ[z.G.v] a.val) (hh : h.val ≤ₐ[z.G.v] H) :
    S ≤ₐ[z.G.v] (m.lip * d - 2*m.lip*a - h).val := by
  have l : Shine z.L m.lip := m.lip_eq.symm ▸ Shine.of_mod (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                                have q3 := fun (q1 : ¬Scale.Mod z.G (Input.L z)) => q1 (And.right q2)
                                                                exact Classical.byContradiction q3))
  have e := l.mul (show Shine (N+z.M⁻¹) d by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := N + (Input.M z)⁻¹
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Input.Gbig z
                                              let q7 := Scale.v z.G
                                              let q8 := Tropic.Step.one q5
                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q7 q6 q8) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                              have q10 := Input.instLightGMarks z
                                              have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q7 q8 (Input.L z - Scale.R.val m.lip)) (@Iff.refl _) l
                                              let q12 := Tropic.Op.sub q5 q6 (Input.M z)
                                              let q13 := q2 - Scale.R.val d
                                              let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => Input.M z) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3
                                                                                 (fun h => q8) fun h => (Input.M z)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q13) fun h => N) (Tropic.fork q5 7 (fun h => q2) (Tropic.fork q5 8
                                                (fun h => Scale.R.val d) fun h => N - Scale.R.val d))) }
                                              have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 3 q8 13 rfl rfl)
                                              have q16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q15) 2
                                              have q17 := Tropic.spot_intro q5 q14 1 (Input.M z) 13 rfl rfl
                                              have q18 := Tropic.spot_intro q5 q14 4 ((Input.M z)⁻¹) 13 rfl rfl
                                              let q21 := Tropic.Step.two q5
                                              have q22 := Tropic.spot_intro q5 q14 8 (Scale.R.val d) 13 rfl rfl
                                              have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q5 q14 7 q2 13 rfl rfl) (Tropic.Op.subRow q5 q2 (Scale.R.val d))
                                              have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 13 rfl rfl) _ _ q22 N _
                                                (@Tropic.spot_intro q5 q14 6 N 13 rfl rfl) (@Tropic.Op.subRow q5 N _)))
                                              have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 N _ (@Tropic.spot_intro q5 q14 6 N 13 rfl rfl) _ _ q18 q2 _
                                                (@Tropic.spot_intro q5 q14 7 q2 13 rfl rfl) rfl)) _ q24
                                              have q26 := Tropic.spot_intro q5 q14 9 (N - Scale.R.val d) 13 rfl rfl
                                              have q37 := Tropic.Step.inv_good q5 (Input.M z) ((Input.M z)⁻¹) rfl false false
                                              have q45 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))))) 13 rfl rfl
                                              have q48 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q6 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                              have q49 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q14 0 q12 13 rfl rfl) q48
                                              have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 0 q12 13 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q5 q14 2 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 (Input.M z))
                                              have q55 := fun (q53 : Tropic.Good q5 true true q6) => have q54 := (Tropic.Step.sign_zero q5 q6 (@And.left _ _ (@Input.g_size z)) q53 :); (Tropic.Step.cmp_z _ _ _ _ q9 q54 :)
                                              have q57 := fun (q1 : ¬Shine q2 d) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 q7 q8 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q11) :); have q32 := (fun (q27 : Tropic.Cmp q5 q21 q13 (N - Scale.R.val d)) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _
                                                (Tropic.spot_intro q5 q14 3 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hn) (Tropic.Step.cmp_link _ _ _ _ q27 q30) _ (@Tropic.Mag.plus q5 q14 q7 _ (@Tropic.Mag.weak q5 q14 q7 q7 q8 _
                                                (Tropic.spot_intro q5 q14 3 q8 13 rfl rfl) q13 _ (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rootMark q5 q7)) _
                                                (@Tropic.Mag.weak q5 q14 q7 q21 q13 _ (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) _ _ q26 q27 q30 (@Tropic.Mag.twoMark q5 q7))) (@Tropic.checked q5 q14 _ 13 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q31 :) :); have q36 := (fun (q20 : ¬Tropic.Cmp q5 q21 q13 (Input.M z)⁻¹) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4))
                                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q20) (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q26 q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ false q13 _ q25) _ q33 :); (Tropic.Lin.finish q5 q14 false q13 false (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 13 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 9)))) q34 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q30 :) :); have q39 := (fun
                                                (q19 : Tropic.Good q5 false false (Input.M z)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q30 (Iff.mpr q37 q19) :); have q40 := (Tropic.Mag.negUnit _ _ _
                                                (Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 rfl q39) :); have q41 := (Tropic.Mag.ofUnit _ _ q7 _ q40 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q8 13 rfl rfl) _ _
                                                (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rootMark q5 q7) :); have q47 := (fun (q3 : Tropic.Promo q5 true q6
                                                (Input.M z)) => have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q5 q14 q7 _ (@Tropic.Mag.weak q5 q14 q7 q21 q6 _ (@Tropic.spot_intro q5 q14 2 q6 13 rfl rfl) _ _ q17
                                                (@Tropic.Step.promo_cmp q5 q6 _ _ q3) (@Tropic.Step.cmp_z q5 q7 q6 q8 q9) (@Tropic.Mag.twoMark q5 q7)) _ (@Tropic.Mag.weak q5 q14 q7 q21 q13 _
                                                (Tropic.spot_intro q5 q14 5 q13 13 rfl rfl) _ _ q18 (Classical.byContradiction q36) q30 (@Tropic.Mag.twoMark q5 q7))) :); have q44 := (Tropic.Mag.plus _ _ _ _
                                                (Tropic.Mag.plus _ _ _ _ q16 _ q41) _ q43 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q6 13 rfl rfl) q9
                                                (Tropic.Step.cmp_z _ _ _ _ q11) _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q49 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q51) _ q50 :);
                                                (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q52 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q55 :)
                                              exact Classical.byContradiction q57))
  have e' := (Shine.two.mul l).mul (show Shine A a from ha)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Input.instLightGMarks z
   let q3 := m.lip
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := Scale.R.val (q3 * d - 2 * q3 * a - h)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := S - q5
   let q9 := max q8 0
   let q10 := Tropic.Step.zero q7
   let q11 := Tropic.Op.sub q7 q9 q10
   let q12 := Tropic.Step.one q7
   let q13 := Tropic.Op.sub q7 (2 * Input.L z * A) (Input.L z * (N + (Input.M z)⁻¹) - H + dust z - S)
   let q14 : (Tropic.Basis q7) := { base := 49, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q11) (Tropic.fork q7 1 (fun h => q10) fun h => q9)) (Tropic.fork q7 3 (fun h => dust z)
                                      (Tropic.fork q7 4 (fun h => q12) fun h_1 => max (Scale.R.val h - H) 0))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Input.L z * (N + (Input.M z)⁻¹) - Scale.R.val (q3 * d)) (Tropic.fork q7 7 (fun h =>
                                      Scale.R.val (q3 * d) - Scale.R.val (2 * q3 * a)) fun h => Scale.R.val (2 * q3) * Scale.R.val a)) (Tropic.fork q7 9 (fun h => Scale.R.val q3 * Scale.R.val d) (Tropic.fork q7 10 (fun h_1 => Scale.R.val
                                      (q3 * d - 2 * q3 * a) - Scale.R.val h) fun h_1 => Scale.R.val h)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q8) (Tropic.fork q7 13 (fun h => S) fun h =>
     Tropic.Op.sub q7 q9 q8)) (Tropic.fork q7 15 (fun h => Input.L z * (N + (Input.M z)⁻¹) - H) (Tropic.fork q7 16 (fun h => H) fun h => Input.L z * (N + (Input.M z)⁻¹)))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h =>
     Input.L z * (N + (Input.M z)⁻¹) - H + dust z) (Tropic.fork q7 19 (fun h => Input.L z * (N + (Input.M z)⁻¹) - H + dust z - S) fun h => q13)) (Tropic.fork q7 22 (Tropic.fork q7 21 (fun h => 2 * Input.L z * A) fun h_1 =>
     Scale.R.val h - H) (Tropic.fork q7 23 (fun h_1 => Tropic.Op.sub q7 (max (Scale.R.val h - H) 0) (Scale.R.val h - H)) fun h => 2 * Input.L z * A - Scale.R.val (2 * q3 * a))))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q10 49 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q9 49 rfl rfl) (Tropic.Op.subRow q7 q9 q10)
   have q16 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q14 1 q10 49 rfl rfl) rfl
   let q19 := Tropic.Step.two q7
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 10 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 11 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 7 _ 49 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
     (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 q8 _ (@Tropic.spot_intro q7 q14 12 q8 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 10 _ 49 rfl rfl) S _ (@Tropic.spot_intro q7 q14 13 S 49 rfl rfl) (@Tropic.Op.subRow q7 S _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 7 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 8 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 9 _ 49 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 15 _ 49 rfl rfl) H _ (@Tropic.spot_intro q7 q14 16 H 49 rfl rfl) _ _
     (@Tropic.spot_intro q7 q14 17 _ 49 rfl rfl) (@Tropic.Op.subRow q7 _ H)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 14 _ 49 rfl rfl) q8 _ (@Tropic.spot_intro q7 q14 12 q8 49 rfl rfl) q9 _ (Tropic.spot_intro q7 q14 2 q9 49 rfl rfl)
     (@Tropic.Op.subRow q7 q9 q8)) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 19 _ 49 rfl rfl) S _ (@Tropic.spot_intro q7 q14 13 S 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 18 _ 49 rfl rfl)
     (@Tropic.Op.subRow q7 _ S))) _ (@Tropic.Lin.radd q7 q14 q13 _ (@Tropic.spot_intro q7 q14 20 q13 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 19 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 21 _ 49 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 15 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 3 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 18 _ 49 rfl rfl) rfl) _ q25
   have q27 := Tropic.spot_intro q7 q14 22 (Scale.R.val h - H) 49 rfl rfl
   have q28 := Tropic.spot_intro q7 q14 11 (Scale.R.val h) 49 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q14 16 H 49 rfl rfl) _ _ q28 (Tropic.Op.subRow q7 (Scale.R.val h) H)
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 23 _ 49 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro q7 q14 5 _ 49 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 6 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 9 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 17 _ 49 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
     (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 24 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 8 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 21 _ 49 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q32 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24) _ q32
   have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q10)
   have q35 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q14 1 q10 49 rfl rfl) q34
   have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q33) (Tropic.Pack.spot (Nat.pow 49 1)) q35
   have q53 := @Iff.mp _ (Tropic.Good q7 true true q13) (@Tropic.Op.leSub q7 _ _) hS
   have q54 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q14 20 q13 49 rfl rfl) q53
   have q55 := Tropic.spot_intro q7 q14 5 (max (Scale.R.val h - H) 0) 49 rfl rfl
   have q68 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q14 23 _ 49 rfl rfl) (Tropic.Op.maxX q7 (Scale.R.val h - H) q10)
   have q84 := fun (q1 : ¬AlmostLE (Scale.v z.G) S q5) => have q39 := (fun (q38 : ¬Tropic.Cmp q7 (Scale.v z.G) q12 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39)
     (@Tropic.Step.cmp_z q7 _ q12 _ (@Iff.mp _ _ (@Iff.refl _) e')) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 4 q12 49 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q9 49 rfl rfl) (Classical.byContradiction q39)
     (@Tropic.Step.cmp_z q7 _ q12 _ (@Iff.mp _ _ (@Iff.refl _) e')) (Tropic.Mag.rootMark q7 (Scale.v z.G)) :); have q80 := (fun (q18 : Tropic.Cmp q7 q19 q9 q11) => have q42 := (fun (q37 : ¬Tropic.Good q7 false false
     (Tropic.Op.sub q7 q9 q8)) => Tropic.Step.cmp_link _ _ _ _ q18 q40 (Tropic.Op.maxComp q7 q8 q10 q37) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (@Tropic.spot_intro q7 q14 14 _ 49 rfl rfl) q43 :); have q50 := (fun (q45 : Tropic.Promo q7 true q11 (dust z)) => have q46 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45)
     (Tropic.Step.cmp_link _ _ _ _ q18 q40) :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q7 q14 _ _ (@Tropic.Mag.weak q7 q14 _ q19 q9 _ (Tropic.spot_intro q7 q14 2 q9 49 rfl rfl) q11 _
     (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) q18 q40 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q14 _ q19 q11 _ (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 (dust z) 49 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_link _ _ _ _ q18 q40) (@Tropic.Mag.twoMark q7 _))) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 3 (dust z) 49 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 4 q12 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@tiny_dust z)) q46 _ q48 (@Tropic.checked q7 q14 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q14 3 (dust z) 49 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) q51 :); have q60 := (fun
     (q56 : Tropic.Promo q7 true q11 (max (Scale.R.val h - H) 0)) => have q57 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_link _ _ _ _ q18 q40) :); have q58 := (Tropic.Mag.plus _ _ _ _ q47 _
     (@Tropic.Mag.plus q7 q14 _ _ (@Tropic.Mag.weak q7 q14 _ q19 q9 _ (Tropic.spot_intro q7 q14 2 q9 49 rfl rfl) q11 _ (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) q18 q40 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q14 _ q19 q11 _
     (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) _ _ q55 (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_link _ _ _ _ q18 q40) (@Tropic.Mag.twoMark q7 _))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q55 _ _
     (Tropic.spot_intro q7 q14 4 q12 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hh) q57 _ q58 (@Tropic.checked q7 q14 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.plus q7 q14 true q11 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 20))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q55 q60) :); have q65 := (fun (q62 : Tropic.Promo q7 true q11
     (Input.L z * (N + (Input.M z)⁻¹) - Scale.R.val (q3 * d))) => have q63 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q7 q14 _ _ (@Tropic.Mag.weak q7 q14 _ q19 q9 _ (Tropic.spot_intro q7 q14 2 q9 49 rfl rfl) q11 _
     (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) q18 q40 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q14 _ q19 q11 _ (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 6 _ 49 rfl rfl)
     (@Tropic.Step.promo_cmp q7 q11 _ _ q62) (Tropic.Step.cmp_link _ _ _ _ q18 q40) (@Tropic.Mag.twoMark q7 _))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q14 6 _ 49 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 4 q12 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q7 q19 q11 _ (@Tropic.Step.promo_cmp q7 q11 _ _ q62) (Tropic.Step.cmp_link _ _ _ _ q18 q40)) _ q63
     (@Tropic.checked q7 q14 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q14 6 _ 49 rfl rfl) q65 :); have q73 := (fun (q71 : Tropic.Good q7 true true q11) =>
     have q72 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7 q8 q10) q71 :); (Tropic.Step.cmp_link _ _ _ _ q18 q40 q72 :) :); have q75 := (fun (q20 : ¬Tropic.Promo q7 false q11 (2 * Input.L z * A - Scale.R.val (2 * q3 * a))) =>
     have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q66 (Tropic.Pack.spot (Nat.pow 49 24)) (@Tropic.Lin.ofNotPromo q7 q14 q11 _ _ _ (@Tropic.spot_intro q7 q14 24 _ 49 rfl rfl) q20) :);
     have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 23)) q68 _ q67 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q52) _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q69) :);
     (Tropic.Lin.finish q7 q14 true q11 true (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 19)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.Pack.spot (Nat.pow 49 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24))
     (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))))))) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 23))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.spot (Nat.pow 49 24)))))) q70 0 (@Tropic.checked q7 q14 _ 49 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q75) :); have q77 := (Tropic.Step.cmp_link _ q19 _ _ q76 (Tropic.Step.cmp_link _ _ _ _ q18 q40) :); have q78 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q7 q14 _ _ (@Tropic.Mag.weak q7 q14 _ q19 q9 _
     (Tropic.spot_intro q7 q14 2 q9 49 rfl rfl) q11 _ (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) q18 q40 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q14 _ q19 q11 _ (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) _ _
     (@Tropic.spot_intro q7 q14 24 _ 49 rfl rfl) q76 (Tropic.Step.cmp_link _ _ _ _ q18 q40) (@Tropic.Mag.twoMark q7 _))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q14 24 _ 49 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 4 q12 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e') q77 _ q78 (@Tropic.checked q7 q14 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q14 0 q11 49 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 1)) q17 (Tropic.Pack.spot (Nat.pow 49 0)) q81 :);
     (Tropic.Lin.finish q7 q14 false q9 false (Tropic.Pack.spot (Nat.pow 49 2)) (@Tropic.spot_intro _ _ 2 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0))
        (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.spot (Nat.pow 49 0)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q82) 0
        (@Tropic.checked q7 q14 _ 49 rfl rfl) q40 :)
   exact Classical.byContradiction q84)

variable {y : z.Ore b} {test : z.Ω ⟶ᵢ z.Map (z.pair a b) c}

/-- Cash score (to maximize); `r` adjusts the height penalty for the boost. -/
def score (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c)
    (U : m.C.Zone a) (r : z.G.R) : z.G.R :=
  m.lip * U.dim -
    2*m.lip*z.gaugeAsk m.toQGauge U (m.ingot y) test - r*m.ht U

set_option maxHeartbeats 4000000 in
/-- Evaluate certificate on simultaneous realization from the master
  (test readings over the rolls; realization respects ticket). -/
theorem upper (hy : z.Fine y) {S : ℝˢ} {x : z.Ore a} (hx : z.Fine x)
    {k : Hy Oracle.Ticket}
    (cert : (Transfer.Prog.readProp ((_ : (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
      (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) × ℝ) × Bundle (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).C
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) × Oracle.Ticket) (fun ρ => Cert (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
      ((ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C
      (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
      (delta% (delta% ρ.1).2))) × ℝ) × Bundle (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).C (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (fun ρ => Oracle.Ticket)
      (fixed Oracle.Ticket) (Transfer.Prog.push ((_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
      (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) × ℝ) (fun ρ => Bundle (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).C (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))
      (Input.Ore z a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
      (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape
      (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) (Arr (Input.Ω z) (Input.Map z (Input.pair z a b) c)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
      (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push
      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape
      (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
      (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) (delta% c.1)) y) test) S) x) k))) :
    S ≤ₐ[z.G.v] (score m y test (m.ingot x) 1).val := by
  let f : z.Ω ⟶ᵢ Oracle.Read := opack (fun i => z.feeMap (z.prodOre x y) (test i))
  have := Scale.Small.testable z.G z.Ω
  obtain ⟨s,hs,mem⟩ := Oracle.fits_range ((Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) × Bundle (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C
    (delta% (delta% (delta% ρ.1).1).2)) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).roll.Ω → Oracle.Reader) (fun ρ i => Frame.feeMap
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (Bundle.prod (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) ((delta% ρ.2) i)) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C
    (delta% (delta% (delta% ρ.1).1).2)) × Bundle (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).roll.Ω → Shape.Hom
    (Shape.prod (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (Arr (Input.Ω z) (Input.Map z (Input.pair z a b) c)) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Bundle (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) (Input.Ore z a) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) (delta% c.1)) x) y) test) (Arr (Input.Ω z) (fixed Oracle.Reader)) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               let q4 := fixed Frame
                                               let q8 := Input.shapes z
                                               let q40 := Input.Map z (Input.pair z a b) c
                                               let q46 := Arr (Input.Ω z) q40
                                               have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q66 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2
                                                 (q5.run i)).g) (q7 : Rep q5.stage a.val q6) => have q64 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) =>
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                                                 have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q12 :); have q63 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run
                                                 (q14.run i)))).g) (q16 : Rep q14.stage c.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q14.run i))))
                                                 (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run
                                                 (q14.run i))) q17 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q18 :); have q61 := (fun
                                                 (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q9.run (q14.run (q20.run i))))).C (q6 (q9.run (q14.run (q20.run i))))) (q22 : Rep q20.stage x q21) =>
                                                 have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q14.run
                                                 (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ q8 _ b.val q10 q11 q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q14.run (q20.run i))) q24 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q26 :); have q59 := (fun
                                                 (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q9.run (q14.run (q20.run (q28.run i)))))).C (q10 (q14.run (q20.run (q28.run i))))) (q30 : Rep q28.stage y q29) =>
                                                 have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q2 (q5.run (q9.run (q14.run (q20.run (q28.run i)))))).roll.Ω)
                                                 (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q28.stage)
                                                 (@Rep.reidx _ q4 _ z.f _ q23 q28))) :); have q32 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q14) q20) q28 :);
                                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q14.run (q20.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage)
                                                 (@Rep.reidx _ q4 _ z.f _ q23 q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q14.run (q20.run (q28.run i))))) q33 q32 :);
                                                 have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q14.run (q20.run (q28.run i)))) q34 (@Rep.reidx _ q8 _ b.val _ q25 q28) :);
                                                 have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _
                                                 ((Input.pair z a b).val) _ (fun i => Shape.prod (q6 (q9.run (q14.run (q20.run (q28.run i))))) (q10 (q14.run (q20.run (q28.run i))))) q33 q36 :); have q38 := (Transfer.Prog.models_push _
                                                 (fun ρ => Shape ρ.1.2.g) q8 _ c.val _ (fun i => q15 (q20.run (q28.run i))) q37 (@Rep.reidx _ q8 _ c.val _ (@Rep.reidx _ q8 _ c.val q15 q16 q20) q28) :);
                                                 have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i =>
                                                 Shape.Hom (Shape.prod (q6 (q9.run (q14.run (q20.run (q28.run i))))) (q10 (q14.run (q20.run (q28.run i))))) (q15 (q20.run (q28.run i)))) q31 q39 :); have q42 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q58 := (fun (q43 : Reidx q28.stage) (q44 : (i : ShelfModel.Sample) → (q2 (q5.run (q9.run (q14.run (q20.run (q28.run
                                                 (q43.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q6 (q9.run (q14.run (q20.run (q28.run (q43.run i)))))) (q10 (q14.run (q20.run (q28.run (q43.run i)))))) (q15 (q20.run (q28.run
                                                 (q43.run i))))) (q45 : Rep q43.stage test q44) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q14.run (q20.run (q28.run
                                                 (q43.run i))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q23 q28) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q14.run (q20.run (q28.run (q43.run i)))))) q47 (Rep.reidx q32 q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q14.run (q20.run (q28.run (q43.run i))))) q48 (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ q25 q28) q43) :);
                                                 have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ c.val _ (fun i => q15 (q20.run (q28.run (q43.run i)))) q49 (@Rep.reidx _ q8 _ c.val _ (@Rep.reidx _ q8 _ c.val _
                                                 (@Rep.reidx _ q8 _ c.val q15 q16 q20) q28) q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.1.2) (Input.Ore z a) _ x _ (fun i => q21 (q28.run
                                                 (q43.run i))) q50 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q21 q22 q28) q43) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (Input.Ore z b) _ y _
                                                 (fun i => q29 (q43.run i)) q51 (@Rep.reidx _ _ _ y q29 q30 q43) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom
                                                 (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q46 _ test _ q44 q52 q45 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q2
                                                 (q5.run (q9.run (q14.run (q20.run (q28.run (q43.run i))))))).roll.Ω) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q47) :);
                                                 have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Oracle.Reader) _ (fun i => Oracle.Reader) q54 (@Transfer.tr_std q43.stage Type Oracle.Reader) :);
                                                 have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (@Transfer.Prog.fits q43.stage
                                                 ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × (ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom
                                                 (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.1.1.2.roll.Ω → Oracle.Reader) (fun ρ i => Frame.feeMap ρ.1.1.1.1.1.1.2 (Bundle.prod ρ.1.1.2 ρ.1.2) (ρ.2 i))
                                                 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2)
                                                 (fun ρ => ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q46 (Transfer.Prog.push
                                                 ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.1.2) (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (Input.Ore z b)
                                                 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.1.2) (Input.Ore z a) (Transfer.Prog.push
                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) b.val) c.val) x) y) test) (Arr
                                                 (Input.Ω z) (fixed Oracle.Reader)) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q20.run (q28.run (q43.run i))))))⟩, q6 (q9.run (q14.run (q20.run (q28.run (q43.run i)))))⟩, q10
                                                 (q14.run (q20.run (q28.run (q43.run i))))⟩, q15 (q20.run (q28.run (q43.run i)))⟩, q21 (q28.run (q43.run i))⟩, q29 (q43.run i)⟩, q44 i⟩) q53 q56 :); (Transfer.doneBase q43.stage _ q57 :) :);
                                                 (Transfer.discharge _ _ q46 _ _ q42 q58 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q27 q59 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q19 q61 :) :);
                                                 (Transfer.discharge _ _ q8 _ _ q13 q63 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                                                 (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q64 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q68 :)
                                               exact Transfer.doneClose _ _ q70))) : z.Ω ⟶ᵢ fixed Oracle.Reader)
  obtain ⟨σ,_,hsupp,ev⟩ := Oracle.master.realize s _ hs (Oracle.fits_singleton k)
  let g : z.Ω ⟶ᵢ ℝˢ := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) × Bundle (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) × Bundle (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).C
    (delta% (delta% (delta% ρ.1).1).2)) × ((delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2).roll.Ω → ℝ) (fun ρ i => DFunLike.coe
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) ((fun i => Frame.feeMap (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2) (Bundle.prod
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) ((delta% ρ.2) i)) i)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape (delta% (delta% ρ.1).2).g) × Shape
    (delta% (delta% (delta% ρ.1).1).2).g) × Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) × Bundle (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) × Bundle
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (Arr (Input.Ω z) (Input.Map z (Input.pair z a b) c)) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) × Bundle
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Bundle (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) (Input.Ore z b)
    (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (fun ρ => Bundle
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C (delta% (delta% (delta% ρ.1).1).2)) (Input.Ore z a) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape (delta% (delta% ρ.1).2).g) × Shape
    (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape (delta% (delta% ρ.1).2).g) (fun ρ =>
    Shape (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
    (fun ρ => Oracle.Form) (fixed Oracle.Form) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) σ) (delta% a.1)) (delta% b.1)) (delta% c.1)) x) y) test) (Arr (Input.Ω z) (fixed ℝ)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            let q6 := fixed Frame
                            let q10 := Input.shapes z
                            let q42 := Input.Map z (Input.pair z a b) c
                            let q48 := Arr (Input.Ω z) q42
                            have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Oracle.Form) (q3 : Rep q1 σ q2) => have q72 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q70 := (fun
                              (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Shape (q4 (q7.run i)).g) (q9 : Rep q7.stage a.val q8) => have q68 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Shape (q4 (q7.run
                              (q11.run i))).g) (q13 : Rep q11.stage b.val q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
                              (Rep.reidx q5 q7) q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q14 :); have q67 := (fun (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → Shape (q4 (q7.run (q11.run
                              (q16.run i)))).g) (q18 : Rep q16.stage c.val q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage)
                              (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q11) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run i))) q19 (@Rep.reidx _ q10 _ a.val _
                              (@Rep.reidx _ q10 _ a.val q8 q9 q11) q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q20 :); have q65 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Bundle
                              (q4 (q7.run (q11.run (q16.run (q22.run i))))).C (q8 (q11.run (q16.run (q22.run i))))) (q24 : Rep q22.stage x q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q11) q16) q22 :);
                              have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx
                              (@Rep.reidx _ q10 _ b.val q12 q13 q16) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run i))) q26 q27 :);
                              have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q28 :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q16) q22 :); have q63 := (fun (q30 : Reidx q22.stage)
                              (q31 : (i : ShelfModel.Sample) → Bundle (q4 (q7.run (q11.run (q16.run (q22.run (q30.run i)))))).C (q12 (q16.run (q22.run (q30.run i))))) (q32 : Rep q30.stage y q31) => have q33 := (Transfer.Prog.models_push _
                              (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q4 (q7.run (q11.run (q16.run (q22.run (q30.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ z.f _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q6 _ z.f _ q25 q30))) :); have q34 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _
                              (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q11) q16) q22) q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run
                              (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q6 _ z.f _ q25 q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run
                              (q22.run (q30.run i))))) q35 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run (q30.run i)))) q36 (@Rep.reidx _ q10 _ b.val _ q27 q30) :);
                              have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i =>
                              Shape.prod (q8 (q11.run (q16.run (q22.run (q30.run i))))) (q12 (q16.run (q22.run (q30.run i))))) q35 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17
                              (q22.run (q30.run i))) q39 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q22) q30) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :);
                              have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q42 _ (fun i => Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run (q30.run i))))) (q12 (q16.run (q22.run (q30.run i)))))
                              (q17 (q22.run (q30.run i)))) q33 q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q62 := (fun (q45 : Reidx q30.stage) (q46 : (i : ShelfModel.Sample) → (q4 (q7.run
                              (q11.run (q16.run (q22.run (q30.run (q45.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run (q30.run (q45.run i)))))) (q12 (q16.run (q22.run (q30.run (q45.run i)))))) (q17 (q22.run
                              (q30.run (q45.run i))))) (q47 : Rep q45.stage test q46) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run (q30.run (q45.run i)))))))
                              (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ q25 q30) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form) (fixed Oracle.Form) _ σ _ (fun i => q2
                              (q7.run (q11.run (q16.run (q22.run (q30.run (q45.run i))))))) q50 (Rep.reidx (Rep.reidx q49 q30) q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q11.run
                              (q16.run (q22.run (q30.run (q45.run i)))))) q51 (@Rep.reidx _ q10 _ a.val _ q34 q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run
                              (q30.run (q45.run i))))) q52 (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q27 q30) q45) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.2.g) q10 _ c.val _ (fun i => q17 (q22.run
                              (q30.run (q45.run i)))) q53 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q22) q30) q45) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                              Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (Input.Ore z a) _ x _ (fun i => q23 (q30.run (q45.run i))) q54 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q23 q24 q30) q45) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                              Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) (Input.Ore z b) _ y _ (fun i => q31 (q45.run i)) q55 (@Rep.reidx _ _ _ y q31 q32 q45) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom
                              (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q48 _ test _ q46 q56 q47 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q4 (q7.run (q11.run
                              (q16.run (q22.run (q30.run (q45.run i))))))).roll.Ω) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
                              (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q58 (@Transfer.tr_std q45.stage Type ℝ) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :);
                              have q61 := (@Transfer.Prog.fits q45.stage
                              ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) × (ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom
                              (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.1.1.1.2.roll.Ω → ℝ) (fun ρ i => DFunLike.coe ρ.1.1.1.1.1.1.2 (Frame.feeMap ρ.1.1.1.1.1.1.1.2 (Bundle.prod ρ.1.1.2 ρ.1.2) (ρ.2 i)))
                              (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2)
                              (fun ρ => ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q48 (Transfer.Prog.push
                              ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (fun ρ => Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2)
                              (Input.Ore z b) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (Input.Ore z a)
                              (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape ρ.1.1.1.2.g) q10 (Transfer.Prog.push
                              ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) (fun ρ => Shape ρ.1.2.g) q10
                              (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Oracle.Form) (fixed Oracle.Form) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q6 Transfer.Prog.empty z.f) σ) a.val) b.val) c.val) x) y) test) (Arr
                              (Input.Ω z) (fixed ℝ)) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q11.run (q16.run (q22.run (q30.run (q45.run i))))))⟩, q2 (q7.run (q11.run (q16.run (q22.run (q30.run (q45.run i))))))⟩, q8 (q11.run (q16.run
                              (q22.run (q30.run (q45.run i)))))⟩, q12 (q16.run (q22.run (q30.run (q45.run i))))⟩, q17 (q22.run (q30.run (q45.run i)))⟩, q23 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩, q46 i⟩) q57 q60 :);
                              (Transfer.doneBase q45.stage _ q61 :) :); (Transfer.discharge _ _ q48 _ _ q44 q62 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q29 q63 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q21 q65 :) :);
                              (Transfer.discharge _ _ q10 _ _ q15 q67 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ z.f _ _ (@Transfer.Prog.models_empty _)
                              (@Rep.reidx q1 q6 _ z.f q4 q5 q7))) q68 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q6 _ z.f _ q4
                              (@Transfer.Prog.models_empty q1) q5)) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q72 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.Form) q74 :)
                            exact Transfer.doneClose _ _ q76))
  have ge (i) : g i = Oracle.master.eval (f i) := by
    rw [ev (f i) (by (suffices q0 : ∀ (s : Finset Oracle.Reader) (capture : Frame)
                        (capture_1 capture_2 capture_3 : Shape capture.g) {x : Bundle capture.C capture_1} {y : Bundle capture.C capture_2} {test : capture.roll.Ω → Shape.Hom
                                                                                                                                               (Shape.prod capture_1 capture_2) capture_3}, (∀ (x_1 : Oracle.Reader), x_1 ∈ s ↔ ∃ i, (fun i =>
                        Frame.feeMap capture (Bundle.prod x y) (test i)) i = x_1) → ∀ (i : capture.roll.Ω), (fun i => Frame.feeMap capture (Bundle.prod x y) (test i)) i ∈ s from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q6 := fixed Frame
                         let q10 := Input.shapes z
                         let q25 := Input.Ore z a
                         let q34 := Input.Ore z b
                         let q35 := GermKit.U.standard Type
                         let q45 := Input.Map z (Input.pair z a b) c
                         let q51 := Arr (Input.Ω z) q45
                         let q56 := fixed Oracle.Reader
                         let q68 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q6 Transfer.Prog.empty z.f
                         let q69 := Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (fun ρ =>
                           ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q51 (Transfer.Prog.push
                           ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.1.2) (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q34 (Transfer.Prog.push
                           ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.1.2) q25 (Transfer.Prog.push
                           ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 q68 a.val) b.val) c.val) x) y) test
                         let q70 := Arr (Input.Ω z) q56
                         have q135 := fun (q71 : ShelfModel.Stage) => have q133 := (fun (q72 : ShelfModel.Sample → Frame) (q73 : Rep q71 z.f q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ q72
                           (@Transfer.Prog.models_empty q71) q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q74 :); have q132 := (fun (q76 : Reidx q71) (q77 : (i : ShelfModel.Sample) → Shape (q72
                           (q76.run i)).g) (q78 : Rep q76.stage a.val q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q72 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q73 q76) :);
                           have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q79 :); have q131 := (fun (q81 : Reidx q76.stage) (q82 : (i : ShelfModel.Sample) → Shape (q72 (q76.run (q81.run i))).g)
                           (q83 : Rep q81.stage b.val q82) => have q129 := (fun (q84 : Reidx q81.stage) (q85 : (i : ShelfModel.Sample) → Shape (q72 (q76.run (q81.run (q84.run i)))).g) (q86 : Rep q84.stage c.val q85) =>
                           have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q73 q76) q81) q84 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q72 (q76.run (q81.run (q84.run i))))
                           (@Transfer.Prog.models_empty q84.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q77 (q81.run (q84.run i))) q88 (@Rep.reidx _ q10 _ a.val _
                           (@Rep.reidx _ q10 _ a.val q77 q78 q81) q84) :); have q90 := (@Transfer.Prog.rep_readType q84.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 q68 a.val) (fun i => ⟨⟨PUnit.unit, q72 (q76.run (q81.run (q84.run i)))⟩, q77 (q81.run (q84.run i))⟩) q89 :); have q128 := (fun (q91 : Reidx q84.stage)
                           (q92 : (i : ShelfModel.Sample) → Bundle (q72 (q76.run (q81.run (q84.run (q91.run i))))).C (q77 (q81.run (q84.run (q91.run i))))) (q93 : Rep q91.stage x q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ =>
                           Frame) q6 _ z.f _ (fun i => q72 (q76.run (q81.run (q84.run (q91.run i))))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q87 q91) :); have q95 := (Rep.reidx (@Rep.reidx _ q10 _ b.val q82 q83 q84) q91 :);
                           have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q82 (q84.run (q91.run i))) q94 q95 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q96 :);
                           have q127 := (fun (q98 : Reidx q91.stage) (q99 : (i : ShelfModel.Sample) → Bundle (q72 (q76.run (q81.run (q84.run (q91.run (q98.run i)))))).C (q82 (q84.run (q91.run (q98.run i))))) (q100 : Rep q98.stage y q99) =>
                           have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q72 (q76.run (q81.run (q84.run (q91.run (q98.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q98.stage)
                           (@Transfer.Prog.rep_readType _ _ _ q68 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ z.f _ _ (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ q6 _ z.f _ (Rep.reidx q87 q91) q98))) :);
                           have q102 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q77 q78 q81) q84) q91) q98 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _
                           (fun i => q72 (q76.run (q81.run (q84.run (q91.run (q98.run i)))))) (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ q6 _ z.f _ (Rep.reidx q87 q91) q98) :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
                           Shape ρ.2.g) q10 _ a.val _ (fun i => q77 (q81.run (q84.run (q91.run (q98.run i))))) q103 q102 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q82 (q84.run (q91.run
                           (q98.run i)))) q104 (@Rep.reidx _ q10 _ b.val _ q95 q98) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
                           Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q77 (q81.run (q84.run (q91.run (q98.run i))))) (q82 (q84.run (q91.run (q98.run i))))) q103 q106 :); have q108 := (Transfer.Prog.models_push _
                           (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q85 (q91.run (q98.run i))) q107 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q85 q86 q91) q98) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Shape.Hom ρ.1.2 ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q45 _ (fun i => Shape.Hom (Shape.prod (q77 (q81.run (q84.run (q91.run (q98.run i))))) (q82 (q84.run (q91.run
                           (q98.run i))))) (q85 (q91.run (q98.run i)))) q101 q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q126 := (fun (q112 : Reidx q98.stage)
                           (q113 : (i : ShelfModel.Sample) → (q72 (q76.run (q81.run (q84.run (q91.run (q98.run (q112.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q77 (q81.run (q84.run (q91.run (q98.run (q112.run i)))))) (q82 (q84.run
                           (q91.run (q98.run (q112.run i)))))) (q85 (q91.run (q98.run (q112.run i))))) (q114 : Rep q112.stage test q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q72 (q76.run
                           (q81.run (q84.run (q91.run (q98.run (q112.run i))))))) (@Transfer.Prog.models_empty q112.stage) (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ (Rep.reidx q87 q91) q98) q112) :);
                           have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q77 (q81.run (q84.run (q91.run (q98.run (q112.run i)))))) q115 (Rep.reidx q102 q112) :);
                           have q117 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q82 (q84.run (q91.run (q98.run (q112.run i))))) q116 (@Rep.reidx _ q10 _ b.val _
                           (@Rep.reidx _ q10 _ b.val _ q95 q98) q112) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ c.val _ (fun i => q85 (q91.run (q98.run (q112.run i)))) q117 (@Rep.reidx _ q10 _ c.val _
                           (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q85 q86 q91) q98) q112) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.1.2) q25 _ x _ (fun i => q92 (q98.run
                           (q112.run i))) q118 (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x q92 q93 q98) q112) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q34 _ y _ (fun i => q99 (q112.run i)) q119
                           (@Rep.reidx _ q34 _ y q99 q100 q112) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q51 _ test _ q113 q120 q114 :);
                           have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q72 (q76.run (q81.run (q84.run (q91.run (q98.run (q112.run i))))))).roll.Ω) (@Transfer.Prog.models_empty q112.stage)
                           (@Transfer.Prog.rep_readType _ _ _ q68 _ q115) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q56 _ (fun i => Oracle.Reader) q122 (@Transfer.tr_std q112.stage Type Oracle.Reader) :);
                           have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q125 := (@Transfer.Prog.fits q112.stage
                           ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × (ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom
                           (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.1.1.2.roll.Ω → Oracle.Reader) (fun ρ i => Frame.feeMap ρ.1.1.1.1.1.1.2 (Bundle.prod ρ.1.1.2 ρ.1.2) (ρ.2 i)) q69 q70 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q72
                           (q76.run (q81.run (q84.run (q91.run (q98.run (q112.run i))))))⟩, q77 (q81.run (q84.run (q91.run (q98.run (q112.run i)))))⟩, q82 (q84.run (q91.run (q98.run (q112.run i))))⟩, q85 (q91.run (q98.run
                           (q112.run i)))⟩, q92 (q98.run (q112.run i))⟩, q99 (q112.run i)⟩, q113 i⟩) q121 q124 :); (Transfer.doneBase q112.stage _ q125 :) :); (Transfer.discharge _ _ q51 _ _ q111 q126 :) :);
                           (Transfer.discharge _ _ q34 _ _ q97 q127 :) :); (Transfer.discharge _ _ q25 _ _ q90 q128 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ q68 _ (@Transfer.Prog.models_push _
                           (PUnit.{1}) _ q6 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q6 _ z.f _ (Rep.reidx q73 q76) q81))) q129 :) :); (Transfer.discharge _ _ q10 _ _ q80 q131 :) :);
                           (Transfer.discharge _ _ q10 _ _ q75 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type 2) Frame) q133 :)
                         have q136 := Transfer.doneClose _ _ q135
                         let q137 := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × (ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom
                           (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.1.1.2.roll.Ω → Oracle.Reader) (fun ρ i => Frame.feeMap ρ.1.1.1.1.1.1.2 (Bundle.prod ρ.1.1.2 ρ.1.2) (ρ.2 i)) q69 q70 q136
                         let q196 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 q68 (Input.pair z a b).val) c.val
                         have q231 := fun (q1 : ShelfModel.Stage) => have q229 := (fun (q2 : ShelfModel.Sample → Finset Oracle.Reader) (q3 : Rep q1 s q2) => have q227 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) =>
                           have q225 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Shape (q4 (q7.run i)).g) (q9 : Rep q7.stage a.val q8) => have q223 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Shape (q4
                           (q7.run (q11.run i))).g) (q13 : Rep q11.stage b.val q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                           (Rep.reidx (Rep.reidx q5 q7) q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q14 :); have q222 := (fun (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → Shape (q4 (q7.run
                           (q11.run (q16.run i)))).g) (q18 : Rep q16.stage c.val q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run i))))
                           (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q11) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run i))) q19
                           (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q11) q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q20 :); have q221 := (fun (q22 : Reidx q16.stage)
                           (q23 : (i : ShelfModel.Sample) → Bundle (q4 (q7.run (q11.run (q16.run (q22.run i))))).C (q8 (q11.run (q16.run (q22.run i))))) (q24 : Rep q22.stage x q23) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
                           (Rep.reidx q5 q7) q11) q16) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q26 :);
                           have q28 := (Rep.reidx (@Rep.reidx _ q10 _ b.val q12 q13 q16) q22 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run i))) q27 q28 :);
                           have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q29 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q16) q22 :); have q220 := (fun (q31 : Reidx q22.stage)
                           (q32 : (i : ShelfModel.Sample) → Bundle (q4 (q7.run (q11.run (q16.run (q22.run (q31.run i)))))).C (q12 (q16.run (q22.run (q31.run i))))) (q33 : Rep q31.stage y q32) => have q36 := (Transfer.Prog.models_push _
                           (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q4 (q7.run (q11.run (q16.run (q22.run (q31.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ z.f _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q6 _ z.f _ q26 q31))) :); have q37 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _
                           (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q11) q16) q22) q31 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run
                           (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q6 _ z.f _ q26 q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run (q22.run
                           (q31.run i))))) q38 q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run (q31.run i)))) q39 (@Rep.reidx _ q10 _ b.val _ q28 q31) :);
                           have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i =>
                           Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run i))))) (q12 (q16.run (q22.run (q31.run i))))) q38 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17 (q22.run
                           (q31.run i))) q42 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q22) q31) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q43 :);
                           have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q45 _ (fun i => Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run i))))) (q12 (q16.run (q22.run (q31.run i))))) (q17 (q22.run
                           (q31.run i)))) q36 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q219 := (fun (q48 : Reidx q31.stage) (q49 : (i : ShelfModel.Sample) → (q4 (q7.run (q11.run (q16.run
                           (q22.run (q31.run (q48.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run i)))))) (q12 (q16.run (q22.run (q31.run (q48.run i)))))) (q17 (q22.run (q31.run (q48.run i)))))
                           (q50 : Rep q48.stage test q49) => have q158 := (fun (q52 : Hy Oracle.Reader) (q53 : Reidx q48.stage) (q54 : ShelfModel.Sample → Oracle.Reader) (q55 : Rep q53.stage q52 q54) => have q58 := (Rep.reidx (Rep.reidx
                           (Rep.reidx q57 q31) q48) q53 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Finset Oracle.Reader) (fixed (Finset Oracle.Reader)) _ s _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run
                           (q53.run i)))))))) (@Transfer.Prog.models_empty q53.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Reader) q56 _ q52 _ q54 q59 q55 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                           ρ.2 ∈ ρ.1.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q53.run i))))))))
                           (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ q26 q31) q48) q53) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q62 :);
                           have q146 := (Rep.reidx (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q22) q31) q48) q53 :); have q156 := (fun (q64 : NSA.Obj.El (Input.Ω z)) (q65 : Reidx q53.stage)
                           (q66 : (i : ShelfModel.Sample) → (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q53.run (q65.run i))))))))).roll.Ω) (q67 : Rep q65.stage q64 q66) => have q138 := (Rep.reidx (@Rep.reidx _ q6 _ z.f _
                           (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ q26 q31) q48) q53) q65 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run
                           (q53.run (q65.run i))))))))) (@Transfer.Prog.models_empty q65.stage) q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q35 _ (Input.Ω z) _ (fun i => (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q53.run (q65.run i))))))))).roll.Ω) (@Transfer.Prog.models_empty q65.stage) q140 :);
                           have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q56 _ (fun i => Oracle.Reader) q141 (@Transfer.tr_std q65.stage Type Oracle.Reader) :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
                           Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q53.run (q65.run i)))))))) q139 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _
                           (@Rep.reidx _ q10 _ a.val _ q37 q48) q53) q65) :); have q144 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q28 q31) q48) q53) q65 :);
                           have q145 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run (q31.run (q48.run (q53.run (q65.run i))))))) q143 q144 :); have q147 := (Transfer.Prog.models_push _
                           (fun ρ => Shape ρ.1.1.2.g) q10 _ c.val _ (fun i => q17 (q22.run (q31.run (q48.run (q53.run (q65.run i)))))) q145 (Rep.reidx q146 q65) :); have q148 := (Rep.reidx (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x _
                           (@Rep.reidx _ q25 _ x q23 q24 q31) q48) q53) q65 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.1.2) q25 _ x _ (fun i => q23 (q31.run (q48.run (q53.run (q65.run i))))) q147 q148 :);
                           have q150 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q34 _ y _ (fun i => q32 (q48.run (q53.run (q65.run i)))) q149 (@Rep.reidx _ q34 _ y _ (@Rep.reidx _ q34 _ y _
                           (@Rep.reidx _ q34 _ y q32 q33 q48) q53) q65) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q51 _ test _ (fun i => q49 (q53.run
                           (q65.run i))) q150 (@Rep.reidx _ q51 _ test _ (@Rep.reidx _ q51 _ test q49 q50 q53) q65) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q70 _ q137 _ (fun i i_1 => Frame.feeMap (q4 (q7.run
                           (q11.run (q16.run (q22.run (q31.run (q48.run (q53.run (q65.run i))))))))) (Bundle.prod (q23 (q31.run (q48.run (q53.run (q65.run i))))) (q32 (q48.run (q53.run (q65.run i))))) (q49 (q53.run (q65.run i)) i_1)) q142
                           (Transfer.Prog.rep_read _ _ _ _ _ q136 _ q151) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ q64 _ q66 q152 q67 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                           (Input.Ω z) q56 q137 q64) _ q153 :); (Transfer.tr_eq _ _ (ieval q137 q64) _ _ _ q154 (Rep.reidx q55 q65) :) :); have q157 := (@Transfer.tr_ex q53.stage (Input.Ω z) (fun i => (q4 (q7.run (q11.run (q16.run (q22.run
                           (q31.run (q48.run (q53.run i)))))))).roll.Ω) (fun i => ieval q137 i = q52) (fun i i_1 => Frame.feeMap (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q53.run i)))))))) (Bundle.prod (q23 (q31.run (q48.run
                           (q53.run i)))) (q32 (q48.run (q53.run i)))) (q49 (q53.run i) i_1) = q54 i) q63 q156 :); (Transfer.tr_iff _ _ _ _ q61 q157 :) :); have q159 := (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp
                           ((_ : (_ : PUnit.{1}) × Finset Oracle.Reader) × Oracle.Reader) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Oracle.Reader) (fun ρ => Oracle.Reader) q56
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Oracle.Reader) (fixed (Finset Oracle.Reader)) Transfer.Prog.empty s) x) ↔ ∃ i, ieval q137 i = x) (fun i x => x ∈ q2 (q7.run (q11.run (q16.run (q22.run (q31.run
                           (q48.run i)))))) ↔ ∃ i_1, Frame.feeMap (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run i))))))) (Bundle.prod (q23 (q31.run (q48.run i))) (q32 (q48.run i))) (q49 i i_1) = x)
                           (@Transfer.tr_std q48.stage Type Oracle.Reader) q158 :); have q218 := (fun (q160 : Reidx q48.stage) (q161 : ∀ (i : ShelfModel.Sample) (x : Oracle.Reader), x ∈ q2 (q7.run (q11.run (q16.run (q22.run (q31.run
                           (q48.run (q160.run i))))))) ↔ ∃ i_1, Frame.feeMap (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run i)))))))) (Bundle.prod (q23 (q31.run (q48.run (q160.run i)))) (q32 (q48.run (q160.run i)))) (q49
                           (q160.run i) i_1) = x) => have q162 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run i))))))))
                           (@Transfer.Prog.models_empty q160.stage) (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ q26 q31) q48) q160) :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.2.roll.Ω) _ _ q162 :); have q187 := (Rep.reidx (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q22) q31) q48) q160 :); have q217 := (fun (q164 : Reidx q160.stage)
                           (q165 : (i : ShelfModel.Sample) → (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run i))))))))).roll.Ω) (q166 : Rep q164.stage i q165) => have q167 := (Rep.reidx (@Rep.reidx _ q6 _ z.f _
                           (@Rep.reidx _ q6 _ z.f _ (@Rep.reidx _ q6 _ z.f _ q26 q31) q48) q160) q164 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run (q31.run
                           (q48.run (q160.run (q164.run i))))))))) (@Transfer.Prog.models_empty q164.stage) q167 :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q168 :); have q170 := (Transfer.Prog.models_push _
                           (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run i))))))))).roll.Ω) (@Transfer.Prog.models_empty q164.stage) q169 :);
                           have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q164.stage) (@Transfer.tr_std q164.stage Type Oracle.World) :);
                           have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ (fixed ℝ) _ (fun i => ℝ) q171 (@Transfer.tr_std q164.stage Type ℝ) :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q172 :);
                           have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ Oracle.Read _ (fun i => Oracle.World → ℝ) q170 q173 :); have q183 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _
                           (@Rep.reidx _ q10 _ b.val _ q28 q31) q48) q160) q164 :); have q189 := (Rep.reidx (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x q23 q24 q31) q48) q160) q164 :); have q206 := (fun
                           (q175 : NSA.Obj.El (Input.Ω z)) (q176 : Reidx q164.stage) (q177 : (i : ShelfModel.Sample) → (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i)))))))))).roll.Ω)
                           (q178 : Rep q176.stage q175 q177) => have q179 := (@Input.feeMap._proof_1 z (Input.pair z a b) c (Input.prodOre z x y) (ieval test q175) :); have q180 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _
                           (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ q37 q48) q160) q164) q176 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Frame) q6 _ z.f _ (fun i => q4 (q7.run (q11.run (q16.run (q22.run (q31.run
                           (q48.run (q160.run (q164.run (q176.run i)))))))))) (@Transfer.Prog.models_empty q176.stage) (@Rep.reidx _ q6 _ z.f _ q167 q176) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _
                           (fun i => q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) q181 q180 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12
                           (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i)))))))) q182 (Rep.reidx q183 q176) :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q184 :);
                           have q186 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) (q12
                           (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) q181 q185 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17 (q22.run (q31.run (q48.run
                           (q160.run (q164.run (q176.run i))))))) q186 (Rep.reidx (Rep.reidx q187 q164) q176) :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run (q22.run
                           (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) q181 q180 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run (q31.run (q48.run (q160.run
                           (q164.run (q176.run i)))))))) q190 (Rep.reidx q183 q176) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) q25 _ x _ (fun i => q23 (q31.run (q48.run (q160.run (q164.run
                           (q176.run i)))))) q191 (Rep.reidx q189 q176) :); have q193 := (Rep.reidx (@Rep.reidx _ q34 _ y _ (@Rep.reidx _ q34 _ y _ (@Rep.reidx _ q34 _ y q32 q33 q48) q160) q164) q176 :);
                           have q194 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q34 _ y _ (fun i => q32 (q48.run (q160.run (q164.run (q176.run i))))) q192 q193 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@Input.prodOre._proof_2 z a b x y) _ q194 :); have q197 := (@Transfer.Prog.models_push q176.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z
                           (Input.pair z a b)) q196 (Input.prodOre z x y) (fun i => ⟨⟨⟨PUnit.unit, q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i)))))))))⟩, Shape.prod (q8 (q11.run (q16.run (q22.run
                           (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) (q12 (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))⟩, q17 (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))⟩)
                           (fun i => Bundle.prod (q23 (q31.run (q48.run (q160.run (q164.run (q176.run i)))))) (q32 (q48.run (q160.run (q164.run (q176.run i)))))) q188 q195 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _
                           (Input.Ω z) _ (fun i => (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i)))))))))).roll.Ω) (@Transfer.Prog.models_empty q176.stage)
                           (@Transfer.Prog.rep_readType _ _ _ q68 _ q181) :); have q199 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q188 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q45 _
                           (fun i => Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) (q12 (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) (q17
                           (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i)))))))) q198 q199 :); have q201 := (Rep.reidx (@Rep.reidx _ q51 _ test _ (@Rep.reidx _ q51 _ test q49 q50 q160) q164) q176 :);
                           have q202 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q51 _ test _ (fun i => q49 (q160.run (q164.run (q176.run i)))) q200 q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                           (Input.Ω z) _ q175 _ q177 q202 q178 :); have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.Ω z) q45 test q175) _ q203 :); have q205 := (@Transfer.Prog.models_push q176.stage
                           ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q45 (Transfer.Prog.push
                           ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z (Input.pair z a b)) q196 (Input.prodOre z x y)) (ieval test q175) (fun i => ⟨⟨⟨⟨PUnit.unit, q4
                           (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i)))))))))⟩, Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))) (q12 (q16.run
                           (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))))⟩, q17 (q22.run (q31.run (q48.run (q160.run (q164.run (q176.run i))))))⟩, Bundle.prod (q23 (q31.run (q48.run (q160.run (q164.run (q176.run i))))))
                           (q32 (q48.run (q160.run (q164.run (q176.run i)))))⟩) (fun i => q49 (q160.run (q164.run (q176.run i))) (q177 i)) q197 q204 :); (Transfer.Prog.rep_read _ _ _ _ _ q179 _ q205 :) :); have q207 := (opack_rep
                           (Input.Ω z) Oracle.Read (fun i => Input.feeMap z (Input.prodOre z x y) (ieval test i)) _ _ (fun i i_1 => Frame.feeMap (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run i)))))))))
                           (Bundle.prod (q23 (q31.run (q48.run (q160.run (q164.run i))))) (q32 (q48.run (q160.run (q164.run i))))) (q49 (q160.run (q164.run i)) i_1)) q169 q173 q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.2 → ρ.2) (Arr (Input.Ω z) Oracle.Read) _ f _ (fun i i_1 => Frame.feeMap (q4 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run i))))))))) (Bundle.prod (q23 (q31.run (q48.run (q160.run
                           (q164.run i))))) (q32 (q48.run (q160.run (q164.run i))))) (q49 (q160.run (q164.run i)) i_1)) q174 q207 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ i _ q165 q208 q166 :);
                           have q210 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.Ω z) Oracle.Read f i) _ q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Finset Oracle.Reader) (fixed
                           (Finset Oracle.Reader)) _ s _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q160.run (q164.run i))))))))) (@Transfer.Prog.models_empty q164.stage) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _
                           (Rep.reidx (Rep.reidx q57 q31) q48) q160) q164) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Oracle.Read _ (ieval f i) _ (fun i => Frame.feeMap (q4 (q7.run (q11.run (q16.run (q22.run
                           (q31.run (q48.run (q160.run (q164.run i))))))))) (Bundle.prod (q23 (q31.run (q48.run (q160.run (q164.run i))))) (q32 (q48.run (q160.run (q164.run i))))) (q49 (q160.run (q164.run i)) (q165 i))) q211 q210 :);
                           have q213 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q212 :); have q215 := (fun (q214 : ShelfModel.Sample) => q0 _ _ _ _ _ (q161 (q164.run q214)) (q165 q214) :); (Transfer.doneBase q164.stage _
                           (Transfer.finish _ _ q213 q215) :) :); (Transfer.discharge _ _ (Input.Ω z) _ _ q163 q217 :) :); (Transfer.dischargeProof _ _ _ mem _ q159 q218 :) :); (Transfer.discharge _ _ q51 _ _ q47 q219 :) :);
                           (Transfer.discharge _ _ q34 _ _ q30 q220 :) :); (Transfer.discharge _ _ q25 _ _ q21 q221 :) :); (Transfer.discharge _ _ q10 _ _ q15 q222 :) :); (Transfer.discharge _ _ q10 _ _
                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q6 _ z.f q4 q5 q7))) q223 :) :); (Transfer.discharge _ _ q10 _ _
                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q6 _ z.f _ q4 (@Transfer.Prog.models_empty q1) q5)) q225 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                           (Type 2) Frame) q227 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Oracle.Reader)) q229 :)
                         exact Transfer.doneClose _ _ q231); clear y test upper hy x hx cert f s hs mem ev g i; intro s capture capture capture capture x y test mem i); exact (mem _).mpr ⟨i,rfl⟩)]
    (suffices q0 : ∀ (capture : Frame) (σ : Oracle.Form)
       (capture_1 capture_2 capture_3 : Shape capture.g) {x : Bundle capture.C capture_1} {y : Bundle capture.C capture_2} {test : capture.roll.Ω → Shape.Hom (Shape.prod capture_1 capture_2) capture_3} (i : capture.roll.Ω), (fun i =>
       DFunLike.coe σ ((fun i => Frame.feeMap capture (Bundle.prod x y) (test i)) i)) i = DFunLike.coe σ ((fun i => Frame.feeMap capture (Bundle.prod x y) (test i)) i) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q10 := Input.shapes z
        let q25 := Input.Ore z a
        let q34 := Input.Ore z b
        let q35 := GermKit.U.standard Type
        let q45 := Input.Map z (Input.pair z a b) c
        let q51 := Arr (Input.Ω z) q45
        let q57 := fixed ℝ
        let q119 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        have q133 := fun (q62 : ShelfModel.Stage) => have q131 := (fun (q63 : ShelfModel.Sample → Oracle.Form) (q64 : Rep q62 σ q63) => have q129 := (fun (q65 : ShelfModel.Sample → Frame) (q66 : Rep q62 z.f q65) => have q127 := (fun
          (q67 : Reidx q62) (q68 : (i : ShelfModel.Sample) → Shape (q65 (q67.run i)).g) (q69 : Rep q67.stage a.val q68) => have q125 := (fun (q70 : Reidx q67.stage) (q71 : (i : ShelfModel.Sample) → Shape (q65 (q67.run (q70.run i))).g)
          (q72 : Rep q70.stage b.val q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q67.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q66 q67) q70) :);
          have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q73 :); have q124 := (fun (q75 : Reidx q70.stage) (q76 : (i : ShelfModel.Sample) → Shape (q65 (q67.run (q70.run (q75.run i)))).g)
          (q77 : Rep q75.stage c.val q76) => have q78 := (Rep.reidx (Rep.reidx (Rep.reidx q66 q67) q70) q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q67.run (q70.run (q75.run i))))
          (@Transfer.Prog.models_empty q75.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q68 (q70.run (q75.run i))) q79 (@Rep.reidx _ q10 _ a.val _
          (@Rep.reidx _ q10 _ a.val q68 q69 q70) q75) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q80 :); have q106 := (Rep.reidx (Rep.reidx (Rep.reidx q64 q67) q70) q75 :); have q123 := (fun
          (q82 : Reidx q75.stage) (q83 : (i : ShelfModel.Sample) → Bundle (q65 (q67.run (q70.run (q75.run (q82.run i))))).C (q68 (q70.run (q75.run (q82.run i))))) (q84 : Rep q82.stage x q83) => have q85 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q67.run (q70.run (q75.run (q82.run i))))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q78 q82) :); have q86 := (Rep.reidx (@Rep.reidx _ q10 _ b.val q71 q72 q75) q82 :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q71 (q75.run (q82.run i))) q85 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q87 :); have q122 := (fun
          (q89 : Reidx q82.stage) (q90 : (i : ShelfModel.Sample) → Bundle (q65 (q67.run (q70.run (q75.run (q82.run (q89.run i)))))).C (q71 (q75.run (q82.run (q89.run i))))) (q91 : Rep q89.stage y q90) =>
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q65 (q67.run (q70.run (q75.run (q82.run (q89.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q89.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q89.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q78 q82) q89))) :); have q93 := (Rep.reidx
          (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q68 q69 q70) q75) q82) q89 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q67.run (q70.run (q75.run
          (q82.run (q89.run i)))))) (@Transfer.Prog.models_empty q89.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q78 q82) q89) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q68 (q70.run (q75.run
          (q82.run (q89.run i))))) q94 q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q71 (q75.run (q82.run (q89.run i)))) q95 (@Rep.reidx _ q10 _ b.val _ q86 q89) :);
          have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q68 (q70.run
          (q75.run (q82.run (q89.run i))))) (q71 (q75.run (q82.run (q89.run i))))) q94 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q76 (q82.run (q89.run i))) q98
          (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q76 q77 q82) q89) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q35 _ q45 _ (fun i => Shape.Hom (Shape.prod (q68 (q70.run (q75.run (q82.run (q89.run i))))) (q71 (q75.run (q82.run (q89.run i))))) (q76 (q82.run (q89.run i)))) q92 q100 :); have q102 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q121 := (fun (q103 : Reidx q89.stage) (q104 : (i : ShelfModel.Sample) → (q65 (q67.run (q70.run (q75.run (q82.run (q89.run (q103.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q68 (q70.run
          (q75.run (q82.run (q89.run (q103.run i)))))) (q71 (q75.run (q82.run (q89.run (q103.run i)))))) (q76 (q82.run (q89.run (q103.run i))))) (q105 : Rep q103.stage test q104) => have q107 := (Rep.reidx (Rep.reidx
          (Rep.reidx q106 q82) q89) q103 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q67.run (q70.run (q75.run (q82.run (q89.run (q103.run i))))))) (@Transfer.Prog.models_empty q103.stage)
          (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q78 q82) q89) q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form) (fixed Oracle.Form) _ σ _ (fun i => q63 (q67.run (q70.run (q75.run (q82.run
          (q89.run (q103.run i))))))) q108 q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q68 (q70.run (q75.run (q82.run (q89.run (q103.run i)))))) q109
          (@Rep.reidx _ q10 _ a.val _ q93 q103) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ b.val _ (fun i => q71 (q75.run (q82.run (q89.run (q103.run i))))) q110 (@Rep.reidx _ q10 _ b.val _
          (@Rep.reidx _ q10 _ b.val _ q86 q89) q103) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.2.g) q10 _ c.val _ (fun i => q76 (q82.run (q89.run (q103.run i)))) q111 (@Rep.reidx _ q10 _ c.val _
          (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q76 q77 q82) q89) q103) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q25 _ x _ (fun i => q83 (q89.run (q103.run i))) q112
          (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x q83 q84 q89) q103) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) q34 _ y _ (fun i => q90 (q103.run i)) q113
          (@Rep.reidx _ q34 _ y q90 q91 q103) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q51 _ test _ q104 q114 q105 :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q65 (q67.run (q70.run (q75.run (q82.run (q89.run (q103.run i))))))).roll.Ω) (@Transfer.Prog.models_empty q103.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q108) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q57 _ (fun i => ℝ) q116 (@Transfer.tr_std q103.stage Type ℝ) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q117 :); have q120 := (@Transfer.Prog.fits q103.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) × (ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom
          (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.1.1.1.2.roll.Ω → ℝ) (fun ρ i => DFunLike.coe ρ.1.1.1.1.1.1.2 (Frame.feeMap ρ.1.1.1.1.1.1.1.2 (Bundle.prod ρ.1.1.2 ρ.1.2) (ρ.2 i))) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) (fun ρ =>
          ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q51 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (fun ρ => Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) q34 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q25 (Transfer.Prog.push
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape ρ.1.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) (fun ρ =>
          Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Oracle.Form)
          (fixed Oracle.Form) q119 σ) a.val) b.val) c.val) x) y) test) (Arr (Input.Ω z) q57) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q65 (q67.run (q70.run (q75.run (q82.run (q89.run (q103.run i))))))⟩, q63 (q67.run (q70.run (q75.run (q82.run (q89.run
          (q103.run i))))))⟩, q68 (q70.run (q75.run (q82.run (q89.run (q103.run i)))))⟩, q71 (q75.run (q82.run (q89.run (q103.run i))))⟩, q76 (q82.run (q89.run (q103.run i)))⟩, q83 (q89.run (q103.run i))⟩, q90
          (q103.run i)⟩, q104 i⟩) q115 q118 :); (Transfer.doneBase q103.stage _ q120 :) :); (Transfer.discharge _ _ q51 _ _ q102 q121 :) :); (Transfer.discharge _ _ q34 _ _ q88 q122 :) :); (Transfer.discharge _ _ q25 _ _ q81 q123 :) :);
          (Transfer.discharge _ _ q10 _ _ q74 q124 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q62 q4 _ z.f q65 q66 q67))) q125 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q62 _ _ _ _ (@Transfer.Prog.models_push q62 (PUnit.{1}) _ q4 _ z.f _ q65
          (@Transfer.Prog.models_empty q62) q66)) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 2) Frame) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type Oracle.Form) q131 :)
        have q163 := fun (q148 : ShelfModel.Stage) => have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q148) (@Transfer.tr_std q148 Type Oracle.World) :);
          have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q57 _ (fun i => ℝ) q151 (@Transfer.tr_std q148 Type ℝ) :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q152 :); have q161 := (fun
          (q149 : ShelfModel.Sample → Oracle.Form) (q150 : Rep q148 σ q149) => have q156 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form) (fixed Oracle.Form) _ σ _ q149 (@Transfer.Prog.models_empty q148) q150 :); have q159 := (fun
          (q154 : ShelfModel.Sample → Oracle.World → ℝ) (q155 : Rep q148 (ieval f i) q154) => have q157 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Oracle.Read _ (ieval f i) _ q154 q156 q155 :);
          have q158 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ q57 _ q157 (@Transfer.tr_std q148 Type ℝ) :); (Transfer.doneBase q148 _ q158 :) :); (Transfer.dischargeFixed _ _ Oracle.Read _ _ q153 q159 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 Type Oracle.Form) q161 :)
        let q187 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 q119 (Input.pair z a b).val) c.val
        have q226 := fun (q1 : ShelfModel.Stage) => have q224 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q222 := (fun (q5 : ShelfModel.Sample → Oracle.Form) (q6 : Rep q1 σ q5) => have q220 := (fun (q7 : Reidx q1)
          (q8 : (i : ShelfModel.Sample) → Shape (q2 (q7.run i)).g) (q9 : Rep q7.stage a.val q8) => have q218 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Shape (q2 (q7.run (q11.run i))).g)
          (q13 : Rep q11.stage b.val q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q14 :); have q217 := (fun (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → Shape (q2 (q7.run (q11.run (q16.run i)))).g)
          (q18 : Rep q16.stage c.val q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q7.run (q11.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q7) q11) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run i))) q19 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q11) q16) :);
          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q20 :); have q216 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Bundle (q2 (q7.run (q11.run (q16.run (q22.run i))))).C (q8 (q11.run
          (q16.run (q22.run i))))) (q24 : Rep q22.stage x q23) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q16) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q7.run
          (q11.run (q16.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q10 _ b.val q12 q13 q16) q22 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _
          (fun i => q12 (q16.run (q22.run i))) q27 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q29 :); have q134 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q11) q16) q22 :);
          have q215 := (fun (q31 : Reidx q22.stage) (q32 : (i : ShelfModel.Sample) → Bundle (q2 (q7.run (q11.run (q16.run (q22.run (q31.run i)))))).C (q12 (q16.run (q22.run (q31.run i))))) (q33 : Rep q31.stage y q32) =>
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q2 (q7.run (q11.run (q16.run (q22.run (q31.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ z.f _ q26 q31))) :); have q37 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _
          (@Rep.reidx _ q10 _ a.val q8 q9 q11) q16) q22) q31 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage)
          (@Rep.reidx _ q4 _ z.f _ q26 q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run (q22.run (q31.run i))))) q38 q37 :); have q40 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run (q31.run i)))) q39 (@Rep.reidx _ q10 _ b.val _ q28 q31) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run i))))) (q12 (q16.run (q22.run (q31.run i))))) q38 q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17 (q22.run (q31.run i))) q42 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q22) q31) :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q45 _ (fun i => Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run
          (q31.run i))))) (q12 (q16.run (q22.run (q31.run i))))) (q17 (q22.run (q31.run i)))) q36 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q214 := (fun (q48 : Reidx q31.stage)
          (q49 : (i : ShelfModel.Sample) → (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run i)))))) (q12 (q16.run (q22.run (q31.run
          (q48.run i)))))) (q17 (q22.run (q31.run (q48.run i))))) (q50 : Rep q48.stage test q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q31.run
          (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q31) q48) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q52 :); have q213 := (fun
          (q54 : Reidx q48.stage) (q55 : (i : ShelfModel.Sample) → (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i)))))))).roll.Ω) (q56 : Rep q54.stage i q55) => have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i)))))))) (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _
          (@Rep.reidx _ q4 _ z.f _ q26 q31) q48) q54) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ (Input.Ω z) _ (fun i => (q2 (q7.run
          (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i)))))))).roll.Ω) (@Transfer.Prog.models_empty q54.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q57 _ (fun i => ℝ) q60
          (@Transfer.tr_std q54.stage Type ℝ) :); have q135 := (Rep.reidx (Rep.reidx (Rep.reidx q134 q31) q48) q54 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form) (fixed Oracle.Form) _ σ _ (fun i => q5 (q7.run (q11.run
          (q16.run (q22.run (q31.run (q48.run (q54.run i)))))))) q58 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i))))))) q136
          (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ q37 q48) q54) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run (q31.run (q48.run (q54.run i)))))) q137
          (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q28 q31) q48) q54) :); have q139 := (Rep.reidx (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _
          (@Rep.reidx _ q10 _ c.val q17 q18 q22) q31) q48) q54 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.2.g) q10 _ c.val _ (fun i => q17 (q22.run (q31.run (q48.run (q54.run i))))) q138 q139 :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q25 _ x _ (fun i => q23 (q31.run (q48.run (q54.run i)))) q140 (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x _
          (@Rep.reidx _ q25 _ x q23 q24 q31) q48) q54) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) q34 _ y _ (fun i => q32 (q48.run (q54.run i))) q141 (@Rep.reidx _ q34 _ y _
          (@Rep.reidx _ q34 _ y q32 q33 q48) q54) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q51 _ test _ (fun i => q49 (q54.run i)) q142
          (@Rep.reidx _ q51 _ test q49 q50 q54) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q133) _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.Ω z) q57) _ g _
          (fun i i_1 => DFunLike.coe (q5 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i)))))))) (Frame.feeMap (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i)))))))) (Bundle.prod (q23 (q31.run (q48.run
          (q54.run i)))) (q32 (q48.run (q54.run i)))) (q49 (q54.run i) i_1))) q61 q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ i _ q55 q145 q56 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (Input.Ω z) q57 g i) _ q146 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q54.stage)
          (@Transfer.tr_std q54.stage Type Oracle.World) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q57 _ (fun i => ℝ) q164 (@Transfer.tr_std q54.stage Type ℝ) :); have q166 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ Oracle.Read _ (fun i => Oracle.World → ℝ) q60 q166 :); have q197 := (fun (q168 : NSA.Obj.El (Input.Ω z)) (q169 : Reidx q54.stage)
          (q170 : (i : ShelfModel.Sample) → (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i))))))))).roll.Ω) (q171 : Rep q169.stage q168 q170) => have q172 := (@Input.feeMap._proof_1 z (Input.pair z a b) c
          (Input.prodOre z x y) (ieval test q168) :); have q173 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q31) q48) q54) q169 :); have q174 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i))))))))) (@Transfer.Prog.models_empty q169.stage) q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))) q174 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ q37 q48) q54) q169) :);
          have q176 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q28 q31) q48) q54) q169 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12
          (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i))))))) q175 q176 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))) (q12 (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))) q174 q178 :);
          have q180 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17 (q22.run (q31.run (q48.run (q54.run (q169.run i)))))) q179 (@Rep.reidx _ q10 _ c.val _ q139 q169) :);
          have q181 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))) q174 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _
          (@Rep.reidx _ q10 _ a.val _ q37 q48) q54) q169) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q12 (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i))))))) q181 q176 :);
          have q183 := (Rep.reidx (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x q23 q24 q31) q48) q54) q169 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) q25 _ x _ (fun i => q23
          (q31.run (q48.run (q54.run (q169.run i))))) q182 q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q34 _ y _ (fun i => q32 (q48.run (q54.run (q169.run i)))) q184 (@Rep.reidx _ q34 _ y _
          (@Rep.reidx _ q34 _ y _ (@Rep.reidx _ q34 _ y q32 q33 q48) q54) q169) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2 z a b x y) _ q185 :); have q188 := (@Transfer.Prog.models_push q169.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z (Input.pair z a b)) q187 (Input.prodOre z x y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q16.run (q22.run
          (q31.run (q48.run (q54.run (q169.run i))))))))⟩, Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))) (q12 (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))⟩, q17 (q22.run (q31.run
          (q48.run (q54.run (q169.run i)))))⟩) (fun i => Bundle.prod (q23 (q31.run (q48.run (q54.run (q169.run i))))) (q32 (q48.run (q54.run (q169.run i))))) q180 q186 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _
          (Input.Ω z) _ (fun i => (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i))))))))).roll.Ω) (@Transfer.Prog.models_empty q169.stage) (@Transfer.Prog.rep_readType _ _ _ q119 _ q174) :);
          have q190 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q180 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q35 _ q45 _ (fun i => Shape.Hom (Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run
          (q48.run (q54.run (q169.run i)))))))) (q12 (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))) (q17 (q22.run (q31.run (q48.run (q54.run (q169.run i))))))) q189 q190 :); have q192 := (Rep.reidx
          (@Rep.reidx _ q51 _ test q49 q50 q54) q169 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q51 _ test _ (fun i => q49 (q54.run (q169.run i))) q191 q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) (Input.Ω z) _ q168 _ q170 q193 q171 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.Ω z) q45 test q168) _ q194 :); have q196 := (@Transfer.Prog.models_push q169.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q45 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
          (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z (Input.pair z a b)) q187 (Input.prodOre z x y)) (ieval test q168) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run
          (q169.run i))))))))⟩, Shape.prod (q8 (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))) (q12 (q16.run (q22.run (q31.run (q48.run (q54.run (q169.run i)))))))⟩, q17 (q22.run (q31.run (q48.run (q54.run
          (q169.run i)))))⟩, Bundle.prod (q23 (q31.run (q48.run (q54.run (q169.run i))))) (q32 (q48.run (q54.run (q169.run i))))⟩) (fun i => q49 (q54.run (q169.run i)) (q170 i)) q188 q195 :);
          (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q196 :) :); have q198 := (opack_rep (Input.Ω z) Oracle.Read (fun i => Input.feeMap z (Input.prodOre z x y) (ieval test i)) _ _ (fun i i_1 => Frame.feeMap (q2 (q7.run (q11.run (q16.run
          (q22.run (q31.run (q48.run (q54.run i)))))))) (Bundle.prod (q23 (q31.run (q48.run (q54.run i)))) (q32 (q48.run (q54.run i)))) (q49 (q54.run i) i_1)) q59 q166 q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr (Input.Ω z) Oracle.Read) _ f _ (fun i i_1 => Frame.feeMap (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i)))))))) (Bundle.prod (q23 (q31.run (q48.run (q54.run i)))) (q32 (q48.run
          (q54.run i)))) (q49 (q54.run i) i_1)) q167 q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ i _ q55 q199 q56 :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (Input.Ω z) Oracle.Read f i) _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form) (fixed Oracle.Form) _ σ _ (fun i => q5 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run i))))))))
          (@Transfer.Prog.models_empty q54.stage) q135 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World → ℝ) Oracle.Read _ (ieval f i) _ (fun i => Frame.feeMap (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run
          (q54.run i)))))))) (Bundle.prod (q23 (q31.run (q48.run (q54.run i)))) (q32 (q48.run (q54.run i)))) (q49 (q54.run i) (q55 i))) q202 q201 :); have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q163) _ q203 :);
          have q211 : (∀ (q205 : ShelfModel.Sample), (fun i => DFunLike.coe (q5 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run q205)))))))) ((fun i => Frame.feeMap (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run
            (q54.run q205)))))))) (Bundle.prod (q23 (q31.run (q48.run (q54.run q205)))) (q32 (q48.run (q54.run q205)))) (q49 (q54.run q205) i)) i)) (q55 q205) = DFunLike.coe (q5 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run
            (q54.run q205)))))))) ((fun i => Frame.feeMap (q2 (q7.run (q11.run (q16.run (q22.run (q31.run (q48.run (q54.run q205)))))))) (Bundle.prod (q23 (q31.run (q48.run (q54.run q205)))) (q32 (q48.run (q54.run q205)))) (q49
            (q54.run q205) i)) (q55 q205))) := (fun (q205 : ShelfModel.Sample) => let q206 := (q31.run (q48.run (q54.run q205)) :); let q207 := (q16.run (q22.run q206) :); let q208 := (q11.run q207 :); let q209 := (q7.run q208 :); (@q0
          (q2 q209) (q5 q209) (q8 q208) (q12 q207) (q17 (q22.run q206)) (q23 q206) (q32 (q48.run (q54.run q205))) (q49 (q54.run q205)) (q55 q205) :) :); have q212 := (Transfer.finish _ _ (Transfer.tr_eq _ _
          (ieval g i) _ _ _ q147 q204) q211 :); (Transfer.doneBase q54.stage _ q212 :) :); (Transfer.discharge _ _ (Input.Ω z) _ _ q53 q213 :) :); (Transfer.discharge _ _ q51 _ _ q47 q214 :) :);
          (Transfer.discharge _ _ q34 _ _ q30 q215 :) :); (Transfer.discharge _ _ q25 _ _ q21 q216 :) :); (Transfer.discharge _ _ q10 _ _ q15 q217 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q7))) q218 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q220 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.Form) q222 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q224 :)
        exact Transfer.doneClose _ _ q226); rename_i qc0; clear y test upper hy x hx cert f mem σ qc0 hsupp ev g i; intro capture σ capture capture capture x y test i); rfl
  rw [score,one_mul]
  apply numeric m S _ (hexpec g) _ _ _ _ _ (m.dim_ingot hx) _ (m.ht_ingot hx)
  · have sw := hsupp z.ready
    have wid := z.width
    (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ (x30 : Shape F.g), ∀ (x31 : Shape F.g), ∀ {x32 : Bundle F.C x30}, ∀ {x33 : F.roll.Ω → Shape.Hom (Shape.prod capture x30) x31}, ∀ {x34 : ℝ}, ∀ {x35 : Bundle F.C capture}, ∀ {x36 : Oracle.Ticket}, (Cert F x32 x33 x34 x35 x36) → ∀ (x38 : Oracle.Form), ∀ (x39 : ℝ), (Oracle.Supports x38
       fun w => Nat.cast (Finset.card w) ≤ x39 ∧ {x36} ⊆ w) → (x39 ≤ Nat.cast F.s.M) → @LE.le ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2) * F.s.L) (@Finset.expect F.roll.Ω ℝ _ (@Algebra.toModule (ℚ≥0) ℝ instCommSemiringNNRat Real.semiring
       (@DivisionSemiring.toNNRatAlgebra ℝ _ hexpec._proof_1)) Finset.univ (fun i => (fun i => DFunLike.coe x38 ((fun i => Frame.feeMap F (Bundle.prod x35 x32) (x33 i)) i)) i)))
       (F.s.L * (Frame.normOre F x35 + (Nat.cast F.s.M)⁻¹) - Frame.feeOre F x35 + Inv.Scale.dust F.s - x34) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q10 := Input.shapes z
        let q26 := Input.Ore z b
        let q27 := GermKit.U.standard Type
        let q37 := Input.Map z (Input.pair z a b) c
        let q43 := Arr (Input.Ω z) q37
        let q46 := fixed ℝ
        let q53 := Input.Ore z a
        let q56 := fixed Oracle.Ticket
        have q80 := fun (q73 : ShelfModel.Stage) => have q78 := (fun (q74 : ShelfModel.Sample → Oracle.Ticket) (q75 : Rep q73 k q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Ticket) q56 _ k _ q74
          (@Transfer.Prog.models_empty q73) q75 :); have q77 := (Transfer.Prog.fits _ (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) _ (fixed (Finset Oracle.Ticket)) _ q76 (@Transfer.tr_std q73 Type (Finset Oracle.Ticket)) :);
          (Transfer.doneBase q73 _ q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Oracle.Ticket) q78 :)
        let q85 := Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) q56 Transfer.Prog.empty k
        have q86 := Transfer.doneClose _ _ q80
        have q99 := fun (q92 : ShelfModel.Stage) => have q97 := (fun (q93 : ShelfModel.Sample → Frame) (q94 : Rep q92 z.f q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q93
          (@Transfer.Prog.models_empty q92) q94 :); have q96 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) _ q46 _ q95 (@Transfer.tr_std q92 Type ℝ) :); (Transfer.doneBase q92 _ q96 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 2) Frame) q97 :)
        let q103 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        have q104 := Transfer.doneClose _ _ q99
        have q109 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q110 := @instMulHy._proof_1 ℝ Real.instMul (2 * Input.L z) (hexpec g)
        let q127 := Arr (Input.Ω z) q46
        have q130 := @FloorSemiring.instCharZero ℝ Real.semiring Real.partialOrder FloorRing.toFloorSemiring
        have q135 := fun (q116 : ShelfModel.Stage) => have q133 := (fun (q117 : ShelfModel.Sample → Frame) (q118 : Rep q116 z.f q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q117
          (@Transfer.Prog.models_empty q116) q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Input.Ω z) _ (fun i => (q117 i).roll.Ω)
          (@Transfer.Prog.models_empty q116) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q46 _ (fun i => ℝ) q121 (@Transfer.tr_std q116 Type ℝ) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q122 :); have q132 := (fun (q124 : Reidx q116) (q125 : (i : ShelfModel.Sample) → (q117 (q124.run i)).roll.Ω → ℝ) (q126 : Rep q124.stage g q125) => have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q117 (q124.run i)) (@Transfer.Prog.models_empty q124.stage) (Rep.reidx q118 q124) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.roll.Ω → ℝ) q127 _ g _ q125 q128 q126 :);
          have q131 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => 𝔼 i, ρ.2 i) _ q46 _ q129 (@Transfer.tr_std q124.stage Type ℝ) :); (Transfer.doneBase q124.stage _ q131 :) :); (Transfer.discharge _ _ q127 _ _ q123 q132 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type 2) Frame) q133 :)
        have q206 := fun (q136 : ShelfModel.Stage) => have q204 := (fun (q137 : ShelfModel.Sample → Oracle.Form) (q138 : Rep q136 σ q137) => have q202 := (fun (q139 : ShelfModel.Sample → Frame) (q140 : Rep q136 z.f q139) =>
          have q200 := (fun (q141 : Reidx q136) (q142 : (i : ShelfModel.Sample) → Shape (q139 (q141.run i)).g) (q143 : Rep q141.stage a.val q142) => have q198 := (fun (q144 : Reidx q141.stage) (q145 : (i : ShelfModel.Sample) → Shape (q139
          (q141.run (q144.run i))).g) (q146 : Rep q144.stage b.val q145) => have q147 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q139 (q141.run (q144.run i))) (@Transfer.Prog.models_empty q144.stage) (Rep.reidx
          (Rep.reidx q140 q141) q144) :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q147 :); have q197 := (fun (q149 : Reidx q144.stage) (q150 : (i : ShelfModel.Sample) → Shape (q139 (q141.run (q144.run
          (q149.run i)))).g) (q151 : Rep q149.stage c.val q150) => have q152 := (Rep.reidx (Rep.reidx (Rep.reidx q140 q141) q144) q149 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q139 (q141.run
          (q144.run (q149.run i)))) (@Transfer.Prog.models_empty q149.stage) q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q142 (q144.run (q149.run i))) q153 (@Rep.reidx _ q10 _ a.val _
          (@Rep.reidx _ q10 _ a.val q142 q143 q144) q149) :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q154 :); have q180 := (Rep.reidx (Rep.reidx (Rep.reidx q138 q141) q144) q149 :); have q196 := (fun
          (q156 : Reidx q149.stage) (q157 : (i : ShelfModel.Sample) → Bundle (q139 (q141.run (q144.run (q149.run (q156.run i))))).C (q142 (q144.run (q149.run (q156.run i))))) (q158 : Rep q156.stage x q157) =>
          have q159 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q139 (q141.run (q144.run (q149.run (q156.run i))))) (@Transfer.Prog.models_empty q156.stage) (Rep.reidx q152 q156) :); have q160 := (Rep.reidx
          (@Rep.reidx _ q10 _ b.val q145 q146 q149) q156 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q145 (q149.run (q156.run i))) q159 q160 :); have q162 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q161 :); have q195 := (fun (q163 : Reidx q156.stage) (q164 : (i : ShelfModel.Sample) → Bundle (q139 (q141.run (q144.run (q149.run (q156.run (q163.run i)))))).C (q145 (q149.run (q156.run
          (q163.run i))))) (q165 : Rep q163.stage y q164) => have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Input.Ω z) _ (fun i => (q139 (q141.run (q144.run (q149.run (q156.run (q163.run i)))))).roll.Ω)
          (@Transfer.Prog.models_empty q163.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q163.stage) (@Rep.reidx _ q4 _ z.f _
          (Rep.reidx q152 q156) q163))) :); have q167 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q142 q143 q144) q149) q156) q163 :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q139 (q141.run (q144.run (q149.run (q156.run (q163.run i)))))) (@Transfer.Prog.models_empty q163.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q152 q156) q163) :); have q169 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q142 (q144.run (q149.run (q156.run (q163.run i))))) q168 q167 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q145 (q149.run (q156.run
          (q163.run i)))) q169 (@Rep.reidx _ q10 _ b.val _ q160 q163) :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q142 (q144.run (q149.run (q156.run (q163.run i))))) (q145 (q149.run (q156.run (q163.run i))))) q168 q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q10 _ c.val _ (fun i => q150 (q156.run (q163.run i))) q172 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q150 q151 q156) q163) :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Shape.Hom ρ.1.2 ρ.2) _ _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q37 _ (fun i => Shape.Hom (Shape.prod (q142 (q144.run (q149.run (q156.run (q163.run i))))) (q145 (q149.run (q156.run
          (q163.run i))))) (q150 (q156.run (q163.run i)))) q166 q174 :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q175 :); have q194 := (fun (q177 : Reidx q163.stage) (q178 : (i : ShelfModel.Sample) → (q139
          (q141.run (q144.run (q149.run (q156.run (q163.run (q177.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q142 (q144.run (q149.run (q156.run (q163.run (q177.run i)))))) (q145 (q149.run (q156.run (q163.run (q177.run i)))))) (q150
          (q156.run (q163.run (q177.run i))))) (q179 : Rep q177.stage test q178) => have q181 := (Rep.reidx (Rep.reidx (Rep.reidx q180 q156) q163) q177 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q139
          (q141.run (q144.run (q149.run (q156.run (q163.run (q177.run i))))))) (@Transfer.Prog.models_empty q177.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q152 q156) q163) q177) :);
          have q183 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form) (fixed Oracle.Form) _ σ _ (fun i => q137 (q141.run (q144.run (q149.run (q156.run (q163.run (q177.run i))))))) q182 q181 :); have q184 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q142 (q144.run (q149.run (q156.run (q163.run (q177.run i)))))) q183 (@Rep.reidx _ q10 _ a.val _ q167 q177) :); have q185 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.1.2.g) q10 _ b.val _ (fun i => q145 (q149.run (q156.run (q163.run (q177.run i))))) q184 (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q160 q163) q177) :); have q186 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.1.1.2.g) q10 _ c.val _ (fun i => q150 (q156.run (q163.run (q177.run i)))) q185 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q150 q151 q156) q163) q177) :);
          have q187 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q53 _ x _ (fun i => q157 (q163.run (q177.run i))) q186 (@Rep.reidx _ q53 _ x _ (@Rep.reidx _ q53 _ x q157 q158 q163) q177) :);
          have q188 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) q26 _ y _ (fun i => q164 (q177.run i)) q187 (@Rep.reidx _ q26 _ y q164 q165 q177) :); have q189 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q43 _ test _ q178 q188 q179 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Input.Ω z) _ (fun i => (q139 (q141.run (q144.run
          (q149.run (q156.run (q163.run (q177.run i))))))).roll.Ω) (@Transfer.Prog.models_empty q177.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q182) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q46 _ (fun i =>
          ℝ) q190 (@Transfer.tr_std q177.stage Type ℝ) :); have q192 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q191 :); have q193 := (@Transfer.Prog.fits q177.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) × (ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom
          (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.1.1.1.2.roll.Ω → ℝ) (fun ρ i => DFunLike.coe ρ.1.1.1.1.1.1.2 (Frame.feeMap ρ.1.1.1.1.1.1.1.2 (Bundle.prod ρ.1.1.2 ρ.1.2) (ρ.2 i))) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) × Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) (fun ρ =>
          ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q43 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) × Bundle ρ.1.1.1.1.2.C ρ.1.1.2) (fun ρ => Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) q26 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape ρ.1.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q53 (Transfer.Prog.push
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape ρ.1.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) × Shape ρ.1.2.g) (fun ρ =>
          Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Oracle.Form) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Oracle.Form) (fixed Oracle.Form)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) σ) a.val) b.val) c.val) x) y) test) q127 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q139 (q141.run (q144.run (q149.run (q156.run (q163.run (q177.run i))))))⟩, q137
          (q141.run (q144.run (q149.run (q156.run (q163.run (q177.run i))))))⟩, q142 (q144.run (q149.run (q156.run (q163.run (q177.run i)))))⟩, q145 (q149.run (q156.run (q163.run (q177.run i))))⟩, q150 (q156.run (q163.run
          (q177.run i)))⟩, q157 (q163.run (q177.run i))⟩, q164 (q177.run i)⟩, q178 i⟩) q189 q192 :); (Transfer.doneBase q177.stage _ q193 :) :); (Transfer.discharge _ _ q43 _ _ q176 q194 :) :);
          (Transfer.discharge _ _ q26 _ _ q162 q195 :) :); (Transfer.discharge _ _ q53 _ _ q155 q196 :) :); (Transfer.discharge _ _ q10 _ _ q148 q197 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q136 q4 _ z.f q139 q140 q141))) q198 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q136 _ _ _ _
          (@Transfer.Prog.models_push q136 (PUnit.{1}) _ q4 _ z.f _ q139 (@Transfer.Prog.models_empty q136) q140)) q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 (Type 2) Frame) q202 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 Type Oracle.Form) q204 :)
        let q225 := Input.normOre z x + (Input.M z)⁻¹
        let q226 := Input.L z * q225
        let q227 := q226 - Input.feeOre z x
        let q228 := q227 + dust z
        have q229 := @instSubHy._proof_1 ℝ Real.instSub q226 (Input.feeOre z x)
        have q230 := @instMulHy._proof_1 ℝ Real.instMul (Input.L z) q225
        have q231 := @instAddHy._proof_1 ℝ Real.instAdd (Input.normOre z x) ((Input.M z)⁻¹)
        have q254 := fun (q247 : ShelfModel.Stage) => have q252 := (fun (q248 : ShelfModel.Sample → Frame) (q249 : Rep q247 z.f q248) => have q250 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q248
          (@Transfer.Prog.models_empty q247) q249 :); have q251 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.dust ρ.2.s) _ q46 _ q250 (@Transfer.tr_std q247 Type ℝ) :); (Transfer.doneBase q247 _ q251 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q247 (Type 2) Frame) q252 :)
        have q291 := fun (q1 : ShelfModel.Stage) => have q289 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q287 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q285 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q284 := (fun (q13 : Reidx q7.stage)
          (q14 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run (q13.run i)))).g) (q15 : Rep q13.stage b.val q14) => have q282 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run (q13.run
          (q16.run i))))).g) (q18 : Rep q16.stage c.val q17) => have q19 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q7.run (q13.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q14 (q16.run i)) q20 (Rep.reidx q15 q16) :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q21 :); have q281 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q7.run (q13.run (q16.run (q23.run i)))))).C (q14
          (q16.run (q23.run i)))) (q25 : Rep q23.stage y q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Input.Ω z) _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run (q23.run i)))))).roll.Ω)
          (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ z.f _ q19 q23))) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ z.f _ q19 q23) :);
          have q30 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q13) q16) q23 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run
          (q23.run i)))) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q23.run i))) q31 (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q16) q23) :);
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q8 (q13.run
          (q16.run (q23.run i)))) (q14 (q16.run (q23.run i)))) q29 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17 (q23.run i)) q34 (@Rep.reidx _ q10 _ c.val q17 q18 q23) :);
          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q37 _ (fun i => Shape.Hom (Shape.prod (q8 (q13.run (q16.run (q23.run i)))) (q14
          (q16.run (q23.run i)))) (q17 (q23.run i))) q28 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q280 := (fun (q40 : Reidx q23.stage) (q41 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run
          (q13.run (q16.run (q23.run (q40.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q8 (q13.run (q16.run (q23.run (q40.run i))))) (q14 (q16.run (q23.run (q40.run i))))) (q17 (q23.run (q40.run i)))) (q42 : Rep q40.stage test q41) =>
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ z.f _
          (@Rep.reidx _ q4 _ z.f _ q19 q23) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q23.run (q40.run i))))) q47 (Rep.reidx q30 q40) :);
          have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q48 :); have q278 := (fun (q44 : ShelfModel.Sample → ℝ) (q45 : Rep q40.stage S q44) => have q277 := (fun (q50 : Reidx q40.stage)
          (q51 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run i)))))))).C (q8 (q13.run (q16.run (q23.run (q40.run (q50.run i))))))) (q52 : Rep q50.stage x q51) =>
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run i)))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ z.f _
          (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q19 q23) q40) q50) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q23.run (q40.run (q50.run i)))))) q57
          (@Rep.reidx _ q10 _ a.val _ (Rep.reidx q30 q40) q50) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q23.run (q40.run (q50.run i))))) q58 (@Rep.reidx _ q10 _ b.val _
          (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q16) q23) q40) q50) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ c.val _ (fun i => q17 (q23.run (q40.run (q50.run i)))) q59
          (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q23) q40) q50) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q26 _ y _ (fun i => q24 (q40.run
          (q50.run i))) q60 (@Rep.reidx _ q26 _ y _ (@Rep.reidx _ q26 _ y q24 q25 q40) q50) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q43 _ test _ (fun i =>
          q41 (q50.run i)) q61 (@Rep.reidx _ q43 _ test q41 q42 q50) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ S _ (fun i => q44 (q50.run i)) q62 (Rep.reidx q45 q50) :); have q64 := (Transfer.Prog.models_push _
          (fun ρ => Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) q53 _ x _ q51 q63 q52 :); have q275 := (fun (q54 : ShelfModel.Sample → Oracle.Ticket) (q55 : Rep q50.stage k q54) => have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          Oracle.Ticket) q56 _ k _ q54 q64 q55 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => Cert ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q65 :); have q274 := (fun (q67 : Reidx q50.stage)
          (q68 : ∀ (i : ShelfModel.Sample), Cert (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run i))))))))) (q24 (q40.run (q50.run (q67.run i)))) (q41 (q50.run (q67.run i))) (q44 (q50.run (q67.run i))) (q51
          (q67.run i)) (q54 (q67.run i))) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Ticket) q56 _ k _ (fun i => q54 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q55 q67) :);
          have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q80) _ q81 :); have q100 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q19 q23) q40) q50) q67 :);
          have q211 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q16) q23) q40) q50) q67 :); have q213 := (Rep.reidx (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _
          (@Rep.reidx _ q10 _ c.val q17 q18 q23) q40) q50) q67 :); have q272 := (fun (q69 : ShelfModel.Sample → Oracle.Form) (q70 : Rep q67.stage σ q69) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form)
          (fixed Oracle.Form) _ σ _ q69 (@Transfer.Prog.models_empty q67.stage) q70 :); have q270 := (fun (q71 : ShelfModel.Sample → ℝ) (q72 : Rep q67.stage Oracle.width q71) => have q84 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q46 _ Oracle.width _ q71 q83 q72 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ (Transfer.Prog.read ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) q85
          (fixed (Finset Oracle.Ticket)) q86) _ (fun i => {q54 (q67.run i)}) q84 q82 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ => Oracle.Supports ρ.1.1.2 fun w => Nat.cast (Finset.card w) ≤ ρ.1.2 ∧ ρ.2 ⊆ w) _ _ q87 :);
          have q269 := (fun (q89 : Reidx q67.stage) (q90 : ∀ (i : ShelfModel.Sample), Oracle.Supports (q69 (q89.run i)) fun w => Nat.cast (Finset.card w) ≤ q71 (q89.run i) ∧ {q54 (q67.run (q89.run i))} ⊆ w) =>
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ Oracle.width _ (fun i => q71 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q72 q89) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run i)))))))))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q100 q89) :);
          have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q101 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ =>
          Nat.cast ρ.2.s.M) q103 q46 q104) _ (fun i => Nat.cast (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run i)))))))))).s.M) q91 q102 :); have q106 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q105 :); have q216 := (Rep.reidx (@Rep.reidx _ q26 _ y _ (@Rep.reidx _ q26 _ y _ (@Rep.reidx _ q26 _ y q24 q25 q40) q50) q67) q89 :); have q259 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q50) q67) q89 :);
          have q268 := (fun (q107 : Reidx q89.stage) (q108 : ∀ (i : ShelfModel.Sample), q71 (q89.run (q107.run i)) ≤ Nat.cast (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.M) =>
          have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q107.stage) (@Transfer.tr_std q107.stage ℝ (Nat.cast 2)) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.L._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q107.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q100 q89) q107)) :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q46 _ (Input.L z) _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.L) q111 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul 2 (Input.L z)) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (2 * Input.L z) _ (fun i => Nat.cast 2 * (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run
          (q67.run (q89.run (q107.run i))))))))))).s.L) (@Transfer.Prog.models_empty q107.stage) q114 :); have q207 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _
          (Rep.reidx q30 q40) q50) q67) q89) q107 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i)))))))))))
          (@Transfer.Prog.models_empty q107.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q100 q89) q107) :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Form) (fixed Oracle.Form) _ σ _ (fun i => q69 (q89.run (q107.run i))) q208
          (Rep.reidx (Rep.reidx q70 q89) q107) :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run
          (q107.run i))))))))) q209 q207 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i)))))))) q210 (Rep.reidx
          (Rep.reidx q211 q89) q107) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.2.g) q10 _ c.val _ (fun i => q17 (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))) q212 (Rep.reidx
          (Rep.reidx q213 q89) q107) :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.2.C ρ.1.1.2) q53 _ x _ (fun i => q51 (q67.run (q89.run (q107.run i)))) q214 (@Rep.reidx _ q53 _ x _ (@Rep.reidx _ q53 _ x _
          (@Rep.reidx _ q53 _ x q51 q52 q67) q89) q107) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.1.2.C ρ.1.1.2) q26 _ y _ (fun i => q24 (q40.run (q50.run (q67.run (q89.run (q107.run i)))))) q215
          (Rep.reidx q216 q107) :); have q218 := (Rep.reidx (@Rep.reidx _ q43 _ test _ (@Rep.reidx _ q43 _ test _ (@Rep.reidx _ q43 _ test q41 q42 q50) q67) q89) q107 :); have q219 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2) ρ.1.1.2) q43 _ test _ (fun i => q41 (q50.run (q67.run (q89.run (q107.run i))))) q217 q218 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q206) _ q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.roll.Ω → ℝ) q127 _ g _ (fun i i_1 => DFunLike.coe (q69 (q89.run (q107.run i))) (Frame.feeMap (q2 (q5.run (q7.run (q13.run (q16.run
          (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (Bundle.prod (q51 (q67.run (q89.run (q107.run i)))) (q24 (q40.run (q50.run (q67.run (q89.run (q107.run i))))))) (q41 (q50.run (q67.run (q89.run
          (q107.run i)))) i_1))) q208 q220 :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q135) _ q221 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (hexpec g) _ (fun i => 𝔼 i_1, DFunLike.coe
          (q69 (q89.run (q107.run i))) (Frame.feeMap (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (Bundle.prod (q51 (q67.run (q89.run (q107.run i)))) (q24 (q40.run (q50.run
          (q67.run (q89.run (q107.run i))))))) (q41 (q50.run (q67.run (q89.run (q107.run i)))) i_1))) q115 q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (2 * Input.L z * hexpec g) _ (fun i => Nat.cast 2 * (q2 (q5.run
          (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.L * 𝔼 i_1, DFunLike.coe (q69 (q89.run (q107.run i))) (Frame.feeMap (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run
          (q67.run (q89.run (q107.run i))))))))))) (Bundle.prod (q51 (q67.run (q89.run (q107.run i)))) (q24 (q40.run (q50.run (q67.run (q89.run (q107.run i))))))) (q41 (q50.run (q67.run (q89.run (q107.run i)))) i_1)))
          (@Transfer.Prog.models_empty q107.stage) (Transfer.Prog.rep_read _ _ _ _ _ q110 _ q223) :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q23.run (q40.run (q50.run
          (q67.run (q89.run (q107.run i))))))))) q208 q207 :); have q233 := (Rep.reidx (@Rep.reidx _ q53 _ x _ (@Rep.reidx _ q53 _ x q51 q52 q67) q89) q107 :); have q234 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle ρ.1.2.C ρ.2) q53 _ x _ (fun i => q51 (q67.run (q89.run (q107.run i)))) q232 q233 :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.normOre._proof_1 z a x) _ q234 :); have q236 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q46 _ (Input.normOre z x) _ (fun i => Frame.normOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run (q107.run i)))))
          (@Transfer.Prog.models_empty q107.stage) q235 :); have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q208 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (Input.M z) _ (fun i => Nat.cast (q2
          (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.M) (@Transfer.Prog.models_empty q107.stage) q237 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run
          (q67.run (q89.run (q107.run i))))))))))).s.M)⁻¹) q236 q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (Input.L z) _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run
          (q107.run i))))))))))).s.L) (@Transfer.Prog.models_empty q107.stage) q112 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ q225 _ (fun i => Frame.normOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run
          (q50.run (q67.run (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run (q107.run i)))) + (Nat.cast (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.M)⁻¹) q241
          (Transfer.Prog.rep_read _ _ _ _ _ q231 _ q240) :); have q243 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ q226 _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run
          (q107.run i))))))))))).s.L * (Frame.normOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run (q107.run i)))) + (Nat.cast (q2 (q5.run (q7.run (q13.run
          (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.M)⁻¹)) (@Transfer.Prog.models_empty q107.stage) (Transfer.Prog.rep_read _ _ _ _ _ q230 _ q242) :); have q244 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Input.feeOre._proof_1 z a x) _ q234 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (Input.feeOre z x) _ (fun i => Frame.feeOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run
          (q107.run i))))))))))) (q51 (q67.run (q89.run (q107.run i))))) q243 q244 :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ q227 _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run
          (q89.run (q107.run i))))))))))).s.L * (Frame.normOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run (q107.run i)))) + (Nat.cast (q2 (q5.run (q7.run
          (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.M)⁻¹) - Frame.feeOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (q51 (q67.run
          (q89.run (q107.run i))))) (@Transfer.Prog.models_empty q107.stage) (Transfer.Prog.rep_read _ _ _ _ _ q229 _ q245) :); have q255 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q254) _ q208 :);
          have q256 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (dust z) _ (fun i => Inv.Scale.dust (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s) q246 q255 :);
          have q257 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q227 (dust z)) _ q256 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ q228 _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run
          (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.L * (Frame.normOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run
          (q107.run i)))) + (Nat.cast (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.M)⁻¹) - Frame.feeOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run
          (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run (q107.run i)))) + Inv.Scale.dust (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s)
          (@Transfer.Prog.models_empty q107.stage) q257 :); have q260 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ S _ (fun i => q44 (q50.run (q67.run (q89.run (q107.run i))))) q258 (Rep.reidx q259 q107) :);
          have q261 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q228 S) _ q260 :); have q262 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (q228 - S) _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run
          (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.L * (Frame.normOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run
          (q107.run i)))) + (Nat.cast (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s.M)⁻¹) - Frame.feeOre (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run
          (q89.run (q107.run i))))))))))) (q51 (q67.run (q89.run (q107.run i)))) + Inv.Scale.dust (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q40.run (q50.run (q67.run (q89.run (q107.run i))))))))))).s - q44 (q50.run (q67.run (q89.run
          (q107.run i))))) q224 q261 :); have q263 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q262 :); have q266 := (fun (q264 : ShelfModel.Sample) => q0 _ _ _ _ (q68 (q89.run (q107.run q264))) _ _ (q90 (q107.run q264))
          (q108 q264) :); (Transfer.doneBase q107.stage _ (Transfer.finish _ _ q263 q266) :) :); (Transfer.dischargeProof _ _ _ wid _ q106 q268 :) :); (Transfer.dischargeProof _ _ _ sw _ q88 q269 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q67.stage Type ℝ) q270 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type Oracle.Form) q272 :) :); (Transfer.dischargeProof _ _ _ cert _ q66 q274 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q50.stage Type Oracle.Ticket) q275 :) :); (Transfer.discharge _ _ q53 _ _ q49 q277 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage Type ℝ) q278 :) :);
          (Transfer.discharge _ _ q43 _ _ q39 q280 :) :); (Transfer.discharge _ _ q26 _ _ q22 q281 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q5) q7) q13))) q282 :) :); (Transfer.discharge _ _ q10 _ _ q12 q284 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q285 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q287 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q289 :)
        exact Transfer.doneClose _ _ q291); rename_i qc0; clear y test upper hy S x hx k cert f mem σ qc0 hsupp ev g ge sw wid; intro F capture capture capture y test S x k cert σ capture sw wid)
    apply cert σ (sw.mono _)
    intro w hw
    exact ⟨by exact_mod_cast hw.1.trans wid, hw.2 (by simp)⟩
  · unfold Input.gaugeAsk
    apply meanRoll_approx g
    intro i
    rw [ge,show f i = z.feeMap (z.prodOre x y)
      (test i) by (suffices q0 : ∀ (capture : Frame), ∀ (x28 : Shape capture.g), ∀ (x29 : Shape capture.g), ∀ (x30 : Shape capture.g), ∀ {x31 : Bundle capture.C x28}, ∀ {x32 : Bundle capture.C x29}, ∀ {x33 : capture.roll.Ω → Shape.Hom (Shape.prod x28 x29) x30}, ∀ (x34 : capture.roll.Ω), @Eq
                     (Oracle.World → ℝ) ((fun i => Frame.feeMap capture (Bundle.prod x31 x32) (x33 i)) x34) (Frame.feeMap capture (Bundle.prod x31 x32) (x33 x34)) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q7 := Input.shapes z
                                                               let q36 := Input.pair z a b
                                                               let q40 := Input.Map z q36 c
                                                               let q62 := Input.prodOre z x y
                                                               have q93 := @Input.feeMap._proof_1 z q36 c q62 (ieval test i)
                                                               have q133 := fun (q1 : ShelfModel.Stage) => have q131 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q129 := (fun (q4 : Reidx q1)
                                                                 (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q127 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2
                                                                 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i)))
                                                                 (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q126 := (fun
                                                                 (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run (q13.run i)))).g) (q15 : Rep q13.stage c.val q14) => have q16 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) :);
                                                                 have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q13.run i))) q16 (@Rep.reidx _ q7 _ a.val _
                                                                 (@Rep.reidx _ q7 _ a.val q5 q6 q8) q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q17 :); have q124 := (fun (q19 : Reidx q13.stage)
                                                                 (q20 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q8.run (q13.run (q19.run i))))).C (q5 (q8.run (q13.run (q19.run i))))) (q21 : Rep q19.stage x q20) =>
                                                                 have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q13) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                                 (q4.run (q8.run (q13.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q22 :); have q24 := (Rep.reidx (@Rep.reidx _ q7 _ b.val q9 q10 q13) q19 :);
                                                                 have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q9 (q13.run (q19.run i))) q23 q24 :); have q26 := (Transfer.Prog.rep_readType _
                                                                 (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q25 :); have q122 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q8.run (q13.run (q19.run
                                                                 (q27.run i)))))).C (q9 (q13.run (q19.run (q27.run i))))) (q29 : Rep q27.stage y q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                 (Input.Ω z) _ (fun i => (q2 (q4.run (q8.run (q13.run (q19.run (q27.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ q22 q27))) :); have q31 := (Rep.reidx
                                                                 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q13) q19) q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                 (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q13.run (q19.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ q22 q27) :);
                                                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q13.run (q19.run (q27.run i))))) q32 q31 :);
                                                                 have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q13.run (q19.run (q27.run i)))) q33 (@Rep.reidx _ q7 _ b.val _ q24 q27) :);
                                                                 have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q36.val _
                                                                 (fun i => Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run i))))) (q9 (q13.run (q19.run (q27.run i))))) q32 q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Shape ρ.1.2.g) q7 _ c.val _ (fun i => q14 (q19.run (q27.run i))) q37 (@Rep.reidx _ q7 _ c.val _ (@Rep.reidx _ q7 _ c.val q14 q15 q19) q27) :);
                                                                 have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _
                                                                 (fun i => Shape.Hom (Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run i))))) (q9 (q13.run (q19.run (q27.run i))))) (q14 (q19.run (q27.run i)))) q30 q39 :);
                                                                 have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q120 := (fun (q43 : Reidx q27.stage) (q44 : (i : ShelfModel.Sample) → (q2 (q4.run (q8.run
                                                                 (q13.run (q19.run (q27.run (q43.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run i)))))) (q9 (q13.run (q19.run (q27.run
                                                                 (q43.run i)))))) (q14 (q19.run (q27.run (q43.run i))))) (q45 : Rep q43.stage test q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                 (fun i => q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run i))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ z.f _
                                                                 (@Rep.reidx _ _ _ z.f _ q22 q27) q43) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q46 :); have q119 := (fun (q48 : Reidx q43.stage)
                                                                 (q49 : (i : ShelfModel.Sample) → (q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i)))))))).roll.Ω) (q50 : Rep q48.stage i q49) =>
                                                                 have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i))))))))
                                                                 (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q22 q27) q43) q48) :);
                                                                 have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _
                                                                 (fun i => (q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i)))))))).roll.Ω) (@Transfer.Prog.models_empty q48.stage) q52 :);
                                                                 have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q48.stage)
                                                                 (@Transfer.tr_std q48.stage Type Oracle.World) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q54
                                                                 (@Transfer.tr_std q48.stage Type ℝ) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ Oracle.Read _ (fun i => Oracle.World → ℝ) q53 q56 :); have q71 := (Rep.reidx (@Rep.reidx _ q7 _ c.val _ (@Rep.reidx _ q7 _ c.val _
                                                                 (@Rep.reidx _ q7 _ c.val q14 q15 q19) q27) q43) q48 :); have q88 := (fun (q58 : NSA.Obj.El (Input.Ω z)) (q59 : Reidx q48.stage) (q60 : (i : ShelfModel.Sample) → (q2 (q4.run
                                                                 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i))))))))).roll.Ω) (q61 : Rep q59.stage q58 q60) => have q63 := (@Input.feeMap._proof_1 z q36 c q62
                                                                 (ieval test q58) :); have q64 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q22 q27) q43) q48) q59 :);
                                                                 have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i)))))))))
                                                                 (@Transfer.Prog.models_empty q59.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q13.run (q19.run (q27.run
                                                                 (q43.run (q48.run (q59.run i)))))))) q65 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ q31 q43) q48) q59) :); have q67 := (Rep.reidx
                                                                 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ q24 q27) q43) q48) q59 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i))))))) q66 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (Input.pairShape._proof_1 z a.val b.val) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q36.val _ (fun i => Shape.prod (q5 (q8.run (q13.run
                                                                 (q19.run (q27.run (q43.run (q48.run (q59.run i)))))))) (q9 (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i)))))))) q65 q69 :); have q72 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Shape ρ.1.2.g) q7 _ c.val _ (fun i => q14 (q19.run (q27.run (q43.run (q48.run (q59.run i)))))) q70 (Rep.reidx q71 q59) :); have q73 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i)))))))) q65 (@Rep.reidx _ q7 _ a.val _
                                                                 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ q31 q43) q48) q59) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
                                                                 (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i))))))) q73 q67 :); have q75 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
                                                                 (@Rep.reidx _ _ _ x q20 q21 q27) q43) q48) q59 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z a) _ x _ (fun i => q20 (q27.run
                                                                 (q43.run (q48.run (q59.run i))))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) _ y _ (fun i => q28 (q43.run
                                                                 (q48.run (q59.run i)))) q76 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q28 q29 q43) q48) q59) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@Input.prodOre._proof_2 z a b x y) _ q77 :); have q79 := (@Transfer.Prog.models_push q59.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
                                                                 Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z q36) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
                                                                 ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q36.val) c.val) q62 (fun i =>
                                                                 ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i))))))))⟩, Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run
                                                                 (q59.run i)))))))) (q9 (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i)))))))⟩, q14 (q19.run (q27.run (q43.run (q48.run (q59.run i)))))⟩) (fun i => Bundle.prod (q20
                                                                 (q27.run (q43.run (q48.run (q59.run i))))) (q28 (q43.run (q48.run (q59.run i))))) q72 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i))))))))).roll.Ω)
                                                                 (@Transfer.Prog.models_empty q59.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q65) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q72 :);
                                                                 have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => Shape.Hom (Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run
                                                                 (q48.run (q59.run i)))))))) (q9 (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i)))))))) (q14 (q19.run (q27.run (q43.run (q48.run (q59.run i))))))) q80 q81 :);
                                                                 have q83 := (Rep.reidx (@Rep.reidx _ _ _ test q44 q45 q48) q59 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.Ω z) q40) _ test _ (fun i => q44
                                                                 (q48.run (q59.run i))) q82 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ q58 _ q60 q84 q61 :);
                                                                 have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.Ω z) q40 test q58) _ q85 :); have q87 := (@Transfer.Prog.models_push q59.stage
                                                                 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q40 (Transfer.Prog.push
                                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z q36) (Transfer.Prog.push
                                                                 ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q36.val) c.val) q62) (ieval test q58) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run
                                                                 (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i))))))))⟩, Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run (q59.run i)))))))) (q9 (q13.run (q19.run
                                                                 (q27.run (q43.run (q48.run (q59.run i)))))))⟩, q14 (q19.run (q27.run (q43.run (q48.run (q59.run i)))))⟩, Bundle.prod (q20 (q27.run (q43.run (q48.run (q59.run i))))) (q28
                                                                 (q43.run (q48.run (q59.run i))))⟩) (fun i => q44 (q48.run (q59.run i)) (q60 i)) q79 q86 :); (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q87 :) :); have q89 := (opack_rep
                                                                 (Input.Ω z) Oracle.Read (fun i => Input.feeMap z q62 (ieval test i)) _ _ (fun i i_1 => Frame.feeMap (q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i))))))))
                                                                 (Bundle.prod (q20 (q27.run (q43.run (q48.run i)))) (q28 (q43.run (q48.run i)))) (q44 (q48.run i) i_1)) q52 q56 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ρ.1.2 → ρ.2) (Arr (Input.Ω z) Oracle.Read) _ f _ (fun i i_1 => Frame.feeMap (q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i)))))))) (Bundle.prod (q20
                                                                 (q27.run (q43.run (q48.run i)))) (q28 (q43.run (q48.run i)))) (q44 (q48.run i) i_1)) q57 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                 (Input.Ω z) _ i _ q49 q90 q50 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.Ω z) Oracle.Read f i) _ q91 :);
                                                                 have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i))))))) q51
                                                                 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ q31 q43) q48) :); have q95 := (Rep.reidx (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ q24 q27) q43) q48 :);
                                                                 have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q13.run (q19.run (q27.run (q43.run (q48.run i)))))) q94 q95 :);
                                                                 have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q36.val _
                                                                 (fun i => Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i))))))) (q9 (q13.run (q19.run (q27.run (q43.run (q48.run i))))))) q51 q97 :);
                                                                 have q99 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ c.val _ (fun i => q14 (q19.run (q27.run (q43.run (q48.run i))))) q98 q71 :);
                                                                 have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i))))))) q51
                                                                 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ q31 q43) q48) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q13.run
                                                                 (q19.run (q27.run (q43.run (q48.run i)))))) q100 q95 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z a) _ x _ (fun i => q20
                                                                 (q27.run (q43.run (q48.run i)))) q101 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q20 q21 q27) q43) q48) :); have q103 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) _ y _ (fun i => q28 (q43.run (q48.run i))) q102 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q28 q29 q43) q48) :);
                                                                 have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2 z a b x y) _ q103 :); have q105 := (@Transfer.Prog.models_push q48.stage
                                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z q36) (Transfer.Prog.push
                                                                 ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q36.val) c.val) q62 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q13.run (q19.run
                                                                 (q27.run (q43.run (q48.run i)))))))⟩, Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i))))))) (q9 (q13.run (q19.run (q27.run (q43.run
                                                                 (q48.run i))))))⟩, q14 (q19.run (q27.run (q43.run (q48.run i))))⟩) (fun i => Bundle.prod (q20 (q27.run (q43.run (q48.run i)))) (q28 (q43.run (q48.run i)))) q99 q104 :);
                                                                 have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => Shape.Hom (Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run
                                                                 (q48.run i))))))) (q9 (q13.run (q19.run (q27.run (q43.run (q48.run i))))))) (q14 (q19.run (q27.run (q43.run (q48.run i)))))) q53
                                                                 (@Transfer.Prog.rep_readType _ _ _ _ _ q99) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.Ω z) q40) _ test _ (fun i => q44 (q48.run i)) q106
                                                                 (Rep.reidx q45 q48) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ i _ q49 q107 q50 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@ieval._proof_1 (Input.Ω z) q40 test i) _ q108 :); have q110 := (@Transfer.Prog.models_push q48.stage
                                                                 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q40 (Transfer.Prog.push
                                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z q36) (Transfer.Prog.push
                                                                 ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q36.val) c.val) q62) (ieval test i) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q13.run
                                                                 (q19.run (q27.run (q43.run (q48.run i)))))))⟩, Shape.prod (q5 (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run i))))))) (q9 (q13.run (q19.run (q27.run (q43.run
                                                                 (q48.run i))))))⟩, q14 (q19.run (q27.run (q43.run (q48.run i))))⟩, Bundle.prod (q20 (q27.run (q43.run (q48.run i)))) (q28 (q43.run (q48.run i)))⟩) (fun i => q44 (q48.run i)
                                                                 (q49 i)) q105 q109 :); have q111 := (Transfer.tr_eq _ _ (ieval f i) (Input.feeMap z q62 (ieval test i)) _ _ q92 (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q110) :);
                                                                 have q117 : (∀ (q112 : ShelfModel.Sample), (fun i => Frame.feeMap (q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run (q48.run q112)))))))) (Bundle.prod (q20 (q27.run
                                                                   (q43.run (q48.run q112)))) (q28 (q43.run (q48.run q112)))) (q44 (q48.run q112) i)) (q49 q112) = Frame.feeMap (q2 (q4.run (q8.run (q13.run (q19.run (q27.run (q43.run
                                                                   (q48.run q112)))))))) (Bundle.prod (q20 (q27.run (q43.run (q48.run q112)))) (q28 (q43.run (q48.run q112)))) (q44 (q48.run q112) (q49 q112))) := (fun
                                                                 (q112 : ShelfModel.Sample) => let q113 := (q27.run (q43.run (q48.run q112)) :); let q114 := (q13.run (q19.run q113) :); let q115 := (q8.run q114 :); (@q0 (q2 (q4.run q115))
                                                                 (q5 q115) (q9 q114) (q14 (q19.run q113)) (q20 q113) (q28 (q43.run (q48.run q112))) (q44 (q48.run q112)) (q49 q112) :) :); (Transfer.doneBase q48.stage _
                                                                 (Transfer.finish _ _ q111 q117) :) :); (Transfer.discharge _ _ (Input.Ω z) _ _ q47 q119 :) :); (Transfer.discharge _ _ (Arr (Input.Ω z) q40) _ _ q42 q120 :) :);
                                                                 (Transfer.discharge _ _ (Input.Ore z b) _ _ q26 q122 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q18 q124 :) :); (Transfer.discharge _ _ q7 _ _ q12 q126 :) :);
                                                                 (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                                 (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q127 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                                 (@Transfer.Prog.models_empty q1) q3)) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q131 :)
                                                               exact Transfer.doneClose _ _ q133); clear y test upper hy x hx cert f mem g ge i; intro capture capture capture capture x y test i); rfl]
    erw [←m.prod_ingot hx hy]
    exact m.fee_ingot (z.fine_prodOre hx hy) (test i)

/-- Sandwich, threshold for a Cash envelope. -/
structure Sandwich (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c) (S : ℝˢ) : Prop where
  mod : z.G.Mod S
  lower (U : m.C.Zone a) : score m y test U (1+m.δ) ≤ z.G.res S
  upper : ∃ W : m.C.Zone a, z.G.res S ≤ score m y test W 1

set_option maxHeartbeats 4000000 in
def hposted (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c) (S : ℝˢ) :=
  Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) × ℝ) (fun ρ => Posted (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2))
    (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C
    (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) (fun ρ => ℝ)
    (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) (Arr (Input.Ω z) (Input.Map z (Input.pair z a b) c)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
    (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) (delta% c.1)) y) test) S)

set_option maxHeartbeats 4000000 in
/-- Internal Posted certificate gives both sides of Sandwich:
  acceptance controls all boosted scores, winner gives one unboosted. -/
theorem sandwich (hy : z.Fine y) {S : ℝˢ} (p : hposted y test S) :
    Sandwich m y test S := by
  obtain ⟨acc,x,count,k,cert⟩ : z.Accept y test S ∧ ∃ x : z.Ore a, z.countOre x = 1 ∧
      ∃ k : Hy Oracle.Ticket, (Transfer.Prog.readProp ((_ : (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
        (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
        (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) × ℝ) × Bundle (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).C
        (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) × Oracle.Ticket) (fun ρ => Cert (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)
        (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C
        (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
        (delta% (delta% ρ.1).2))) × ℝ) × Bundle (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).C (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (fun ρ => Oracle.Ticket)
        (fixed Oracle.Ticket) (Transfer.Prog.push ((_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
        (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
        (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) × ℝ) (fun ρ => Bundle (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).C
        (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (Input.Ore z a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape
        (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod
        (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
        (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ =>
        (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) (Arr (Input.Ω z) (Input.Map z
        (Input.pair z a b) c)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle
        (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape
        (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1))
        (delta% c.1)) y) test) S) x) k)) := by
    (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ (x14 : Shape F.g), ∀ (x15 : Shape F.g), ∀ {x16 : Bundle F.C x14}, ∀ {x17 : F.roll.Ω → Shape.Hom (Shape.prod capture x14) x15}, ∀ {x18 : ℝ}, (Posted F x16 x17 x18) → @And
       (F.accept { src := capture, fog := x14, noise := x16, dst := fun x => x15, test := x17, S := x18 }) (@Exists (Bundle F.C capture) (fun (x : Bundle F.C capture) => @And (@Eq ℝ (Nat.cast (SlotList.size x.l)) 1)
       (∃ k, Cert F x16 x17 x18 x k))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q10 := Input.shapes z
        let q40 := Arr (Input.Ω z) (Input.Map z (Input.pair z a b) c)
        have q113 := fun (q1 : ShelfModel.Stage) => have q111 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q109 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q107 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q106 := (fun (q13 : Reidx q7.stage)
          (q14 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run (q13.run i)))).g) (q15 : Rep q13.stage b.val q14) => have q104 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run (q13.run
          (q16.run i))))).g) (q18 : Rep q16.stage c.val q17) => have q19 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q7.run (q13.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q14 (q16.run i)) q20 (Rep.reidx q15 q16) :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q21 :); have q102 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q7.run (q13.run (q16.run (q23.run i)))))).C (q14
          (q16.run (q23.run i)))) (q25 : Rep q23.stage y q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run (q23.run i)))))).roll.Ω)
          (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ z.f _ q19 q23))) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ z.f _ q19 q23) :);
          have q28 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q13) q16) q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run
          (q23.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q23.run i))) q29 (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q16) q23) :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q8 (q13.run
          (q16.run (q23.run i)))) (q14 (q16.run (q23.run i)))) q27 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17 (q23.run i)) q32 (@Rep.reidx _ q10 _ c.val q17 q18 q23) :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Map z (Input.pair z a b) c) _ (fun i => Shape.Hom
          (Shape.prod (q8 (q13.run (q16.run (q23.run i)))) (q14 (q16.run (q23.run i)))) (q17 (q23.run i))) q26 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q101 := (fun (q37 : Reidx q23.stage)
          (q38 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q37.run i))))))).roll.Ω → Shape.Hom (Shape.prod (q8 (q13.run (q16.run (q23.run (q37.run i))))) (q14 (q16.run (q23.run (q37.run i))))) (q17 (q23.run
          (q37.run i)))) (q39 : Rep q37.stage test q38) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q37.run i)))))))
          (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q19 q23) q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q23.run
          (q37.run i))))) q43 (Rep.reidx q28 q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q23.run (q37.run i)))) q44 (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _
          (Rep.reidx q15 q16) q23) q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ c.val _ (fun i => q17 (q23.run (q37.run i))) q45 (@Rep.reidx _ q10 _ c.val _
          (@Rep.reidx _ q10 _ c.val q17 q18 q23) q37) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) _ y _ (fun i => q24 (q37.run i)) q46 (@Rep.reidx _ _ _ y q24 q25 q37) :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q40 _ test _ q38 q47 q39 :); have q99 := (fun (q41 : ShelfModel.Sample → ℝ) (q42 : Rep q37.stage S q41) =>
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ S _ q41 q48 q42 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Posted ρ.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q49 :); have q98 := (fun
          (q51 : Reidx q37.stage) (q52 : ∀ (i : ShelfModel.Sample), Posted (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q37.run (q51.run i)))))))) (q24 (q37.run (q51.run i))) (q38 (q51.run i)) (q41 (q51.run i))) =>
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q37.run (q51.run i)))))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ q4 _ z.f _
          (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q19 q23) q37) q51) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q23.run (q37.run (q51.run i)))))) q53
          (@Rep.reidx _ q10 _ a.val _ (Rep.reidx q28 q37) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q23.run (q37.run (q51.run i))))) q54 (@Rep.reidx _ q10 _ b.val _
          (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q16) q23) q37) q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.2) (Input.Ore z b) _ y _ (fun i => q24 (q37.run (q51.run i))) q55
          (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q24 q25 q37) q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.2.g) q10 _ c.val _ (fun i => q17 (q23.run (q37.run (q51.run i)))) q56 (@Rep.reidx _ q10 _ c.val _
          (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q23) q37) q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.2) q40 _ test _ (fun i => q38
          (q51.run i)) q57 (@Rep.reidx _ q40 _ test q38 q39 q51) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ S _ (fun i => q41 (q51.run i)) q58 (Rep.reidx q42 q51) :); have q60 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.1.1.1.1.1.2.accept { src := ρ.1.1.1.1.1.2, fog := ρ.1.1.1.1.2, noise := ρ.1.1.1.2, dst := fun x => ρ.1.1.2, test := ρ.1.2, S := ρ.2 }) _ _ q59 :); have q92 := (fun (q61 : NSA.Obj.El (Input.Ore z a))
          (q62 : Reidx q51.stage) (q63 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q37.run (q51.run (q62.run i))))))))).C (q8 (q13.run (q16.run (q23.run (q37.run (q51.run (q62.run i))))))))
          (q64 : Rep q62.stage q61 q63) => have q65 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q19 q23) q37) q51) q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q37.run (q51.run (q62.run i))))))))) (@Transfer.Prog.models_empty q62.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i =>
          q8 (q13.run (q16.run (q23.run (q37.run (q51.run (q62.run i))))))) q66 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (Rep.reidx q28 q37) q51) q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2)
          (Input.Ore z a) _ q61 _ q63 q67 q64 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.countOre._proof_1 z a q61) _ q68 :); have q70 := (Transfer.tr_eq _ _ (Input.countOre z q61) _ _ _ q69
          (@Transfer.tr_std q62.stage ℝ 1) :); have q78 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q16) q23) q37) q51) q62 :); have q80 := (Rep.reidx
          (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q23) q37) q51) q62 :); have q90 := (fun (q71 : Hy Oracle.Ticket) (q72 : Reidx q62.stage) (q73 : ShelfModel.Sample → Oracle.Ticket)
          (q74 : Rep q72.stage q71 q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q23.run (q37.run (q51.run (q62.run (q72.run i))))))))))
          (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ z.f _ q65 q72) :); have q76 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (Rep.reidx q28 q37) q51) q62) q72 :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q23.run (q37.run (q51.run (q62.run (q72.run i)))))))) q75 q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q23.run (q37.run (q51.run (q62.run (q72.run i))))))) q77 (Rep.reidx q78 q72) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ c.val _ (fun i => q17
          (q23.run (q37.run (q51.run (q62.run (q72.run i)))))) q79 (Rep.reidx q80 q72) :); have q82 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q24 q25 q37) q51) q62) q72 :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) _ y _ (fun i => q24 (q37.run (q51.run (q62.run (q72.run i))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q40 _ test _ (fun i => q38 (q51.run (q62.run (q72.run i)))) q83 (@Rep.reidx _ q40 _ test _ (@Rep.reidx _ q40 _ test _
          (@Rep.reidx _ q40 _ test q38 q39 q51) q62) q72) :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx q42 q51) q62) q72 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ S _ (fun i => q41 (q51.run (q62.run
          (q72.run i)))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) (Input.Ore z a) _ q61 _ (fun i => q63 (q72.run i)) q86 (@Rep.reidx _ _ _ q61 q63 q64 q72) :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) _ q71 _ q73 q87 q74 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          Cert ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q88 :) :); have q91 := (@Transfer.tr_ex q62.stage (fixed Oracle.Ticket) (fun i => Oracle.Ticket) (fun k => Transfer.Prog.readProp
          ((_ : (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom
          (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) × ℝ) × Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) × Oracle.Ticket) (fun ρ => Cert ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom
          (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) × ℝ) × Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) (Transfer.Prog.push
          ((_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) × ℝ) (fun ρ =>
          Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) (Input.Ore z a) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) (fun ρ => ℝ) (fixed ℝ)
          (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q40
          (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) b.val) c.val) y) test) S) q61) k)) (fun i k => Cert (q2 (q5.run (q7.run (q13.run (q16.run
          (q23.run (q37.run (q51.run (q62.run i))))))))) (q24 (q37.run (q51.run (q62.run i)))) (q38 (q51.run (q62.run i))) (q41 (q51.run (q62.run i))) (q63 i) k) (@Transfer.tr_std q62.stage Type Oracle.Ticket) q90 :);
          (Transfer.tr_and _ _ _ _ q70 q91 :) :); have q93 := (Transfer.tr_ex (Input.Ore z a) _ (fun x => Input.countOre z x = 1 ∧ ∃ k, Transfer.Prog.readProp
          ((_ : (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom
          (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) × ℝ) × Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) × Oracle.Ticket) (fun ρ => Cert ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom
          (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) × ℝ) × Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) (Transfer.Prog.push
          ((_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) × ℝ) (fun ρ =>
          Bundle ρ.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) (Input.Ore z a) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) (fun ρ => ℝ) (fixed ℝ)
          (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q40
          (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) b.val) c.val) y) test) S) x) k)) (fun (i : ShelfModel.Sample) => fun (x : Bundle (q2 (q5.run
          (q7.run (q13.run (q16.run (q23.run (q37.run (q51.run i)))))))).C (q8 (q13.run (q16.run (q23.run (q37.run (q51.run i))))))) => @And (@Eq ℝ (Nat.cast (SlotList.size x.l)) 1) (∃ k, Cert (q2 (q5.run (q7.run (q13.run (q16.run (q23.run
          (q37.run (q51.run i)))))))) (q24 (q37.run (q51.run i))) (q38 (q51.run i)) (q41 (q51.run i)) x k)) (@Transfer.Prog.rep_readType _ _ _ _ _ q54) q92 :); have q94 := (Transfer.tr_and (Input.Accept z y test S) _ _ _ q60 q93 :);
          have q96 := (fun (q95 : ShelfModel.Sample) => q0 _ _ _ _ (q52 q95) :); (Transfer.doneBase q51.stage _ (Transfer.finish _ _ q94 q96) :) :); (Transfer.dischargeProof _ _ _ p _ q50 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q37.stage Type ℝ) q99 :) :); (Transfer.discharge _ _ q40 _ _ q36 q101 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q22 q102 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q5) q7) q13))) q104 :) :); (Transfer.discharge _ _ q10 _ _ q12 q106 :) :);
          (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q107 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q111 :)
        exact Transfer.doneClose _ _ q113); clear y test sandwich hy S p; intro F capture capture capture y test S p)
    obtain ⟨a,x,h,k,cert⟩ := p
    exact ⟨a,x,by exact_mod_cast h,k,cert⟩
  have up := upper m hy (x := x) (by (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Tropic.Step.one q4
                                      have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                      have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Input.countOre z x) fun h => Tropic.Op.sub q4 (Input.countOre z x) q5) }) 2
                                        (Tropic.Op.sub q4 (Input.countOre z x) q5) 7 rfl rfl
                                      have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Input.countOre z x) fun h => Tropic.Op.sub q4 (Input.countOre z x) q5) }) 0 q5 7 rfl rfl
                                      have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Input.countOre z x) fun h => Tropic.Op.sub q4 (Input.countOre z x) q5) }) 1
                                        (Input.countOre z x) 7 rfl rfl
                                      have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 (Input.countOre z x) q5)
                                      have q13 := Tropic.Lin.ofZero _ _ false (Input.countOre z x) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                      have q14 := @Iff.mp (Input.countOre z x = 1) (Tropic.Good q4 false false (Tropic.Op.sub q4 (Input.countOre z x) q5)) (Tropic.Op.eqSub q4 (Input.countOre z x) q5) count
                                      have q15 := Tropic.Lin.ofGood _ _ _ (Input.countOre z x) _ _ _ q9 q14
                                      have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Input.countOre z x) fun h => Tropic.Op.sub q4 (Input.countOre z x) q5) }) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 1))))) 7 rfl rfl
                                      have q23 := fun (q1 : ¬Input.Fine z x) => have q17 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.countOre z x) q5 q1 :); have q19 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4)
                                        (Input.countOre z x) q5) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) (Tropic.Pack.spot (Nat.pow 7 2)) q15 :);
                                        (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q17 :) :);
                                        have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (Classical.byContradiction q19) q17 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
                                        have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                      exact Classical.byContradiction q23)) (k := k) cert
  have lo (U : m.C.Zone a) : (score m y test U (1+m.δ)).val ≤ₐ[z.G.v] S :=
    m.cash hy acc U
  have sm : z.G.Mod S := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.two q4
                             let q6 := Scale.R.val (score m y test (m.ingot x) 1)
                             let q7 := Scale.v z.G
                             let q8 := Tropic.Step.one q4
                             let q10 := S - q6
                             let q11 := max q10 0
                             let q12 := Tropic.Op.sub q4 q11 q10
                             have q13 := Input.instLightGMarks z
                             let q14 := Scale.R.val (score m y test (m.ingot x) (1 + m.δ))
                             let q15 := max (q14 - S) 0
                             let q16 := Tropic.Step.zero q4
                             let q17 := Tropic.Op.sub q4 q11 q16
                             let q18 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => S) fun h => q12)) (Tropic.fork q4 3 (fun h => q8)
                                                                (Tropic.fork q4 4 (fun h => q14 - S) fun h => q14))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q15 (q14 - S)) (Tropic.fork q4 7 (fun h => q15) fun h =>
                               q10)) (Tropic.fork q4 9 (fun h => q11) (Tropic.fork q4 10 (fun h => q17) fun h => q16))) }
                             have q21 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q8 q11) (@Iff.refl _) up
                             have q22 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
                             have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 4 _ 23 rfl rfl) S _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q14 _ (@Tropic.spot_intro q4 q18 5 q14 23 rfl rfl)
                               (@Tropic.Op.subRow q4 q14 S)) _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 4 _ 23 rfl rfl) q15 _
                               (@Tropic.spot_intro q4 q18 7 q15 23 rfl rfl) (@Tropic.Op.subRow q4 q15 _)))
                             have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 8 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) (Tropic.Op.subRow q4 S q6)
                             have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 10 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 11 q16 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 9 q11 23 rfl rfl) (Tropic.Op.subRow q4 q11 q16)
                             have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q12 _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q18 8 q10 23 rfl rfl) q11 _
                               (@Tropic.spot_intro q4 q18 9 q11 23 rfl rfl) (@Tropic.Op.subRow q4 q11 q10))) _ q28
                             have q30 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
                             have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                             have q32 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q18 11 q16 23 rfl rfl) q31
                             have q35 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q12 _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q18 8 q10 23 rfl rfl) q11 _
                               (Tropic.spot_intro q4 q18 9 q11 23 rfl rfl) (@Tropic.Op.subRow q4 q11 q10)))
                             have q56 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q8 q15) (@Iff.refl _) (lo (m.ingot x))
                             have q63 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q4 q18 6 _ 23 rfl rfl) (@Tropic.Op.maxX q4 _ q16)
                             have q79 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                             have q81 := fun (q1 : ¬Scale.Mod z.G S) => have q24 := (fun (q2 : Tropic.Cmp q4 q5 S q6) => have q9 := (Tropic.Step.cmp_link _ _ _ _ q2 (Tropic.Step.cmp_z q4 q7 S q8 q1) :);
                               have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) (@Scale.R.mod z.G (score m y test (m.ingot x) 1)) q9
                               (Tropic.Mag.rootMark q4 q7) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q6 23 rfl rfl) q2 (Tropic.Step.cmp_z q4 q7 S q8 q1)
                               (Tropic.Mag.twoMark q4 q7) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q21) _
                               (Tropic.Mag.plus _ _ _ _ q19 _ q20) q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q18 0 q6 23 rfl rfl) q24 :);
                               have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false S _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q36 :); have q40 := (fun (q38 : Tropic.Cmp q4 q5 S q11) =>
                               have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q21) _ (@Tropic.Mag.plus q4 q18 q7 _
                               (@Tropic.Mag.strong q4 q18 q7 q7 q11 _ (Tropic.spot_intro q4 q18 9 q11 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) q21 (@Tropic.Step.cmp_link q4 q5 S q11 q38
                               (Tropic.Step.cmp_z q4 q7 S q8 q1))) _ (@Tropic.Mag.weak q4 q18 q7 q5 S _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q18 9 q11 23 rfl rfl) q38 (Tropic.Step.cmp_z q4 q7 S q8 q1)
                               (Tropic.Mag.twoMark q4 q7))) (@Tropic.checked q4 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q18 9 q11 23 rfl rfl) q40 :);
                               have q45 := (fun (q34 : ¬Tropic.Cmp q4 q5 S q12) => have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) q34 :); have q43 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q41 (Tropic.Pack.spot (Nat.pow 23 2)) q42 :); (Tropic.Lin.finish q4 q18 false S true (Tropic.Pack.spot (Nat.pow 23 1))
                               (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 2))))
                               (Tropic.Lin.plus _ _ _ _ _ q37 _ q43) 0 (@Tropic.checked q4 q18 _ 23 rfl rfl) (Tropic.Step.cmp_z q4 q7 S q8 q1) :) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45)
                               (Tropic.Step.cmp_z q4 q7 S q8 q1) :); have q51 := (fun (q33 : Tropic.Promo q4 false q12 q14) => have q47 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q33) q46 :);
                               have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) (@Scale.R.mod _ _) q47 (Tropic.Mag.rootMark q4 q7) :);
                               have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q4 q18 q7 _ (@Tropic.Mag.weak q4 q18 q7 q5 S _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl)
                               (Classical.byContradiction q45) (Tropic.Step.cmp_z q4 q7 S q8 q1) (Tropic.Mag.twoMark q4 q7)) _ (@Tropic.Mag.weak q4 q18 q7 q5 q12 _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) q14 _
                               (Tropic.spot_intro q4 q18 5 q14 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) q46 (Tropic.Mag.twoMark q4 q7))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) _ _
                               (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q21) _ q49 (@Tropic.checked q4 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                               (Tropic.spot_intro q4 q18 5 q14 23 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q32 (Tropic.Pack.spot (Nat.pow 23 5)) q52 :);
                               have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q30) _ q53 :); have q61 := (fun (q55 : Tropic.Promo q4 true q12 q15) => have q57 := (Tropic.Step.cmp_link _ q5 _ _
                               (Tropic.Step.promo_cmp _ _ _ _ q55) q46 :); have q58 := (Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q4 q18 7 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) q56 q57 :);
                               have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q4 q18 q7 _ (@Tropic.Mag.weak q4 q18 q7 q5 S _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl)
                               (Classical.byContradiction q45) (Tropic.Step.cmp_z q4 q7 S q8 q1) (Tropic.Mag.twoMark q4 q7)) _ (@Tropic.Mag.weak q4 q18 q7 q5 q12 _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) q15 _
                               (Tropic.spot_intro q4 q18 7 q15 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q55) q46 (Tropic.Mag.twoMark q4 q7))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q8 23 rfl rfl) _ _
                               (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q21) _ q59 (@Tropic.checked q4 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                               (Tropic.spot_intro q4 q18 7 q15 23 rfl rfl) q61 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q62 (Tropic.Pack.spot (Nat.pow 23 6)) q63 :);
                               have q66 := (Tropic.Step.of_zero _ q17 true (Tropic.Op.maxComp q4 q10 q16 q46) :); have q67 := (Tropic.Lin.ofGood q4 q18 true q12 true q17 (Tropic.Pack.spot (Nat.pow 23 10))
                               (Tropic.spot_intro q4 q18 10 q17 23 rfl rfl) q66 :); have q73 := (fun (q70 : Tropic.Good q4 true true q12) => have q71 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q4 q10 q16) q70 :);
                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.cmp_z q4 q7 S q8 q1) q71 :) :); have q75 := (fun (q25 : ¬Tropic.Promo q4 true q12 q6) =>
                               have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 23 rfl rfl) q25 :); have q68 := (Tropic.Lin.plus q4 q18 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q65
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q54 _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) :); (Tropic.Lin.finish q4 q18 true q12 true (Tropic.Pack.spot
                               (Nat.pow 23 2)) (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                               (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                               (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 8)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) q69 0
                               (@Tropic.checked q4 q18 _ 23 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z q4 q7 S q8 q1) (Tropic.Mag.rootMark q4 q5) :);
                               have q78 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q18 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q6 23 rfl rfl) q76 q46 (Tropic.Mag.rootMark q4 q5) :);
                               have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 S 23 rfl rfl) q24 (Tropic.Step.cmp_link _ q5 _ _ q76 q46) _
                               (Tropic.Mag.plus _ _ _ _ q77 _ q78) q79 :); (Tropic.Mag.finish _ _ q80 :)
                             exact Classical.byContradiction q81)
  exact ⟨sm,fun U => by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q2 := Input.instLightGMarks z
                         let q3 := score m y test U (1 + m.δ)
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Scale.R.val q3
                         let q8 := Scale.R.val (Scale.res z.G S)
                         let q9 := Tropic.Op.sub q6 q7 q8
                         let q10 := S - q8
                         let q11 := Tropic.Step.one q6
                         let q12 := q7 - S
                         let q13 := max q12 0
                         let q14 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q11) (Tropic.fork q6 2 (fun h => q9) fun h => q8)) (Tropic.fork q6 5 (Tropic.fork q6 4
                           (fun h => q7) fun h => q12) (Tropic.fork q6 6 (fun h => S) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q13 q12) fun h => q13))) }
                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q7 17 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
                         have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 5 q12 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 S 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q7 17 rfl rfl) (Tropic.Op.subRow q6 q7 S)
                         have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                         have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 S 17 rfl rfl) (Tropic.Op.subRow q6 S q8)
                         have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 7 _ 17 rfl rfl) q12 _ (Tropic.spot_intro q6 q14 5 q12 17 rfl rfl) q13 _
                           (@Tropic.spot_intro q6 q14 8 q13 17 rfl rfl) (@Tropic.Op.subRow q6 q13 q12))) _ q18
                         have q20 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                         have q22 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q11 q13) (@Iff.refl _) (lo U)
                         let q27 := Tropic.Step.two q6
                         have q45 := Tropic.spot_intro q6 q14 7 (Tropic.Op.sub q6 q13 q12) 17 rfl rfl
                         have q46 := Tropic.Lin.ofGood _ _ true q9 false _ _ q45 (Tropic.Op.maxX q6 q12 (Tropic.Step.zero q6))
                         have q55 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q11 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ S) sm)
                         have q57 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                         have q59 := fun (q1 : ¬q3 ≤ Scale.res z.G S) => have q26 := (fun (q23 : Tropic.Good q6 false false q9) => have q24 := (@Iff.mpr _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8)
                           (Tropic.Step.of_zero _ _ true q23) :); (q1 (Iff.mpr (@RTrop.le z.G q3 (Scale.res z.G S)) q24) :) :); have q34 := (fun (q30 : q7 = q8) => have q31 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                           (@Tropic.Op.eqSub q6 q7 q8) q30) :); have q32 := (@Iff.mpr _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) q31 :); (q1 (Iff.mpr (@RTrop.le z.G q3 (Scale.res z.G S)) q32) :) :);
                           have q35 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G q3 (Scale.res z.G S)) (Iff.mpr (@Iff.refl _) q34) :); have q37 := (fun (q29 : ¬Tropic.Cmp q6 (Scale.v z.G) q11 q9) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1
                           (q7 - q8)) (@Iff.refl _) q35 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q9 17 rfl rfl)
                           (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q41 := (fun (q21 : Tropic.Promo q6 true q9 q13) => have q28 := (Tropic.Step.cmp_link _ q27 _ _
                           (Tropic.Step.promo_cmp _ _ _ _ q21) q26 :); have q39 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q14 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q13 17 rfl rfl)
                           (Tropic.Step.promo_cmp _ _ _ _ q21) q26 (Tropic.Mag.twoMark q6 (Scale.v z.G)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 8 q13 17 rfl rfl) _ _
                           (Tropic.spot_intro q6 q14 1 q11 17 rfl rfl) q22 q28 _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) (@Tropic.checked q6 q14 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :);
                           have q42 := (Tropic.Lin.ofNotPromo q6 q14 q9 true q13 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q6 q14 8 q13 17 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 17 8))) q42 :); have q51 := (fun (q49 : Tropic.Good q6 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le z.G q3 (Scale.res z.G S)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) q49)) :);
                           have q53 := (fun (q4 : ¬Tropic.Promo q6 true q9 q10) => have q44 := (Tropic.Lin.ofNotPromo q6 q14 q9 true q10 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q6 q14 0 q10 17 rfl rfl) q4 :);
                           have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q44 :); have q48 := (Tropic.Lin.plus q6 q14 true q9 (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                           (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) q43 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) q47 :); (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q6 _ 2 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                           (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q48 0 (@Tropic.checked q6 q14 _ 17 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :);
                           have q56 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q14 2 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q10 17 rfl rfl) q54 q26 (Tropic.Mag.twoMark q6 (Scale.v z.G)) :);
                           have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q11 17 rfl rfl) q55 (Tropic.Step.cmp_link _ q27 _ _ q54 q26) _
                           (Tropic.Mag.plus _ _ _ _ q38 _ q56) q57 :); (Tropic.Mag.finish _ _ q58 :)
                         exact Classical.byContradiction q59), m.ingot x, by (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1
                                                                              let q2 := score m y test (m.ingot x) 1
                                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                              let q6 := Scale.R.val (Scale.res z.G S)
                                                                              let q7 := Scale.R.val q2
                                                                              let q8 := Tropic.Op.sub q5 q6 q7
                                                                              let q9 := S - q6
                                                                              let q10 := Tropic.Step.one q5
                                                                              let q11 := S - q7
                                                                              let q12 := max q11 0
                                                                              let q13 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                                                 q8) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q6) fun h => q11) (Tropic.fork q5 6 (fun h => S)
                                                                                (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q12 q11) fun h => q12))) }
                                                                              have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 q8 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q7 17 rfl rfl) _ _
                                                                                (Tropic.spot_intro q5 q13 4 q6 17 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
                                                                              have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q11 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q7 17 rfl rfl) _ _
                                                                                (Tropic.spot_intro q5 q13 6 S 17 rfl rfl) (Tropic.Op.subRow q5 S q7)
                                                                              have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                                              have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 17 rfl rfl) q11 _
                                                                                (Tropic.spot_intro q5 q13 5 q11 17 rfl rfl) q12 _ (@Tropic.spot_intro q5 q13 8 q12 17 rfl rfl) (@Tropic.Op.subRow q5 q12 q11))) _ (@Tropic.Lin.rzNeg q5 q13 _
                                                                                (@Tropic.Lin.radd q5 q13 q9 _ (@Tropic.spot_intro q5 q13 0 q9 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 4 q6 17 rfl rfl) S _
                                                                                (Tropic.spot_intro q5 q13 6 S 17 rfl rfl) (@Tropic.Op.subRow q5 S q6)))
                                                                              have q18 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                              let q24 := Tropic.Step.two q5
                                                                              have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q10 q12) (@Iff.refl _) up
                                                                              have q38 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                                                                              have q44 := Tropic.spot_intro q5 q13 7 (Tropic.Op.sub q5 q12 q11) 17 rfl rfl
                                                                              have q45 := Tropic.Lin.ofGood _ _ true q8 false _ _ q44 (Tropic.Op.maxX q5 q11 (Tropic.Step.zero q5))
                                                                              have q54 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q10 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ S) sm)
                                                                              have q56 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                                                                              have q58 := fun (q1 : ¬Scale.res z.G S ≤ q2) => have q23 := (fun (q20 : Tropic.Good q5 false false q8) => have q21 := (@Iff.mpr _ (Tropic.Good q5 true true q8)
                                                                                (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q20) :); (q1 (Iff.mpr (@RTrop.le z.G (Scale.res z.G S) q2) q21) :) :); have q31 := (fun
                                                                                (q27 : q6 = q7) => have q28 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 q7) q27) :); have q29 := (@Iff.mpr _
                                                                                (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q6 q7) q28 :); (q1 (Iff.mpr (@RTrop.le z.G (Scale.res z.G S) q2) q29) :) :); have q32 := (Tropic.Op.impApp _ _
                                                                                (@Scale.R.gap z.G (Scale.res z.G S) q2) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q26 : ¬Tropic.Cmp q5 (Scale.v z.G) q10 q8) => @Iff.mp _ (¬¬Grow
                                                                                (Scale.v z.G) 1 (q6 - q7)) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                (Tropic.spot_intro q5 q13 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q8 17 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                                (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q40 := (fun (q19 : Tropic.Promo q5 true q8 q12) => have q25 := (Tropic.Step.cmp_link _ q24 _ _
                                                                                (Tropic.Step.promo_cmp _ _ _ _ q19) q23 :); have q37 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q13 2 q8 17 rfl rfl) _ _
                                                                                (Tropic.spot_intro q5 q13 8 q12 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q23 (Tropic.Mag.twoMark q5 (Scale.v z.G)) :);
                                                                                have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 8 q12 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q10 17 rfl rfl) q35 q25 _
                                                                                (Tropic.Mag.plus _ _ _ _ q36 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (Tropic.Lin.ofNotPromo q5 q13 q8 true q12 (Tropic.Pack.spot
                                                                                (Nat.pow 17 8)) (Tropic.spot_intro q5 q13 8 q12 17 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 17 8))) q41 :); have q50 := (fun (q48 : Tropic.Good q5 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.le z.G (Scale.res z.G S) q2) (@Iff.mpr _ _
                                                                                (Tropic.Op.leSub q5 q6 q7) q48)) :); have q52 := (fun (q3 : ¬Tropic.Promo q5 false q8 q9) => have q43 := (Tropic.Lin.ofNotPromo q5 q13 q8 false q9
                                                                                (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q5 q13 0 q9 17 rfl rfl) q3 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) q45
                                                                                (Tropic.Pack.spot (Nat.pow 17 0)) q43 :); have q47 := (Tropic.Lin.plus q5 q13 true q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 4)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) q42 (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0))) q46 :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 17 2))
                                                                                (@Tropic.spot_intro q5 _ 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 17 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                                                                                (Tropic.Pack.spot (Nat.pow 17 0)))) q47 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                (Classical.byContradiction q52) :); have q55 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q13 2 q8 17 rfl rfl) _ _
                                                                                (Tropic.spot_intro q5 q13 0 q9 17 rfl rfl) q53 q23 (Tropic.Mag.twoMark q5 (Scale.v z.G)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                (Tropic.spot_intro q5 q13 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q10 17 rfl rfl) q54 (Tropic.Step.cmp_link _ q24 _ _ q53 q23) _
                                                                                (Tropic.Mag.plus _ _ _ _ q36 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                                              exact Classical.byContradiction q58)⟩
