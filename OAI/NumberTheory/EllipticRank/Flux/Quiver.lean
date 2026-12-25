-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Fixed
public import OAI.NumberTheory.EllipticRank.Flux.Tilt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Menu

def lanes (n : ℕˢ) : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Rotor.Bus (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)
/-- Binary column slots for tray. -/
abbrev Lanes := lanes (Ejbits 21)

instance : Nonempty Lanes := by unfold Lanes; (suffices q0 : ∀ (capture : ℕ), Nonempty (Rotor.Bus capture) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Ejbits 21) q2) => have q4 := (Transfer.tr_nonempty (lanes (Ejbits 21)) _
                                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q6 := (Transfer.finish _ _ q4 (fun
                                                    (q5 : ShelfModel.Sample) => q0 (q2 q5)) :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                                  exact Transfer.doneClose _ _ q9); intro capture); infer_instance

theorem card_lanes : hcard Lanes = EjN 21 := by
  unfold Lanes EjN; (suffices q0 : ∀ (capture : ℕ), Nat.card (Rotor.Bus capture) = Nat.cast (nat_lit 2) ^ capture from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q4 := lanes (Ejbits 21)
                        have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Ejbits 21) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Ejbits 21) _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor.Bus ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _
                          (fun i => Rotor.Bus (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q4) _ q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (Ejbits 21)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                          (@Transfer.tr_std q1 ℕ _)) q3) :); have q11 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard q4) _ _ _ q8 q9) (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                        exact Transfer.doneClose _ _ q14); intro capture); exact Rotor.card _

instance : z.G.Small Lanes :=
  ⟨by unfold Lanes; (suffices q0 : ∀ (capture : ℕ), Finite (Rotor.Bus capture) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Ejbits 21) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Ejbits 21) _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor.Bus ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (lanes
                          (Ejbits 21)) _ (fun i => Rotor.Bus (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :); have q8 := (Transfer.tr_fact (IsHFinite (lanes
                          (Ejbits 21))) _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                        exact Transfer.doneClose _ _ q13); intro capture); infer_instance,
   by rw [card_lanes]; (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _ _
                        let q2 : (Hy ℝ) := hnatCast (EjN 21)
                        have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 21) (Ej 50) q6) (@Iff.refl _) q3
                        have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                        have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 21))) (Tropic.fork q5 3 (fun h => Ej 21)
                          (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 21))) }) 0 q6 9 rfl rfl
                        have q10 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v z.G) (Ej 21)) _ (Tropic.Mag.ofOne _ _ _ q9)
                        have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 21))) (Tropic.fork q5 3 (fun h => Ej 21)
                          (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 21))) }) 2 (Tropic.Step.cost q5 (Ej 21)) 9 rfl rfl
                        have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 21))
                        have q13 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rightMark _ _ _ _ q12)
                        have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 21 rfl)
                        have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 21) q6) (@Iff.refl _) q14
                        let q16 := Tropic.Step.two q5
                        have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 21))) (Tropic.fork q5 3 (fun h => Ej 21)
                          (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 21))) }) 3 (Ej 21) 9 rfl rfl
                        have q18 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 21))
                        have q19 := Tropic.Mag.weak _ _ _ q16 _ _ q17 _ _ q11 (Tropic.Step.cost_lb q5 (Ej 21)) (Tropic.Step.cmp_z _ _ _ _ q15) q18
                        have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 21))) (Tropic.fork q5 3 (fun h => Ej 21)
                          (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 21))) }) 5 (Tropic.Op.sub q5 q2 (Ej 21)) 9 rfl rfl
                        have q22 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                        have q33 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 21))) (Tropic.fork q5 3 (fun h => Ej 21)
                          (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 21))) }) 1 q2 9 rfl rfl
                        have q34 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 21))) (Tropic.fork q5 3 (fun h => Ej 21)
                          (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 21))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                        have q37 := fun (q1 : ¬Scale.Mod z.G q2) => have q27 := (fun (q25 : Tropic.Good q5 true true q2) => have q26 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 21)) q25 :); (Tropic.Step.cmp_z q5
                          (Scale.v z.G) q2 q6 q1 q26 :) :); have q29 := (fun (q20 : ¬Tropic.Promo q5 true q2 (Ej 21)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                          (@Tropic.Lin.ofNotPromo q5 _ q2 _ _ _ q17 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 q22) :); have q24 := (Tropic.Lin.plus _ _ _ _ _
                          (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q17 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q23 :); (Tropic.Lin.finish q5
                          ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 21))) (Tropic.fork q5 3 (fun h => Ej 21) (Tropic.fork q5 4 (fun h => Ej 50)
                          fun h => Tropic.Op.sub q5 q2 (Ej 21))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 9 5))))) q24 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q27 :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q31 := (Tropic.Mag.weak _ _ _ q16 _ _
                          (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q17 q30 (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) q18 :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q13) _
                          (Tropic.Mag.plus _ _ _ _ q19 _ q31) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q33 q1 q8 _ q32 q34 :); have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q9 _ _
                          (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q6 _ q9 (@high_size z qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.leftMark q5 _ _ _ q12))
                          (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                        exact Classical.byContradiction q37)⟩

private theorem wheel_aux (Ω : NSA.Obj.{0}) [hf : HFinite Ω] (D n : ℕˢ)
    (h : 2+n+n ≤ D) (c : hcard Ω = 2 ^ D) :
    Nonempty (Wheel Ω (lanes n) D) := by
  (suffices q0 : ∀ (n D : ℕ), Nat.cast (nat_lit 2) + n + n ≤ D → ∀ (Ω : Type), Nat.card Ω = Nat.cast (nat_lit 2) ^ D → ∀ [hf : Finite Ω], Nonempty (Rotor Ω (Rotor.Bus n) D) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat 2 n) _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (2 + n) _ (fun i => Nat.cast 2 + q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat (2 + n) n) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 + n + n) _ (fun i => Nat.cast 2 + q2 i + q2 i) (@Transfer.Prog.models_empty q1) q10 :); have q43 := (fun
        (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 D q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ q4 q11 q5 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q42 := (fun
        (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Nat.cast 2 + q2 (q14.run i) + q2 (q14.run i) ≤ q4 (q14.run i)) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 D) _
        (@Transfer.Prog.models_push _ _ _ _ _ D _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ D q4 q5 q14)) :); have q40 := (fun
        (q16 : ShelfModel.Sample → Type) (q17 : Rep q14.stage Ω q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ q16 (@Transfer.Prog.models_empty q14.stage) q17 :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Ω) _ q18 :); have q38 := (fun (q21 : Reidx q14.stage) (q22 : (∀ (i : ShelfModel.Sample), Nat.card (q16 (q21.run i)) = Nat.cast 2 ^ q4 (q14.run (q21.run i)) :)) =>
        have q23 := (Transfer.tr_fact (IsHFinite Ω) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ Ω _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ Ω q16 q17 q21))) :); have q37 := (fun
        (q24 : Reidx q21.stage) (q25 : ∀ (i : ShelfModel.Sample), Finite (q16 (q21.run (q24.run i)))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Ω _ (fun i => q16 (q21.run (q24.run i)))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q17 q21) q24) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q21.run (q24.run i))))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q21) q24) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor.Bus ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (lanes n) _ (fun i => Rotor.Bus (q2 (q14.run (q21.run (q24.run i))))) q26 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D _ (fun i => q4 (q14.run (q21.run (q24.run i)))) q29
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q21) q24) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Rotor ρ.1.1.2 ρ.1.2 ρ.2) _ _ q30 :); have q32 := (Transfer.tr_nonempty (wheelSpace Ω (lanes n) D) _ q31 :); have q35 := (fun
        (q33 : ShelfModel.Sample) => @q0 _ _ (q15 (q21.run (q24.run q33))) _ (q22 (q24.run q33)) (q25 q33) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q32 q35) :) :); (Transfer.dischargeProof _ _ _ hf _ q23 q37 :) :);
        (Transfer.dischargeProof _ _ _ c _ (Transfer.tr_eq _ _ (hcard Ω) _ _ _ q19 q20) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q40 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :)
      exact Transfer.doneClose _ _ q47); clear Ω hf D n h c; intro n D h Ω c hf)
  obtain ⟨e⟩ : Nonempty (Ω ≃ Rotor.Bus D) := Finite.card_eq.mp (by rw [Rotor.card]; exact c)
  exact ⟨(BitRotor.rotor h).pull e⟩

variable (d : Menu p)

private theorem width : 2 + Ejbits 21 + Ejbits 21 ≤ Ejbits 30 := by
  have : (2:ℝˢ) + Ejbits 21 + Ejbits 21 ≤ Ejbits 30 := by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q3 : (Hy ℝ) := hnatCast (Ejbits 21)
                                                           let q4 := 2 + q3 + q3
                                                           let q5 : (Hy ℝ) := hnatCast (Ejbits 30)
                                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                           let q8 := Tropic.Step.two q7
                                                           let q9 := hlog (Q 510000000)
                                                           let q10 := Tropic.Step.one q7
                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                                           have q14 := fun (q12 : Tropic.Good q7 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                           let q15 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                                           let q16 := q15 ^ 21
                                                           let q17 := q16 * q15
                                                           let q18 := q15 ^ 30
                                                           let q19 := q18 * q15
                                                           let q20 : (Tropic.Basis q7) := { base := 111, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h =>
                                                                                              q15) fun h => q16)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q17) fun h => q18) (Tropic.fork q7 6 (fun h => q19) (Tropic.fork q7 7 (fun h =>
                                                                                              q5) fun h => q3)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 q9 q15) fun h => Tropic.Op.sub q7 q5 q19)
                                                             (Tropic.fork q7 11 (fun h => 2) fun h => 2 + q3)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q5) (Tropic.fork q7 15 (fun h =>
                                                             Tropic.Op.sub q7 q15 q5) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 q3 q17) fun h => Tropic.Op.sub q7 q15 q3)))) }
                                                           have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q20 0 q10 111 rfl rfl)
                                                           have q22 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q21) 9
                                                           have q25 := Tropic.spot_intro q7 q20 9 (Tropic.Op.sub q7 q9 q15) 111 rfl rfl
                                                           have q26 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 q15)) (Tropic.Op.leSub q7 q9 q15) (@And.left _ _ (@Qbits_cmp _))
                                                           have q30 := fun (q23 : ¬Tropic.Cmp q7 q8 q9 q15) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) q23 :);
                                                             have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 2))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 9)))
                                                             (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q9 _ (@Tropic.Lin.radd q7 q20 _ _
                                                             (@Tropic.spot_intro q7 q20 9 _ 111 rfl rfl) q15 _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) q9 _ (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl)
                                                             (@Tropic.Op.subRow q7 q9 q15))) _ q27 :); (Tropic.Lin.finish q7 q20 true q9 true (Tropic.Pack.spot (Nat.pow 111 1)) (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 9)) (Tropic.Pack.spot (Nat.pow 111 2))) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 111 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 2))) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 111 9))))) q28 0 (@Tropic.checked q7 q20 _ 111 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q9)
                                                             (@And.left _ _ (@logQ_large _))) :)
                                                           have q33 := fun (q31 : Tropic.Good q7 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q9) (@And.left _ _
                                                             (@logQ_large _)) (Tropic.Step.of_zero q7 q9 true q31)
                                                           have q34 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q33
                                                           have q35 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q16 111 rfl rfl) _ rfl q34
                                                           have q36 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.ofUnit _ _ q8 _ q35)
                                                           have q39 := fun (q37 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q33 (@Iff.mp _ _
                                                             (@Tropic.Step.pow_zero_link q7 q15 q16 20 rfl) q37)
                                                           have q40 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q20 3 q16 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q20 4 q17 111 rfl rfl) rfl (Tropic.Step.prod_nz q7 q16 q15 q17 rfl q39 q34)
                                                           have q41 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q7 q20 _ (@Tropic.Mag.ofPow q7 q20 q15 _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) q18 _
                                                             (@Tropic.spot_intro q7 q20 5 q18 111 rfl rfl) 30 rfl q34))
                                                           have q44 := fun (q42 : Tropic.Good q7 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q33 (@Iff.mp _ _
                                                             (@Tropic.Step.pow_zero_link q7 q15 q18 29 rfl) q42)
                                                           have q45 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q20 5 q18 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q20 6 q19 111 rfl rfl) rfl (Tropic.Step.prod_nz q7 q18 q15 q19 rfl q44 q34)
                                                           have q46 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q45)
                                                           have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q40) _ (Tropic.Mag.plus _ _ _ _ q41 _ q46)
                                                           have q49 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 10 _ 111 rfl rfl) q19 _
                                                             (Tropic.spot_intro q7 q20 6 q19 111 rfl rfl) q5 _ (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) (@Tropic.Op.subRow q7 q5 q19)))
                                                           have q51 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q5 q19) (@And.left _ _ (@Ejbits_trigger _)))
                                                           have q52 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q7 q20 10 _ 111 rfl rfl) q51
                                                           have q55 := Tropic.Step.prod_sign q7 q18 q15 q19 rfl false false (Tropic.Step.pow_even q7 q15 q18 15 rfl) (trop_hnatCast (Qbits 510000000))
                                                           have q57 := fun (q54 : Tropic.Good q7 true true q19) => Tropic.Step.prod_nz q7 q18 q15 q19 rfl q44 q34 (Tropic.Step.sign_zero _ _ q55 q54)
                                                           have q59 := fun (q48 : ¬Tropic.Cmp q7 q8 q19 q5) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) q48 :);
                                                             have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 7))) q50 (Tropic.Pack.spot (Nat.pow 111 10)) q52 :);
                                                             (Tropic.Lin.finish q7 q20 true q19 true (Tropic.Pack.spot (Nat.pow 111 6)) (Tropic.spot_intro q7 q20 6 q19 111 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 10)) (Tropic.Pack.spot (Nat.pow 111 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 7))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 7))) (Tropic.Pack.spot (Nat.pow 111 10)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q53) 0
                                                                (@Tropic.checked q7 q20 _ 111 rfl rfl) q57 :)
                                                           have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 6 q19 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) (Classical.byContradiction q59)
                                                             (Tropic.Step.prod_nz q7 q18 q15 q19 rfl q44 q34) (Tropic.Mag.rootMark q7 q8)
                                                           have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q20 q8 _ (@Tropic.Mag.strong q7 q20 q8 q8 q10 _ (Tropic.spot_intro q7 q20 0 q10 111 rfl rfl) q9 _
                                                             (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) q11 q14) 8) _ q60
                                                           have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.rscale q7 q20 _ _ (@Tropic.spot_intro q7 q20 11 _ 111 rfl rfl) q10 _
                                                             (Tropic.spot_intro q7 q20 0 q10 111 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 11 _ 111 rfl rfl) q3 _
                                                             (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 12 _ 111 rfl rfl) rfl)
                                                           have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 12 _ 111 rfl rfl) q3 _ (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) q4 _
                                                             (@Tropic.spot_intro q7 q20 13 q4 111 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 14 _ 111 rfl rfl) q5 _
                                                             (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 13 q4 111 rfl rfl) (@Tropic.Op.subRow q7 q4 q5)))
                                                           have q65 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q64)
                                                           have q68 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 15 _ 111 rfl rfl) q5 _
                                                             (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) q15 _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) (@Tropic.Op.subRow q7 q15 q5)) _ (@Tropic.Lin.radd q7 q20 _ _ q25 q15 _
                                                             (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) q9 _ (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) (@Tropic.Op.subRow q7 q9 q15)))
                                                           have q71 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q15 q5)) (Tropic.Op.leSub q7 q15 q5) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                           have q72 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q20 15 _ 111 rfl rfl) q71
                                                           have q73 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 15))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 9)))
                                                             (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q26)
                                                           have q75 := fun (q67 : ¬Tropic.Cmp q7 q8 q9 q5) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) q67 :);
                                                             have q70 := (Tropic.Lin.plus _ _ _ _ _ q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 7))) q69 :);
                                                             (Tropic.Lin.finish q7 q20 true q9 true (Tropic.Pack.spot (Nat.pow 111 1)) (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 15)) (Tropic.Pack.spot (Nat.pow 111 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 2))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 9)) (Tropic.Pack.spot (Nat.pow 111 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 1)))))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 111 9))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q73) 0 (@Tropic.checked q7 q20 _ 111 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q9) (@And.left _ _
                                                             (@logQ_large _))) :)
                                                           have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) (Classical.byContradiction q75) q33
                                                             (Tropic.Mag.rootMark q7 q8)
                                                           have q77 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) q33
                                                           have q80 := fun (q66 : Tropic.Cmp q7 q8 q5 q10) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q20 0 q10 111 rfl rfl) q66 q77 (Tropic.Mag.rootMark q7 q8) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 111 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) q11 q14 _ (Tropic.Mag.plus _ _ _ _ q76 _ q78) (@Tropic.checked q7 q20 _ 111 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                                           have q81 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 0 q10 111 rfl rfl) q80
                                                           have q82 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 0))) q81 2
                                                           have q94 := fun (q91 : Tropic.Good q7 true true q5) => have q92 := (Tropic.Step.sign_zero q7 q5 (trop_hnatCast (Ejbits 30)) q91 :);
                                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) q33 q92 :)
                                                           have q100 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q17) (@And.left _ _ (@Ejbits_trigger _)))
                                                           have q101 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q7 q20 16 _ 111 rfl rfl) q100
                                                           have q106 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 17 _ 111 rfl rfl) q3 _
                                                             (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) q15 _ (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) (@Tropic.Op.subRow q7 q15 q3)) _ (@Tropic.Lin.radd q7 q20 _ _ q25 q15 _
                                                             (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) q9 _ (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) (@Tropic.Op.subRow q7 q9 q15)))
                                                           have q109 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q15 q3)) (Tropic.Op.leSub q7 q15 q3) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                           have q110 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q20 17 _ 111 rfl rfl) q109
                                                           have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 17))) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 9)))
                                                             (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q26)
                                                           have q113 := fun (q105 : ¬Tropic.Cmp q7 q8 q9 q3) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) q105 :);
                                                             have q108 := (Tropic.Lin.plus _ _ _ _ _ q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 8))) q107 :);
                                                             (Tropic.Lin.finish q7 q20 true q9 true (Tropic.Pack.spot (Nat.pow 111 1)) (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 17)) (Tropic.Pack.spot (Nat.pow 111 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 2))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 9)) (Tropic.Pack.spot (Nat.pow 111 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 1)))))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 111 9))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q111) 0 (@Tropic.checked q7 q20 _ 111 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q9) (@And.left _ _
                                                             (@logQ_large _))) :)
                                                           have q116 := fun (q104 : Tropic.Good q7 true true q3) => have q114 := (Tropic.Step.sign_zero q7 q3 (trop_hnatCast (Ejbits 21)) q104 :);
                                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q33 q114 :)
                                                           have q118 := fun (q98 : ¬Tropic.Cmp q7 q8 q3 q17) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 4 q17 111 rfl rfl) q98 :);
                                                             have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 4))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 16))) q101 :);
                                                             have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q3 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 16 _ 111 rfl rfl) q17 _
                                                             (Tropic.spot_intro q7 q20 4 q17 111 rfl rfl) q3 _ (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) (@Tropic.Op.subRow q7 q3 q17))) _ q102 :);
                                                             (Tropic.Lin.finish q7 q20 true q3 true (Tropic.Pack.spot (Nat.pow 111 8)) (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 111 16)) (Tropic.Pack.spot (Nat.pow 111 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 111 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 16))))) q103 0 (@Tropic.checked q7 q20 _ 111 rfl rfl) q116 :)
                                                           have q119 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q33
                                                           have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 4 q17 111 rfl rfl) (Classical.byContradiction q118) q119
                                                             (Tropic.Mag.rootMark q7 q8)
                                                           have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q20 q8 _ (@Tropic.Mag.weak q7 q20 q8 q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) q15 _
                                                             (Tropic.spot_intro q7 q20 2 q15 111 rfl rfl) (Classical.byContradiction q30) q33 (Tropic.Mag.rootMark q7 q8)) 9) _ q120
                                                           have q124 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 111 0)) 9) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 111 2)) 21)
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 3)) (Tropic.Pack.spot
                                                             (Nat.pow 111 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 111 2)) 30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 5))
                                                             (Tropic.Pack.spot (Nat.pow 111 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 111 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 0)))) 8) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 7)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 111 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 7))))
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 1)))) 9) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 111 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 8))))))))) 111 rfl rfl
                                                           have q126 := fun (q1 : ¬q4 ≤ q5) => have q87 := (fun (q85 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q5)
                                                             (@Tropic.Step.sign_cover q7 _ q85)) :); have q88 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q7 q20 14 _ 111 rfl rfl) (Classical.byContradiction q87) :);
                                                             have q96 := (fun (q62 : ¬Tropic.Cmp q7 q8 q5 q3) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) q62 :);
                                                             have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 8))) q83 2 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.spot
                                                             (Nat.pow 111 14)) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q82) _ q89 :); (Tropic.Lin.finish q7 q20 true q5 true (Tropic.Pack.spot
                                                             (Nat.pow 111 7)) (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 111 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 111 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 111 11)) (Tropic.Pack.spot (Nat.pow 111 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 12)) (Tropic.Pack.spot (Nat.pow 111 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 13)))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 111 14)) (Tropic.Pack.spot (Nat.pow 111 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 13)))))))
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 111 8))) 2)
                                                             (Tropic.Pack.spot (Nat.pow 111 14)))) q90 0 (@Tropic.checked q7 q20 _ 111 rfl rfl) q94 :) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q20 7 q5 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q3 111 rfl rfl) (Classical.byContradiction q96) q77 (Tropic.Mag.rootMark q7 q8) :);
                                                             have q122 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q97 _ q121) :); have q123 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q47) _ q122 :);
                                                             have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 111 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q9 111 rfl rfl) q11 q14 _ q123 q124 :);
                                                             (Tropic.Mag.finish _ _ q125 :)
                                                           exact Classical.byContradiction q126)
  exact_mod_cast this

private theorem speed : (Ejbits 30 : ℝˢ) ≼ z.A := by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 : (Hy ℝ) := hnatCast (Ejbits 30)
                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                      let q7 := Tropic.Step.two q6
                                                      let q8 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                                      let q9 := q8 ^ 30
                                                      let q10 := q9 * q8
                                                      let q11 := Slack 680000000
                                                      let q12 := Tropic.Step.one q6
                                                      have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                      have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                      have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 50) q12) (@Iff.refl _) q14
                                                      have q16 := Tropic.Step.cmp_link q6 (Scale.v z.G) (Ej 50) q12 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                      have q18 := Tropic.Op.subRow q6 (hnatCast (SlackN 680000000)) q11
                                                      let q19 := hlog (Q 510000000)
                                                      let q20 := Q 0
                                                      let q21 : (Tropic.Basis q6) := { base := 201, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q3 q10) fun h => q10)
                                                                                         (Tropic.fork q6 2 (fun h => q3) fun h => 2 * q19)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q19) fun h => Tropic.Op.sub q6 q8 (2 * q19))
                                                                                         (Tropic.fork q6 6 (fun h => q8) (Tropic.fork q6 7 (fun h => q12) fun h => q11)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                                        z.A) fun h => hnatCast (SlackN 680000000)) (Tropic.fork q6 11 (fun h => q9) fun h => Tropic.Step.cost q6 q19)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => q20) fun h =>
                                                        Tropic.Step.cost q6 q20) (Tropic.fork q6 15 (fun h => Q 509999999) (Tropic.fork q6 16 (fun h => Tropic.Step.cost q6 (Q 509999999)) fun h => Tropic.Op.sub q6 (hnatCast
                                                        (SlackN 680000000)) q11)))) }
                                                      have q22 := Tropic.spot_intro q6 q21 17 (Tropic.Op.sub q6 (hnatCast (SlackN 680000000)) q11) 201 rfl rfl
                                                      have q23 := Tropic.spot_intro q6 q21 10 (hnatCast (SlackN 680000000)) 201 rfl rfl
                                                      have q24 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q6 q21 8 q11 201 rfl rfl) _ _ q23 q18
                                                      have q25 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                                      have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q11) (@SlackN_cast _))
                                                      have q29 := fun (q17 : ¬Tropic.Cmp q6 q7 q11 (hnatCast (SlackN 680000000))) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 10)))
                                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q17) (Tropic.Pack.spot (Nat.pow 201 17)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q22 q26) :);
                                                        (Tropic.Lin.finish q6 q21 true q11 true (Tropic.Pack.spot (Nat.pow 201 8)) (@Tropic.spot_intro q6 _ 8 q11 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 17)) (Tropic.Pack.spot (Nat.pow 201 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 10))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 10))) (Tropic.Pack.spot (Nat.pow 201 17)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q27) 0 (@Tropic.checked q6 q21 _ 201 rfl rfl)
                                                           (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q11) (@And.left _ _ (@Slack_growth _))) :)
                                                      let q31 := Tropic.Step.zero q6
                                                      have q33 := fun (q30 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q31 q11) (@And.left _ _ (@Slack_growth _))
                                                        (Tropic.Step.of_zero q6 q11 true q30)
                                                      have q34 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q33
                                                      have q35 := Tropic.Step.cmp_link q6 q7 (hnatCast (SlackN 680000000)) z.A (@Regime.age _ qi1) q34
                                                      let q36 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509999999) q19) q20
                                                      have q39 := Tropic.Mag.weak _ _ _ q7 _ _ q23 _ _ (Tropic.spot_intro q6 q21 9 z.A 201 rfl rfl) (@Regime.age _ qi1) q34 (Tropic.Mag.twoMark q6 q36)
                                                      have q47 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q36 _ q20 (@Tropic.Mag.rootMark q6 q36))
                                                      have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q21 12 _ 201 rfl rfl) q47
                                                      have q51 := fun (q49 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q31 q19) (@And.left _ _ (@logQ_large _))
                                                        (Tropic.Step.of_zero q6 q19 true q49)
                                                      have q52 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q21 4 q19 201 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 12 _ 201 rfl rfl) (Tropic.Step.cost_lb q6 q19) q51
                                                        (Tropic.Mag.twoMark q6 q36)
                                                      have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q48 31) _ (Tropic.Mag.times _ _ _ _ q52 31)
                                                      have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q11 201 rfl rfl) _ _ q23 (Classical.byContradiction q29) q33 (Tropic.Mag.twoMark q6 q36)
                                                      have q57 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 q21 _ _ (@Tropic.spot_intro q6 q21 3 _ 201 rfl rfl) q19 _ (Tropic.spot_intro q6 q21 4 q19 201 rfl rfl) 1 2
                                                        (@Tropic.Op.scaleMul q6 _ q19 _ 1 2 rfl (@Tropic.Op.castRow q6 2)))
                                                      have q58 := Tropic.Lin.rzPlus _ _ _ q57 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 5 _ 201 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 3 _ 201 rfl rfl) q8 _
                                                        (Tropic.spot_intro q6 q21 6 q8 201 rfl rfl) (@Tropic.Op.subRow q6 q8 _))
                                                      have q61 := Tropic.spot_intro q6 q21 5 (Tropic.Op.sub q6 q8 (2 * q19)) 201 rfl rfl
                                                      have q62 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q8 (2 * q19))) (@Tropic.Op.leSub q6 q8 _) (@And.right _ _ (@Qbits_cmp _))
                                                      have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q20 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                                                      have q76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q21 7 q12 201 rfl rfl)
                                                      have q77 := Tropic.spot_intro q6 q21 14 (Tropic.Step.cost q6 q20) 201 rfl rfl
                                                      have q78 := Tropic.Mag.marked _ _ _ _ _ q77 (@Tropic.Mag.rightMark q6 q36 _ q20 (@Tropic.Mag.rootMark q6 q36))
                                                      have q81 := fun (q79 : Tropic.Good q6 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 q31 q20) (@And.left _ _ (@Q_large _))
                                                        (Tropic.Step.of_zero q6 q20 true q79)
                                                      have q82 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q21 13 q20 201 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q6 q20) q81 (Tropic.Mag.twoMark q6 q36)
                                                      have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q76) _ (Tropic.Mag.plus _ _ _ _ q78 _ q82)
                                                      have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 7 q12 201 rfl rfl) _ _ (Tropic.spot_intro q6 q21 13 q20 201 rfl rfl) q75 q16 _ q83
                                                        (@Tropic.checked q6 q21 _ 201 rfl rfl)
                                                      have q85 := Tropic.spot_intro q6 q21 15 (Q 509999999) 201 rfl rfl
                                                      have q86 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q36 _ q20 (@Tropic.Mag.rootMark q6 q36))
                                                      have q87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q21 16 _ 201 rfl rfl) q86
                                                      have q88 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                                                      have q89 := @Iff.mp _ (¬Tropic.Cmp q6 q20 (Q 509999999) q12) (@Iff.refl _) (Q_gap q88)
                                                      have q90 := Tropic.Mag.weak _ _ _ q7 _ _ q85 _ _ (@Tropic.spot_intro q6 q21 16 _ 201 rfl rfl) (Tropic.Step.cost_lb q6 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q89)
                                                        (Tropic.Mag.twoMark q6 q36)
                                                      have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q76) _ (Tropic.Mag.plus _ _ _ _ q87 _ q90)
                                                      have q92 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 7)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 201 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 16)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 201 15))))))) 201 rfl rfl
                                                      have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 7 q12 201 rfl rfl) _ _ q85 q89 q16 _ q91 q92
                                                      have q97 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q10) (@And.left _ _ (@Ejbits_trigger _)))
                                                      have q98 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q21 0 _ 201 rfl rfl) q97
                                                      have q100 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 0 _ 201 rfl rfl) q10 _ (Tropic.spot_intro q6 q21 1 q10 201 rfl rfl) q3 _
                                                        (Tropic.spot_intro q6 q21 2 q3 201 rfl rfl) (@Tropic.Op.subRow q6 q3 q10))
                                                      have q104 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 0)) (Tropic.Pack.spot (Nat.pow 201 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 0)))))
                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 2))) 1))) 201 rfl rfl
                                                      have q106 := fun (q1 : ¬Grow 2 q3 z.A) => have q37 := (Tropic.Mag.strong _ _ q36 q7 _ _ (Tropic.spot_intro q6 q21 9 z.A 201 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q21 2 q3 201 rfl rfl) q1 q35 :); have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _
                                                        (@Tropic.spot_intro q6 _ 7 q12 201 rfl rfl))) _ q37 :); have q95 := (fun (q4 : Tropic.Cmp q6 q7 q3 q10) => have q43 := (fun (q40 : Tropic.Good q6 false false q8) =>
                                                        have q41 := (Tropic.Step.prod_left q6 q9 q8 q10 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q8 q9 29 rfl) q40) :); (Tropic.Step.cmp_link _ _ _ _ q4
                                                        (Tropic.Step.cmp_z q6 q7 q3 z.A q1) q41 :) :); have q44 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q21 6 q8 201 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q21 11 q9 201 rfl rfl) _ rfl q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q44) _ (@Tropic.Mag.ofUnit q6 q21 q36 _
                                                        (@Tropic.Mag.ofMul q6 q21 q9 _ (Tropic.spot_intro q6 q21 11 q9 201 rfl rfl) q8 _ (Tropic.spot_intro q6 q21 6 q8 201 rfl rfl) q10 _ (@Tropic.spot_intro q6 q21 1 q10 201 rfl rfl) rfl
                                                        (@Tropic.Step.cmp_link q6 q7 q3 q10 q4 (Tropic.Step.cmp_z q6 q7 q3 z.A q1)))) :); have q46 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q39 _ q45) :);
                                                        have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q3 201 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q10 201 rfl rfl) q4 (Tropic.Step.cmp_z q6 q7 q3 z.A q1)
                                                        (Tropic.Mag.twoMark q6 q36) :); have q68 := (fun (q65 : Tropic.Good q6 true true q8) => have q66 := (Tropic.Step.prod_left q6 q9 q8 q10 rfl (@Iff.mpr _ _
                                                        (@Tropic.Step.pow_zero_link q6 q8 q9 29 rfl) (@Tropic.Step.sign_zero q6 q8 (@trop_hnatCast _) q65)) :); (Tropic.Step.cmp_link _ _ _ _ q4 (Tropic.Step.cmp_z q6 q7 q3 z.A q1) q66 :) :);
                                                        have q70 := (fun (q56 : ¬Tropic.Cmp q6 q7 q8 q19) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q21 4 q19 201 rfl rfl) q56 :);
                                                        have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 4))) q59 2 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 201 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q61 q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q58) _ q63 :);
                                                        (Tropic.Lin.finish q6 q21 true q8 true (Tropic.Pack.spot (Nat.pow 201 6)) (Tropic.spot_intro q6 q21 6 q8 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 201 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 201 4)) 2)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 5)) (Tropic.Pack.spot (Nat.pow 201 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 4))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 5))))) q64 0 (@Tropic.checked q6 q21 _ 201 rfl rfl) q68 :) :);
                                                        have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 6 q8 201 rfl rfl) _ _ (Tropic.spot_intro q6 q21 4 q19 201 rfl rfl) (Classical.byContradiction q70) q43
                                                        (Tropic.Mag.twoMark q6 q36) :); have q72 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.times _ _ _ _ q71 31) :); have q73 := (Tropic.Mag.plus _ _ _ _ q53 _
                                                        (Tropic.Mag.plus _ _ _ _ q54 _ q72) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 201 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 201 rfl rfl) q13 q16 _
                                                        (Tropic.Mag.plus _ _ _ _ q46 _ q73) (@Tropic.checked q6 q21 _ 201 rfl rfl) :); have q94 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q84) q93 :);
                                                        (Tropic.Mag.finish _ _ q94 :) :); have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q21 1 q10 201 rfl rfl) q95 :); have q99 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 1))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 0))) q98 :); have q103 := (fun (q101 : Tropic.Good q6 true true q3) =>
                                                        have q102 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Ejbits 30)) q101 :); (Tropic.Step.cmp_z q6 q7 q3 z.A q1 q102 :) :);
                                                        (Tropic.Lin.finish q6 q21 true q3 true (Tropic.Pack.spot (Nat.pow 201 2)) (Tropic.spot_intro q6 q21 2 q3 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 201 0)) (Tropic.Pack.spot (Nat.pow 201 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 201 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 0))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q99) 0 q104 q103 :)
                                                      exact Classical.byContradiction q106)

private theorem short : z.G.Mod (Ejbits 30) := by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q2 : (Hy ℝ) := hnatCast (Ejbits 30)
                                                   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Tropic.Step.one q5
                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q6) (@Iff.refl _) q3
                                                   have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                   let q9 := Q 510000000
                                                   let q10 := hlog q9
                                                   let q11 := Q 0
                                                   let q12 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                                   let q13 := Tropic.Op.sub q5 q12 q2
                                                   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q15 := Tropic.Op.sub q5 q12 (2 * q10)
                                                   let q16 := q12 ^ 30
                                                   let q17 := q16 * q12
                                                   let q18 : (Tropic.Basis q5) := { base := 197, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                      Tropic.Step.cost q5 q10) fun h => q10)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q11) fun h => Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h =>
                                                                                      q9) (Tropic.fork q5 7 (fun h => Ej 50) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q12) fun h => 2 * q10)
                                                     (Tropic.fork q5 11 (fun h => q15) fun h => q16)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q17) fun h => Tropic.Op.sub q5 (Ej 0) (Ej 50)) (Tropic.fork q5 15 (fun h => Ej 0)
                                                     (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 (Ej 0) q9) fun h => Tropic.Op.sub q5 q2 q17)))) }
                                                   have q19 := Tropic.spot_intro q5 q18 2 (Tropic.Step.cost q5 q10) 197 rfl rfl
                                                   have q20 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v z.G) q10) q11)
                                                   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 197 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q19 q21)
                                                   let q24 := Tropic.Step.zero q5
                                                   have q26 := fun (q23 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q24 q10) (@And.left _ _ (@logQ_large _))
                                                     (Tropic.Step.of_zero q5 q10 true q23)
                                                   let q27 := Tropic.Step.two q5
                                                   have q28 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v z.G) q10) q11)
                                                   have q29 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q5 q10) q26 q28
                                                   have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 10 _ 197 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) 1 2
                                                     (@Tropic.Op.scaleMul q5 _ q10 _ 1 2 rfl (@Tropic.Op.castRow q5 2)))
                                                   have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.radd q5 q18 q15 _ (@Tropic.spot_intro q5 q18 11 q15 197 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 10 _ 197 rfl rfl) q12 _
                                                     (@Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) (@Tropic.Op.subRow q5 q12 _))
                                                   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q13 _ (@Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) q2 _
                                                     (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) q12 _ (@Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) (@Tropic.Op.subRow q5 q12 q2))) _ q32
                                                   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 10 _ 197 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) 1 2
                                                     (@Tropic.Op.scaleMul q5 _ q10 _ 1 2 rfl (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q15 _ (Tropic.spot_intro q5 q18 11 q15 197 rfl rfl) _ _
                                                     (@Tropic.spot_intro q5 q18 10 _ 197 rfl rfl) q12 _ (@Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) (@Tropic.Op.subRow q5 q12 _)))
                                                   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 17 _ 197 rfl rfl) q17 _
                                                     (@Tropic.spot_intro q5 q18 13 q17 197 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) (@Tropic.Op.subRow q5 q2 q17)) _ (@Tropic.Lin.radd q5 q18 q13 _
                                                     (Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) q12 _ (@Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) (@Tropic.Op.subRow q5 q12 q2))) _ q36
                                                   have q39 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 (Ej 50) 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                     (@Tropic.Mag.rightMark q5 _ q11 _ (@Tropic.Mag.leftMark q5 _ _ q10 (@Tropic.Mag.rootMark q5 _)))
                                                   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 14 _ 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 (Ej 50) 197 rfl rfl) _ _
                                                     (@Tropic.spot_intro q5 q18 15 _ 197 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 16 _ 197 rfl rfl) q9 _
                                                     (Tropic.spot_intro q5 q18 6 q9 197 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 15 _ 197 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
                                                   have q44 := Tropic.spot_intro q5 q18 14 (Tropic.Op.sub q5 (Ej 0) (Ej 50)) 197 rfl rfl
                                                   have q45 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 50))) (Tropic.Op.leSub q5 (Ej 0) (Ej 50)) (@And.left _ _ (@Ej_trigger _))
                                                   have q46 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q9)) (Tropic.Op.eqSub q5 (Ej 0) q9) (And.left (And.right (Ej_trigger 0)))
                                                   have q47 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q18 16 _ 197 rfl rfl) (Tropic.Step.of_zero _ _ false q46)
                                                   have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 14))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q44 q45) (Tropic.Pack.spot (Nat.pow 197 16)) q47
                                                   have q50 := fun (q40 : ¬Tropic.Promo q5 true q9 (Ej 50)) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 (Ej 50) 197 rfl rfl) q40 :);
                                                     have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 7))) q42 :);
                                                     (Tropic.Lin.finish q5 q18 true q9 true (Tropic.Pack.spot (Nat.pow 197 6)) (Tropic.spot_intro q5 q18 6 q9 197 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 14)) (Tropic.Pack.spot (Nat.pow 197 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 15)))) (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 16)) (Tropic.Pack.spot (Nat.pow 197 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 15)))))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 197 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 14))) (Tropic.Pack.spot (Nat.pow 197 16))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q43 _ q48) 0 (@Tropic.checked q5 q18 _ 197 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q24 q9) (@And.left _ _ (@Q_large _))) :)
                                                   have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
                                                   have q52 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                   have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q9 q6) (@Iff.refl _) (Q_gap q52)
                                                   let q54 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q11 (Scale.v z.G)) q10
                                                   have q55 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q18 6 q9 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 (Ej 50) 197 rfl rfl) q51 (Tropic.Step.cmp_z _ _ _ _ q53)
                                                     (Tropic.Mag.twoMark q5 q54)
                                                   have q56 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 7)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 197 6)))))) 197 rfl rfl
                                                   have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q9 197 rfl rfl) q53 q8 _ (Tropic.Mag.plus _ _ _ _ q39 _ q55) q56
                                                   have q58 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl)
                                                   have q65 := Tropic.Mag.marked _ _ _ _ _ q19 (@Tropic.Mag.rightMark q5 q54 _ q10 (@Tropic.Mag.rootMark q5 q54))
                                                   have q71 := @Iff.mp _ (Tropic.Good q5 true true q15) (@Tropic.Op.leSub q5 q12 _) (@And.right _ _ (@Qbits_cmp _))
                                                   have q72 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q18 11 q15 197 rfl rfl) q71
                                                   have q85 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q11 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                                                   have q86 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q54 _ q10 (@Tropic.Mag.rootMark q5 q54))
                                                   have q87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 5 _ 197 rfl rfl) q86
                                                   have q90 := fun (q88 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q24 q11) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q5 q11 true q88)
                                                   have q91 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q18 4 q11 197 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 5 _ 197 rfl rfl) (Tropic.Step.cost_lb q5 q11) q90
                                                     (Tropic.Mag.twoMark q5 q54)
                                                   have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q58) _ (Tropic.Mag.plus _ _ _ _ q87 _ q91)
                                                   have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q11 197 rfl rfl) q85 q8 _ q92 (@Tropic.checked q5 q18 _ 197 rfl rfl)
                                                   have q98 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q17) (@And.left _ _ (@Ejbits_trigger _)))
                                                   have q99 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q18 17 _ 197 rfl rfl) q98
                                                   have q102 := fun (q100 : ¬Tropic.Good q5 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q24 q10) (@And.left _ _ (@logQ_large _))
                                                     (Tropic.Step.sign_cover _ _ q100)
                                                   have q103 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) (Classical.byContradiction q102)
                                                   have q104 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 197 3)) q103 2
                                                   have q109 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q12 q2) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                   have q116 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) (trop_hnatCast (Qbits 510000000))
                                                   have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q58) _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.marked q5 q18 _ q11 _ (@Tropic.spot_intro q5 q18 5 _ 197 rfl rfl)
                                                     (@Tropic.Mag.rightMark q5 _ _ q11 q20)) _ (@Tropic.Mag.weak q5 q18 _ q27 q11 _ (Tropic.spot_intro q5 q18 4 q11 197 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 5 _ 197 rfl rfl)
                                                     (Tropic.Step.cost_lb q5 q11) q90 q28))
                                                   have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q11 197 rfl rfl) q85 q8 _ q131
                                                     (@Tropic.checked q5 q18 _ 197 rfl rfl)
                                                   have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q9 197 rfl rfl) q53 q8 _ (@Tropic.Mag.plus q5 q18 _ _
                                                     (@Tropic.Mag.weak q5 q18 _ _ _ _ (Tropic.spot_intro q5 q18 7 (Ej 50) 197 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                     (@Tropic.Mag.leftMark q5 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q5 q18 _ q27 q9 _ (Tropic.spot_intro q5 q18 6 q9 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7
                                                     (Ej 50) 197 rfl rfl) q51 (Tropic.Step.cmp_z _ _ _ _ q53) q28)) q56
                                                   have q140 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q18 11 q15 197 rfl rfl) q71
                                                   have q149 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 2))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 1))))))) 197 rfl rfl
                                                   have q152 := fun (q1 : ¬Scale.Mod z.G q2) => have q135 := (fun (q34 : Tropic.Cmp q5 q27 q2 q13) => have q60 := (Tropic.Step.cmp_link _ _ _ _ q34 (Tropic.Step.cmp_z q5
                                                     (Scale.v z.G) q2 q6 q1) :); have q95 := (fun (q38 : Tropic.Cmp q5 q27 q13 q17) => have q62 := (fun (q59 : Tropic.Good q5 false false q12) =>
                                                     have q61 := (Tropic.Step.prod_left q5 q16 q12 q17 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 q16 29 rfl) q59) :); (Tropic.Step.cmp_link _ _ _ _ q38 q60 q61 :) :);
                                                     have q63 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 12 q16 197 rfl rfl) _ rfl q62 :); have q64 := (Tropic.Mag.plus _ _ _ _
                                                     (Tropic.Mag.ofUnit _ _ q54 _ q58) _ (Tropic.Mag.ofUnit _ _ q54 _ q63) :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 q54 _ (@Tropic.Mag.ofMul q5 q18 q16 _
                                                     (Tropic.spot_intro q5 q18 12 q16 197 rfl rfl) q12 _ (Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) q17 _ (Tropic.spot_intro q5 q18 13 q17 197 rfl rfl) rfl
                                                     (@Tropic.Step.cmp_link q5 q27 q13 q17 q38 q60))) _ (Tropic.Mag.times _ _ _ _ q65 31) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q18 13 q17 197 rfl rfl) q38 q60 (Tropic.Mag.twoMark q5 q54) :); have q77 := (fun (q75 : Tropic.Good q5 true true q12) =>
                                                     have q76 := (Tropic.Step.prod_left q5 q16 q12 q17 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 q16 29 rfl) (@Tropic.Step.sign_zero q5 q12 (@trop_hnatCast _) q75)) :);
                                                     (Tropic.Step.cmp_link _ _ _ _ q38 q60 q76 :) :); have q79 := (fun (q68 : ¬Tropic.Cmp q5 q27 q12 q10) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) q68 :); have q70 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 3))) q69 2 :);
                                                     have q73 := (Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 11))) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _
                                                     (@Tropic.Lin.ofZero q5 q18 _ q12 _ q32) _ q73 :); (Tropic.Lin.finish q5 q18 true q12 true (Tropic.Pack.spot (Nat.pow 197 9)) (Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 197 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 197 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 11)) (Tropic.Pack.spot (Nat.pow 197 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 9)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 11))))) q74 0
                                                     (@Tropic.checked q5 q18 _ 197 rfl rfl) q77 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q12 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl)
                                                     (Classical.byContradiction q79) q62 (Tropic.Mag.twoMark q5 q54) :); have q81 := (Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.times _ _ _ _ q80 31) :); have q82 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.plus q5 q18 q54 _ (@Tropic.Mag.times q5 q18 q54 _ (@Tropic.Mag.weak q5 q18 q54 q27 q10 _ (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q5 q10) q26
                                                     (Tropic.Mag.twoMark q5 q54)) 31) _ (@Tropic.Mag.weak q5 q18 q54 q27 q2 _ (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) q13 _ (Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) q34
                                                     (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) (Tropic.Mag.twoMark q5 q54))) _ q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q66) _ q82 :);
                                                     have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) q1 q8 _ q83
                                                     (@Tropic.checked q5 q18 _ 197 rfl rfl) :); have q94 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q84) q93 :); (Tropic.Mag.finish _ _ q94 :) :);
                                                     have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 13 q17 197 rfl rfl) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q37)
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 13))) q96 :); have q111 := (fun (q108 : Tropic.Good q5 true false q13) => Tropic.Step.cmp_link _ _ _ _ q34 (Tropic.Step.cmp_z q5
                                                     (Scale.v z.G) q2 q6 q1) (Tropic.Step.sign_zero _ _ q108 q109) :); have q113 := (fun (q35 : ¬Tropic.Cmp q5 q27 q13 q15) => have q105 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                     (Tropic.spot_intro q5 q18 11 q15 197 rfl rfl) q35 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ q104 (Tropic.Pack.spot (Nat.pow 197 11)) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 17))) q99 _ q106 :); (Tropic.Lin.finish q5 q18 true q13 false (Tropic.Pack.spot (Nat.pow 197 8))
                                                     (Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 197 17)) (Tropic.Pack.spot (Nat.pow 197 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 8))
                                                     (Tropic.Pack.spot (Nat.pow 197 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 197 10)) 1)
                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 197 3)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 11)) (Tropic.Pack.spot
                                                     (Nat.pow 197 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 197 17))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 197 3)) 2) (Tropic.Pack.spot (Nat.pow 197 11))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q107) 0
                                                     (@Tropic.checked q5 q18 _ 197 rfl rfl) q111 :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 11 q15 197 rfl rfl)
                                                     (Classical.byContradiction q113) q60 q28 :); have q123 := (fun (q121 : Tropic.Good q5 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q60
                                                     (Tropic.Step.sign_zero _ _ q121 q71) :); have q125 := (fun (q115 : ¬Tropic.Cmp q5 q27 q15 q10) => have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) q115 :); have q118 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 3))) q117 2 :);
                                                     have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 197 9)) q116 _ q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q15 _ q32) _ q119 :);
                                                     (Tropic.Lin.finish q5 q18 true q15 false (Tropic.Pack.spot (Nat.pow 197 11)) (Tropic.spot_intro q5 q18 11 q15 197 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 197 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 197 3)) 2)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 11)) (Tropic.Pack.spot (Nat.pow 197 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 197 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 3))) 2))) q120 0 (@Tropic.checked q5 q18 _ 197 rfl rfl) q123 :) :);
                                                     have q126 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q60 :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 11 q15 197 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) (Classical.byContradiction q125) q126 q28 :); have q128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q18 _ q27 q2 _
                                                     (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) q13 _ (Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) q34 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) q28) _ (Tropic.Mag.plus _ _ _ _ q114 _ q127) :);
                                                     have q129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl))) _
                                                     (@Tropic.Mag.plus q5 q18 _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q21) _ q29)) _ q128 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) q1 q8 _ q129 (@Tropic.checked q5 q18 _ 197 rfl rfl) :); have q134 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q130 q132) q133 :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                     (Tropic.spot_intro q5 q18 8 q13 197 rfl rfl) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q33) (Tropic.Pack.spot (Nat.pow 197 8)) q136 :);
                                                     have q144 := (fun (q142 : Tropic.Good q5 true true q2) => have q143 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Ejbits 30)) q142 :); (Tropic.Step.cmp_z q5
                                                     (Scale.v z.G) q2 q6 q1 q143 :) :); have q146 := (fun (q30 : ¬Tropic.Cmp q5 q27 q2 q10) => have q138 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl) q30 :); have q139 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 3))) q138 2 :);
                                                     have q141 := (Tropic.Lin.plus _ _ _ _ _ q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 11))) q140 :); (Tropic.Lin.finish q5 q18 true q2 true (Tropic.Pack.spot (Nat.pow 197 1))
                                                     (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 8))
                                                     (Tropic.Pack.spot (Nat.pow 197 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 197 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 197 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 197 11))
                                                     (Tropic.Pack.spot (Nat.pow 197 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 9)))))) (Tropic.Pack.spot (Nat.pow 197 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 197 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 197 11))))) (Tropic.Lin.plus _ _ _ _ _ q137 _ q141) 0
                                                     (@Tropic.checked q5 q18 _ 197 rfl rfl) q144 :) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q10 197 rfl rfl)
                                                     (Classical.byContradiction q146) (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) q28 :); have q148 := (Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q29 _ q147) :);
                                                     have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 197 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 197 rfl rfl) q1 q8 _ q148 q149 :);
                                                     have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q132) q133 :); (Tropic.Mag.finish _ _ q151 :)
                                                   exact Classical.byContradiction q152)

/-- Quotation on diagonal competitors via sweep. -/
theorem board : Board p.pool (d.tray Lanes) := by
  have := p.pool.small
  have : HFinite z.Ω := p.pool.small.finite
  obtain ⟨w⟩ : Nonempty (Wheel z.Ω Lanes RollWidth) :=
    wheel_aux _ _ _ width (Regime.roll (z := z))
  have bx := p.ok.bareV.pow Lanes
  intro T N d'
  refine Sweep.board (a := d.tray Lanes) (w.sweep p.V d.Bin short speed) (bx.prod (bx.prod d.bareBin))
    d.canvas_tray.some (fun x a => w.fixed_swing p.V d.Bin x.1 x.2.1 x.2.2 a)
    (fun U h => ?_) d'
  obtain ⟨A,B,C,e⟩ := w.unfold_swing p.double (T := U) h
  exact ⟨(A,B,C),e.symm⟩

/-- Approximate optimizers, legally along a small family of tilts. -/
theorem quiver {T : NSA.Obj.{0}} (hi : HFinite T) (hc : hcard T ≤ tinyHorizon)
    (τ : T → z.G.R) (hτ : Legal τ) (ht : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    ∃ x : T → p.V.Sector, Legal x ∧ ∀ t, d.Peak (τ t) p.base (x t) :=
  d.from_tray card_lanes d.board hi hc τ hτ ht
