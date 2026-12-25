-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Sing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input}

abbrev C (z : Input) := (Lab.cold z).model
abbrev H (z : Input) := (ambient z).model

def span (v : Mode z) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => ℝ) (fun ρ => hurdle (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
  (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) (fixed ℝ) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                     (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                     (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _
                                     (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                     (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q12 :)
                                   exact Transfer.doneClose _ _ q14))
@[simp] theorem span_cold (z : Input) : span (cold z) = 1 := by (suffices q0 : ∀ (capture : Frame), hurdle capture none = 1 from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q17 := fun (q4 : ShelfModel.Stage) => have q15 := (fun (q5 : ShelfModel.Sample → Frame) (q6 : Rep q4 z.f q5) => have q13 := (fun (q7 : Reidx q4)
                                                                      (q8 : (i : ShelfModel.Sample) → Option (q5 (q7.run i)).K.V) (q9 : Rep q7.stage (cold z) q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                      (fixed Frame) _ z.f _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Option ρ.2.K.V) (modes z) _ (cold z) _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _ (fixed ℝ) _ q11
                                                                      (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q4 _ _ _ _
                                                                      (@Transfer.Prog.models_push q4 (PUnit.{1}) _ _ _ z.f _ q5 (@Transfer.Prog.models_empty q4) q6)) q13 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Frame) q15 :)
                                                                    have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Frame) (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q18 :);
                                                                      have q20 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                      (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => none) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                      (Transfer.doneClose _ _ q17) _ q20 :); have q22 := (Transfer.tr_eq _ _ (span (cold z)) _ _ _ q21 (@Transfer.tr_std q1 ℝ 1) :); have q24 := (Transfer.finish _ _ q22 (fun
                                                                      (q23 : ShelfModel.Sample) => q0 (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q25 :)
                                                                    exact Transfer.doneClose _ _ q27); intro capture); rfl
@[simp] theorem span_hot (i : z.loc) : span (hot z i) = z.D := by (suffices q0 : ∀ (capture : Frame) (i : capture.K.V), hurdle capture (some i) = capture.depth from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Frame) (q9 : Rep q7 z.f q8) => have q16 := (fun (q10 : Reidx q7)
                                                                        (q11 : (i : ShelfModel.Sample) → Option (q8 (q10.run i)).K.V) (q12 : Rep q10.stage (hot z i) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                        (fixed Frame) _ z.f _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Option ρ.2.K.V) (modes z) _ (hot z i) _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _ (fixed ℝ) _ q14
                                                                        (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _
                                                                        (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ z.f _ q8 (@Transfer.Prog.models_empty q7) q9)) q16 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Frame) q18 :)
                                                                      have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q31 := (fun (q4 : Reidx q1)
                                                                        (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).K.V) (q6 : Rep q4.stage i q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                        (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V)
                                                                        (Input.loc z) _ i _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q22 :); have q24 := (@Transfer.Prog.models_push q4.stage
                                                                        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (hot z i) (fun i =>
                                                                        ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => some (q5 i)) q21 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q24 :);
                                                                        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.D._proof_1 z) _ q21 :); have q27 := (Transfer.tr_eq _ _ (span (hot z i)) (Input.D z) _ _ q25 q26 :);
                                                                        have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 (q4.run q28)) (q5 q28) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q27 q29) :) :);
                                                                        (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                                        (@Transfer.Prog.models_empty q1) q3)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q33 :)
                                                                      exact Transfer.doneClose _ _ q35); clear i; intro capture i); rfl

theorem span_size (v : Mode z) : 0 ≤ span v ∧ z.G.Mod (span v) := by
  have : span v = 1 ∨ span v = z.D := by (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V), hurdle capture v = 1 ∨ hurdle capture v = capture.depth from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Frame) (q9 : Rep q7 z.f q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Option (q8
                                               (q10.run i)).K.V) (q12 : Rep q10.stage v q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q8 (q10.run i))
                                               (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q11 q13 q12 :);
                                               have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _ (fixed ℝ) _ q14 (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :);
                                               (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ z.f _ q8 (@Transfer.Prog.models_empty q7) q9)) q16 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Frame) q18 :)
                                             have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                               (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                               (Rep.reidx q3 q4) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (Transfer.doneClose _ _ q20) _ q22 :); have q24 := (Transfer.tr_eq _ _ (span v) _ _ _ q23 (@Transfer.tr_std q4.stage ℝ 1) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (Input.D._proof_1 z) _ q21 :); have q26 := (Transfer.tr_eq _ _ (span v) (Input.D z) _ _ q23 q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 (q4.run q27)) (q5 q27) :);
                                               have q29 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q24 q26) q28 :); (Transfer.doneBase q4.stage _ q29 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                               (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
                                             exact Transfer.doneClose _ _ q34); clear v; intro capture v); cases v <;> simp [hurdle]
  cases this <;> (first
                  | (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 := span v
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                     have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                     have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                     have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 q2 q6)
                     have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q12)
                     have q14 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) qi1)
                     have q17 := fun (q8 : ¬Tropic.Promo q5 true q6 q2) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (@Tropic.Lin.ofNotPromo q5 _ q6 _ q2 _ q11 q8) (Tropic.Pack.spot
                       (Nat.pow 7 2)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q14) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                                       (Tropic.Step.pos_one q5) :)
                     have q19 := fun (q7 : ¬Tropic.Good q5 true false q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.sign_cover _ _ q7)
                     have q24 := fun (q22 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
                     let q26 := Tropic.Step.two q5
                     have q27 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) qi1)
                     have q30 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q17)
                     have q32 := fun (q25 : ¬Tropic.Cmp q5 q26 q2 q6) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q25) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q9 q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ q12) _ q28 :);
                       (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) q11 (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q29 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q30 :)
                     have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q17)
                     have q34 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (Classical.byContradiction q32) (Tropic.Step.cmp_link _ q26 _ _ q33 q24) (Tropic.Mag.twoMark q5 (Scale.v z.G))
                     have q35 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                     have q37 := fun (q1 : ¬(0 ≤ q2 ∧ Scale.Mod z.G q2)) => have q21 := (fun (q3 : Tropic.Cmp q5 (Scale.v z.G) q2 q6) => have q20 := (@And.intro (0 ≤ q2) (Scale.Mod z.G q2) (Classical.byContradiction q19) q3 :);
                       (q1 q20 :) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q21 q24 _ q34 q35 :); (Tropic.Mag.finish _ _ q36 :)
                     exact Classical.byContradiction q37)
                  | (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 := span v
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     let q8 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Input.L z)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q2
                                                       (Input.D z)) (Tropic.fork q5 4 (fun h => Input.D z) fun h => Tropic.Op.sub q5 (Input.J z) (Input.l z)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Input.l z) (Tropic.fork q5 7
                       (fun h => Input.J z) fun h => Tropic.Op.sub q5 (Input.l z) (Input.L z))) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 (Input.D z) (Input.B z)) (Tropic.fork q5 10 (fun h => Input.B z) fun h => Tropic.Op.sub q5
                       (Input.B z) (Input.l z)))) }
                     have q9 := Tropic.spot_intro q5 q8 3 (Tropic.Op.sub q5 q2 (Input.D z)) 19 rfl rfl
                     have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 4 (Input.D z) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 (Input.D z))
                     have q11 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
                     have q12 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q5 q8 4 (Input.D z) 19 rfl rfl) (@And.left _ _ (@And.right _ _ (@Input.d_size z)))
                     have q13 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) qi1)
                     have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q12 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q9 q13)
                     have q16 := fun (q7 : ¬Tropic.Good q5 true false q2) => Tropic.Lin.finish q5 q8 true q2 false (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                       (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q14) 0 (@Tropic.checked q5 q8 _ 19 rfl rfl) q7
                     have q21 := fun (q19 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
                     have q22 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                     have q24 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (@Tropic.Lin.rzPlus q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 6 _ 19 rfl rfl) _ _
                       (Tropic.spot_intro q5 q8 7 (Input.J z) 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 8 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q8 2 (Input.L z) 19 rfl rfl) _ _
                       (@Tropic.spot_intro q5 q8 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                     have q25 := Tropic.spot_intro q5 q8 5 (Tropic.Op.sub q5 (Input.J z) (Input.l z)) 19 rfl rfl
                     have q26 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                     have q27 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.J z) (Input.l z))) (Tropic.Op.leSub q5 (Input.J z) (Input.l z)) q26
                     have q28 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q25 q27
                     have q29 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q28
                     have q31 := Tropic.spot_intro q5 q8 8 (Tropic.Op.sub q5 (Input.l z) (Input.L z)) 19 rfl rfl
                     have q32 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.l z) (Input.L z))) (Tropic.Op.leSub q5 (Input.l z) (Input.L z)) (And.left q22)
                     have q33 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q31 q32
                     have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q38 := Tropic.Step.two q5
                     have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q38 (Input.J z) q6) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                     have q40 := fun (q35 : Tropic.Good q5 true true (Input.J z)) => have q36 := (Tropic.Step.sign_zero q5 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q35 :); (Tropic.Step.cmp_z _ _ _ _ q39 q36 :)
                     have q42 := fun (q23 : ¬Tropic.Promo q5 true (Input.J z) (Input.L z)) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 (Input.L z) 19 rfl rfl) q23 :); have q34 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q33 :);
                       (Tropic.Lin.finish q5 q8 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q5 q8 7 (Input.J z) 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                          (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q34) 0 (@Tropic.checked q5 q8 _ 19 rfl rfl) q40 :)
                     have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                     have q44 := Tropic.Step.cmp_link _ q38 _ _ q43 (Tropic.Step.cmp_z _ _ _ _ q39)
                     have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 (Input.L z) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q8 0 q6 19 rfl rfl) (And.right q22) q44 (Tropic.Mag.rootMark q5 (Scale.v z.G))
                     have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q8 _ q10 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 9 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 10 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q8 4
                       (Input.D z) 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 11 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 6 _ 19 rfl rfl) _ _
                       (@Tropic.spot_intro q5 q8 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q8 _ _ q31 _ _ (Tropic.spot_intro q5 q8 2 (Input.L z) 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 6 _ 19 rfl rfl)
                       (@Tropic.Op.subRow q5 _ _)))
                     have q48 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) qi1)
                     have q49 := Tropic.spot_intro q5 q8 9 (Tropic.Op.sub q5 (Input.D z) (Input.B z)) 19 rfl rfl
                     have q50 := And.left (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                     have q51 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.D z) (Input.B z))) (Tropic.Op.leSub q5 (Input.D z) (Input.B z)) q50
                     have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q9 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q49 q51)
                     have q53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q47) _ q52
                     have q54 := Tropic.spot_intro q5 q8 11 (Tropic.Op.sub q5 (Input.B z) (Input.l z)) 19 rfl rfl
                     have q55 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                     have q56 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.B z) (Input.l z))) (Tropic.Op.leSub q5 (Input.B z) (Input.l z)) q55
                     have q66 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                     have q68 := fun (q1 : ¬(0 ≤ q2 ∧ Scale.Mod z.G q2)) => have q18 := (fun (q3 : Tropic.Cmp q5 (Scale.v z.G) q2 q6) => have q17 := (@And.intro (0 ≤ q2) (Scale.Mod z.G q2) (Classical.byContradiction q16) q3 :);
                       (q1 q17 :) :); have q62 := (fun (q60 : Tropic.Good q5 true true q2) => have q61 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q16) q60 :); (Tropic.Step.cmp_z _ _ _ _ q18 q61 :) :); have q64 := (fun
                       (q46 : ¬Tropic.Cmp q5 q38 q2 (Input.L z)) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q8 2 (Input.L z) 19 rfl rfl) q46 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 19 2))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q32) :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q54 q56) _ q58 :); (Tropic.Lin.finish q5 q8 true q2 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q8 1 q2 19 rfl rfl) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                       (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                       (Tropic.Lin.plus _ _ _ _ _ q53 _ q59) 0 (@Tropic.checked q5 q8 _ 19 rfl rfl) q62 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q8 2
                       (Input.L z) 19 rfl rfl) (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q5 (Scale.v z.G)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q5 q8 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 q2 19 rfl rfl) q18 q21 _ (Tropic.Mag.plus _ _ _ _ q45 _ q65) q66 :); (Tropic.Mag.finish _ _ q67 :)
                     exact Classical.byContradiction q68))

namespace Batch
variable (ω : Oracle.Eye) (v : Mode z) {a : z.sig.Wire} (x : Batch a)

def plan (h : x.Ready) : Plan a := x.rawPlan _ h.sings

theorem legal_plan : Legal (@plan z) := by unfold plan; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_rawPlan J_2) (Plot.app
                                             (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                             (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (fun ρ => Voice.std ρ.2) (Transfer.Prog.plot_push
                                             ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val (Plot.app
                                             (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))) (plot_proof fun i => Ready.sings (x_2 i))

/-- Batch zone at one mode. -/
def pane (h : x.Ready) := (Slice ω v).zone (x.plan h)

theorem legal_pane :
    Legal (@pane z ω v) := by unfold pane; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Lab.legal_zone (Slice ω v) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_plan J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
      (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_proof fun i => x_2 i))

theorem shows (h : x.Ready) : Shows (x.scene v) (x.pane ω v h) :=
  (depicts_raw _ _ h.sings).shows

/-- Same zone with other voice, by same depiction. -/
theorem zone_rawPlan (h : x.Ready) {r} (s : x.Sings r) :
    (Slice ω v).zone (x.rawPlan _ s) = x.pane ω v h :=
  (depicts_raw _ _ s).shows.eq (x.shows _ _ h)

variable {b : z.sig.Wire}

set_option maxHeartbeats 4000000 in
def scan (f : z.sig.Arr a b) : Scan x.stage := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Shape
  (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (fun ρ => Shot (Bundle.ctx (delta% (delta% (delta% ρ.1).1).2)).Ω) (fun ρ =>
  { Dest := Shape.Label (delta% (delta% ρ.1).2), fn := DFunLike.coe (liftHom (delta% ρ.2)) }) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C)
  (delta% ρ.2)) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Input.Map z a b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle
  (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens
  (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
  (delta% z.2)) (delta% a.1)) x) (delta% b.1)) f) (scans (stage x)) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape
                                                      (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q37 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g)
                                                      (q9 : Rep q7.stage b.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
                                                      (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q7.run i)) q10
                                                      (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q12 :); have q35 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q7.run (q14.run i))) (q8 (q14.run i)))
                                                      (q16 : Rep q14.stage f q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i))))
                                                      (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
                                                      (fun i => q5 (q7.run (q14.run i))) q17 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q7) q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                                      (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q18 :); have q34 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q7.run (q14.run (q20.run i))))).C)
                                                      (q5 (q7.run (q14.run (q20.run i))))) (q22 : Rep q20.stage x q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q20 :);
                                                      have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :);
                                                      have q25 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q7) q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
                                                      (fun i => q5 (q7.run (q14.run (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q21 q26 q22 :);
                                                      have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) _ b.val _ (fun i => q8 (q14.run (q20.run i))) q27 (@Rep.reidx _ _ _ b.val _
                                                      (@Rep.reidx _ _ _ b.val q8 q9 q14) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z a b) _ f _ (fun i => q15 (q20.run i)) q28
                                                      (@Rep.reidx _ _ _ f q15 q16 q20) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q27 :); have q31 := (@Transfer.Prog.models_push q20.stage
                                                      ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)
                                                      (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q20.run i))))⟩) (fun i => Bundle.ctx (q21 i)) q24 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q31 :);
                                                      have q33 := (@Transfer.Prog.fits q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.2)
                                                      (fun ρ => Shot (Bundle.ctx ρ.1.1.2).Ω) (fun ρ => { Dest := Shape.Label ρ.1.2, fn := DFunLike.coe (liftHom ρ.2) }) (Transfer.Prog.push
                                                      ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z a b) (Transfer.Prog.push
                                                      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) (Transfer.Prog.push
                                                      ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
                                                      (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) b.val) f) (scans (stage x)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run
                                                      (q14.run (q20.run i))))⟩, q5 (q7.run (q14.run (q20.run i)))⟩, q21 i⟩, q8 (q14.run (q20.run i))⟩, q15 (q20.run i)⟩) q29 q32 :); (Transfer.doneBase q20.stage _ q33 :) :);
                                                      (Transfer.discharge _ _ (batches a) _ _ q19 q34 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q13 q35 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q37 :) :);
                                                      (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                      (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q41 :)
                                                    exact Transfer.doneClose _ _ q43))

/-- Image length by tap price. -/
theorem image_record (h : x.Ready) (f : z.sig.Arr a b) :
    Record ω ((x.scan f).tap v (span v)) ((x.pane ω v h).image f).dim := by
  let g := (x.scan f).good h v ((span_size v).2)
  refine ⟨g,?_⟩
  have e := ((x.shows ω v h).image f).reads
  have d := e.eq (g.reads ω) h.on (by
    (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) (x : Bundle (Catalog.tokens F.C) capture) (v : Option F.K.V) (capture_1 : Shape F.g) (f : Shape.Hom capture capture_1) (w : Oracle.World), Window F (Bundle.ctx x) w → Mold.invoice
       (Mold.map (Kiln.glass x v (OfNat.ofNat (nat_lit 0))) f) w = (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens F.C)) (F.reader.table (E := F.extra) (book := F.book) w) v (Tape.tap (α := Catalog.Sym
       (Catalog.tokens F.C)) (Bundle.ctx x) (hurdle F v) (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
       (Catalog.tokens F.C))) { Dest := Shape.Label capture_1, fn := DFunLike.coe (β := fun (x : Shape.Label capture) => Shape.Label capture_1) (liftHom f) })
       (Shot.fn { Dest := Shape.Label capture_1, fn := DFunLike.coe (β := fun (x : Shape.Label capture) => Shape.Label capture_1) (liftHom f) }))) w from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := Input.shapes z
        let q33 := Input.Map z a b
        let q43 := stage x
        let q47 := Scene.invoice (Scene.map (scene x v) f)
        have q48 := @Scene.invoice._proof_1 z b v (Scene.map (scene x v) f)
        let q65 := Scan.tap (scan x f) v (span v)
        let q66 := Reel.reader q65
        have q81 := fun (q68 : ShelfModel.Stage) => have q79 := (fun (q69 : ShelfModel.Sample → Frame) (q70 : Rep q68 z.f q69) => have q77 := (fun (q71 : Reidx q68) (q72 : (i : ShelfModel.Sample) → Option (q69 (q71.run i)).K.V)
          (q73 : Rep q71.stage v q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q69 (q71.run i)) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx q70 q71) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q72 q74 q73 :); have q76 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => hurdle ρ.1.2 ρ.2) _ (fixed ℝ) _ q75
          (@Transfer.tr_std q71.stage Type ℝ) :); (Transfer.doneBase q71.stage _ q76 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q68 _ _ _ _ (@Transfer.Prog.models_push q68 (PUnit.{1}) _ _ _ z.f _ q69
          (@Transfer.Prog.models_empty q68) q70)) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 2) Frame) q79 :)
        have q126 := fun (q85 : ShelfModel.Stage) => have q124 := (fun (q86 : ShelfModel.Sample → Frame) (q87 : Rep q85 z.f q86) => have q122 := (fun (q88 : Reidx q85) (q89 : (i : ShelfModel.Sample) → Shape (q86 (q88.run i)).g)
          (q90 : Rep q88.stage a.val q89) => have q120 := (fun (q91 : Reidx q88.stage) (q92 : (i : ShelfModel.Sample) → Shape (q86 (q88.run (q91.run i))).g) (q93 : Rep q91.stage b.val q92) => have q94 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q86 (q88.run (q91.run i))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q87 q88) q91) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q9 _ a.val _ (fun i => q89 (q91.run i)) q94 (@Rep.reidx _ q9 _ a.val q89 q90 q91) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ q92 q95 q93 :);
          have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q96 :); have q119 := (fun (q98 : Reidx q91.stage) (q99 : (i : ShelfModel.Sample) → Shape.Hom (q89 (q91.run (q98.run i))) (q92 (q98.run i)))
          (q100 : Rep q98.stage f q99) => have q101 := (Rep.reidx (Rep.reidx (Rep.reidx q87 q88) q91) q98 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q86 (q88.run (q91.run (q98.run i))))
          (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q89 (q91.run (q98.run i))) q102 (@Rep.reidx _ q9 _ a.val _
          (@Rep.reidx _ q9 _ a.val q89 q90 q91) q98) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q103 :); have q118 := (fun (q105 : Reidx q98.stage)
          (q106 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q86 (q88.run (q91.run (q98.run (q105.run i))))).C) (q89 (q91.run (q98.run (q105.run i))))) (q107 : Rep q105.stage x q106) => have q108 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q86 (q88.run (q91.run (q98.run (q105.run i))))) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx q101 q105) :); have q109 := (Rep.reidx (@Rep.reidx _ q9 _ a.val _
          (@Rep.reidx _ q9 _ a.val q89 q90 q91) q98) q105 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q89 (q91.run (q98.run (q105.run i)))) q108 q109 :);
          have q111 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q106 q110 q107 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q9 _ b.val _ (fun i => q92 (q98.run
          (q105.run i))) q111 (@Rep.reidx _ q9 _ b.val _ (@Rep.reidx _ q9 _ b.val q92 q93 q98) q105) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) q33 _ f _ (fun i => q99 (q105.run i)) q112
          (@Rep.reidx _ q33 _ f q99 q100 q105) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q111 :); have q115 := (@Transfer.Prog.models_push q105.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q43 (fun i => ⟨PUnit.unit, q86 (q88.run (q91.run (q98.run (q105.run i))))⟩) (fun i => Bundle.ctx
          (q106 i)) q108 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q115 :); have q117 := (@Transfer.Prog.fits q105.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.2) (fun ρ => Shot (Bundle.ctx ρ.1.1.2).Ω) (fun ρ => { Dest := Shape.Label ρ.1.2, fn := DFunLike.coe (liftHom ρ.2) }) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) q33 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) b.val) f) (scans q43) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q86 (q88.run (q91.run (q98.run (q105.run i))))⟩, q89
          (q91.run (q98.run (q105.run i)))⟩, q106 i⟩, q92 (q98.run (q105.run i))⟩, q99 (q105.run i)⟩) q113 q116 :); (Transfer.doneBase q105.stage _ q117 :) :); (Transfer.discharge _ _ (batches a) _ _ q104 q118 :) :);
          (Transfer.discharge _ _ q33 _ _ q97 q119 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q85 _ _ z.f q86 q87 q88))) q120 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q85 _ _ _ _ (@Transfer.Prog.models_push q85 (PUnit.{1}) _ _ _ z.f _ q86
          (@Transfer.Prog.models_empty q85) q87)) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 2) Frame) q124 :)
        have q155 := fun (q1 : ShelfModel.Stage) => have q153 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q151 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q149 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q11 :); have q148 := (fun (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q13.run i)))).C) (q7 (q13.run i)))
          (q15 : Rep q13.stage x q14) => have q146 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q6.run (q13.run (q16.run i))))).K.V) (q18 : Rep q16.stage v q17) => have q19 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q6) q13) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q13.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q19 :);
          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q20 :); have q145 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run (q13.run (q16.run (q22.run i)))))).g)
          (q24 : Rep q22.stage b.val q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q13.run (q16.run (q22.run i)))))) (@Transfer.Prog.models_empty q22.stage)
          (@Rep.reidx _ _ _ z.f _ q19 q22) :); have q26 := (Rep.reidx (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val q7 q8 q13) q16) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7
          (q13.run (q16.run (q22.run i)))) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ q23 q27 q24 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q28 :);
          have q144 := (fun (q30 : Reidx q22.stage) (q31 : (i : ShelfModel.Sample) → Shape.Hom (q7 (q13.run (q16.run (q22.run (q30.run i))))) (q23 (q30.run i))) (q32 : Rep q30.stage f q31) => have q137 := (fun (q34 : Obj.El Oracle.Worlds)
          (q35 : Reidx q30.stage) (q36 : ShelfModel.Sample → Oracle.World) (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q13.run (q16.run
          (q22.run (q30.run (q35.run i)))))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q19 q22) q30) q35) :); have q39 := (Rep.reidx (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q14 q15 q16) q22) q30) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q13.run (q16.run (q22.run (q30.run (q35.run i)))))) q38
          (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val _ q26 q30) q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q14 (q16.run (q22.run (q30.run
          (q35.run i))))) q40 q39 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q41 :); have q44 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q43 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))⟩)
          (fun i => Bundle.ctx (q14 (q16.run (q22.run (q30.run (q35.run i)))))) q38 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q34 _ q36 q44 q37 :); have q46 := (Transfer.Prog.tr_readProp _
          (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q17 (q22.run (q30.run (q35.run i)))) q38 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
          (@Rep.reidx _ _ _ v q17 q18 q22) q30) q35) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ b.val _ (fun i => q23 (q30.run (q35.run i))) q49 (@Rep.reidx _ q9 _ b.val _
          (@Rep.reidx _ q9 _ b.val q23 q24 q30) q35) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q9 _ a.val _ (fun i => q7 (q13.run (q16.run (q22.run (q30.run (q35.run i)))))) q49 (@Rep.reidx _ q9 _ a.val _
          (@Rep.reidx _ q9 _ a.val _ q26 q30) q35) :); have q52 := (Rep.reidx (@Rep.reidx _ q9 _ b.val q23 q24 q30) q35 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q9 _ b.val _ (fun i => q23 (q30.run
          (q35.run i))) q51 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q17 (q22.run (q30.run (q35.run i)))) q41 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
          (@Rep.reidx _ _ _ v q17 q18 q22) q30) q35) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@scene._proof_1 z a x v) _ q54 :); have q56 := (@Transfer.Prog.models_push q35.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes v a) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q9 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q9 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) a.val) b.val) (scene x v) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q13.run
          (q16.run (q22.run (q30.run (q35.run i)))))))⟩, q17 (q22.run (q30.run (q35.run i)))⟩, q7 (q13.run (q16.run (q22.run (q30.run (q35.run i)))))⟩, q23 (q30.run (q35.run i))⟩) (fun i => Kiln.glass (q14 (q16.run (q22.run (q30.run
          (q35.run i))))) (q17 (q22.run (q30.run (q35.run i)))) 0) q53 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q33 _ f _ (fun i => q31 (q35.run i)) q56 (@Rep.reidx _ q33 _ f q31 q32 q35) :);
          have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.map._proof_1 z a b v (scene x v) f) _ q57 :); have q59 := (@Transfer.Prog.models_push q35.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ =>
          Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes v b) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) b.val) (Scene.map (scene x v) f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))⟩, q17
          (q22.run (q30.run (q35.run i)))⟩, q23 (q30.run (q35.run i))⟩) (fun i => Mold.map (Kiln.glass (q14 (q16.run (q22.run (q30.run (q35.run i))))) (q17 (q22.run (q30.run (q35.run i)))) 0) (q31 (q35.run i))) q50 q58 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage Type Oracle.World) :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q60 (@Transfer.tr_std q35.stage Type ℝ) :); have q62 := (@Transfer.Prog.models_push q35.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q47 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Mold.invoice (Mold.map (Kiln.glass (q14 (q16.run (q22.run (q30.run (q35.run i))))) (q17 (q22.run
          (q30.run (q35.run i)))) 0) (q31 (q35.run i)))) q61 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q34 _ q36 q62 q37 :);
          have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q47 q34) _ q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q17 (q22.run (q30.run
          (q35.run i)))) q44 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q17 q18 q22) q30) q35) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q49 :);
          have q83 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q43 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))⟩, q17 (q22.run
          (q30.run (q35.run i)))⟩) (fun i => Bundle.ctx (q14 (q16.run (q22.run (q30.run (q35.run i)))))) q49 q42 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (span v) _ (fun i => hurdle (q2 (q4.run (q6.run (q13.run
          (q16.run (q22.run (q30.run (q35.run i)))))))) (q17 (q22.run (q30.run (q35.run i))))) q83 q82 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q126) _ (@Transfer.Prog.models_push _ _ _ q33 _ f _ _
          (@Transfer.Prog.models_push _ _ _ q9 _ b.val _ _ q41 q52) (@Rep.reidx _ q33 _ f q31 q32 q35)) :); have q128 := (@Transfer.Prog.models_push q35.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q43) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q43) (span v)) (scan x f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))⟩, q17 (q22.run
          (q30.run (q35.run i)))⟩, Bundle.ctx (q14 (q16.run (q22.run (q30.run (q35.run i)))))⟩, hurdle (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))) (q17 (q22.run (q30.run (q35.run i))))⟩) (fun i =>
          { Dest := Shape.Label (q23 (q30.run (q35.run i))), fn := DFunLike.coe (liftHom (q31 (q35.run i))) }) q84 q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z q43 (scan x f) v (span v)) _ q128 :);
          have q130 := (@Transfer.Prog.models_push q35.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q43 v)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q43) v) q65 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))⟩, Bundle.ctx (q14
          (q16.run (q22.run (q30.run (q35.run i)))))⟩, q17 (q22.run (q30.run (q35.run i)))⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run
          (q35.run i)))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run (q30.run (q35.run i)))))) (hurdle (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))) (q17 (q22.run (q30.run (q35.run i))))) (X := Shot.Dest
          (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run (q30.run
          (q35.run i))))))) { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q6.run (q13.run
                                (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i)))))) →+ Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g)
                                (q23 (q30.run (q35.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i))))))) =>
                                Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i)))) (liftHom (q31 (q35.run i))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run
                       (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i)))))) →+ Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run
                       (q35.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i))))))) => Shape.Label (g := (q2 (q4.run
                       (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i)))) (liftHom (q31 (q35.run i))) })) q67 q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Reel.reader._proof_1 z q43 v q65) _ q130 :); have q132 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q66 (fun i =>
          ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).C)) (c := Bundle.ctx (q14
          (q16.run (q22.run (q30.run (q35.run i)))))) (Reader.table (E := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).extra) (book := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run
          (q35.run i)))))))).book) (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).reader w) (q17 (q22.run (q30.run (q35.run i)))) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run
          (q22.run (q30.run (q35.run i)))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run (q30.run (q35.run i)))))) (hurdle (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))) (q17 (q22.run (q30.run (q35.run i)))))
          (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run (q30.run
          (q35.run i))))))) { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q6.run (q13.run
                                (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i)))))) →+ Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g)
                                (q23 (q30.run (q35.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i))))))) =>
                                Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i)))) (liftHom (q31 (q35.run i))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run
                       (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i)))))) →+ Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run
                       (q35.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run (q35.run i))))))) => Shape.Label (g := (q2 (q4.run
                       (q6.run (q13.run (q16.run (q22.run (q30.run (q35.run i)))))))).g) (q23 (q30.run (q35.run i)))) (liftHom (q31 (q35.run i))) }))) q61 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Oracle.Worlds _ q34 _ q36 q132 q37 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q66 q34) _ q133 :); have q135 := (Transfer.tr_eq _ _ (ieval q47 q34)
          (ieval q66 q34) _ _ q64 q134 :); (Transfer.tr_arrow (window q43 q34) _ _ _ q46 q135 :) :); have q138 := (@Transfer.tr_all q30.stage Oracle.Worlds (fun i => Oracle.World) (fun w => window q43 w → ieval q47 w = ieval q66 w) (fun
          (i : ShelfModel.Sample) (w : Oracle.World) => Window (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))) (Bundle.ctx (q14 (q16.run (q22.run (q30.run i))))) w → Mold.invoice (Mold.map (Kiln.glass (q14 (q16.run (q22.run
          (q30.run i)))) (q17 (q22.run (q30.run i))) (OfNat.ofNat (nat_lit 0))) (q31 i)) w = Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).C)) (c := Bundle.ctx (q14 (q16.run
          (q22.run (q30.run i))))) (Reader.table (E := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).extra) (book := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).book) (q2 (q4.run (q6.run (q13.run
          (q16.run (q22.run (q30.run i))))))).reader w) (q17 (q22.run (q30.run i))) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run
          (q30.run i))))) (hurdle (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))) (q17 (q22.run (q30.run i)))) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run
          (q30.run i))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run (q30.run i)))))) { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).g) (q23 (q30.run i)), fn := DFunLike.coe (β := fun
                                                                                        (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run i)))))) =>
                                                                                        Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).g) (q23 (q30.run i))) (liftHom (q31 i)) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).g) (q23 (q30.run i)), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run
                       (q30.run i))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run i)))))) => Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run i))))))).g) (q23 (q30.run i))) (liftHom (q31 i)) })))
          (@Transfer.tr_std q30.stage Type Oracle.World) q137 :); have q142 : (∀ (q139 : ShelfModel.Sample) (w : Oracle.World), Window (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))) (Bundle.ctx (q14 (q16.run (q22.run
                                                                    (q30.run q139))))) w → Mold.invoice (Mold.map (Kiln.glass (q14 (q16.run (q22.run (q30.run q139)))) (q17 (q22.run (q30.run q139))) (OfNat.ofNat (nat_lit 0)))
                                                                    (q31 q139)) w = (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).C))
                                                                    (c := Bundle.ctx (q14 (q16.run (q22.run (q30.run q139))))) (Reader.table (E := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).extra) (book := (q2
                                                                    (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).book) (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).reader w) (q17 (q22.run
                                                                    (q30.run q139))) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run
                                                                    (q30.run q139))))) (hurdle (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))) (q17 (q22.run (q30.run q139)))) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym
                                                                    (Catalog.tokens (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).C)) (Bundle.ctx (q14 (q16.run (q22.run
                                                                    (q30.run q139)))))) { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).g) (q23 (q30.run q139)), fn := DFunLike.coe (β := fun
                                                                                            (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run q139)))))) =>
                                                                                            Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).g) (q23 (q30.run q139))) (liftHom (q31 q139)) })
                                                                    (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).g) (q23 (q30.run q139)), fn := DFunLike.coe (β := fun
                                                                                 (x : Shape.Label (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).g) (q7 (q13.run (q16.run (q22.run (q30.run q139)))))) => Shape.Label
                                                                                 (g := (q2 (q4.run (q6.run (q13.run (q16.run (q22.run (q30.run q139))))))).g) (q23 (q30.run q139))) (liftHom (q31 q139)) }))) w) := (fun
          (q139 : ShelfModel.Sample) => let q140 := (q16.run (q22.run (q30.run q139)) :); (q0 (q2 (q4.run (q6.run (q13.run q140)))) (q7 (q13.run q140)) (q14 q140) (q17 (q22.run (q30.run q139))) (q23 (q30.run q139)) (q31 q139) :) :);
          (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q138 q142) :) :); (Transfer.discharge _ _ q33 _ _ q29 q144 :) :); (Transfer.discharge _ _ q9 _ _ q21 q145 :) :); (Transfer.discharge _ _ (modes z) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q6) q13))) q146 :) :); (Transfer.discharge _ _
          (batches a) _ _ q12 q148 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q149 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q153 :)
        exact Transfer.doneClose _ _ q155); clear v x image_record h f g e; intro F capture x v capture f)
    intro w hw
    simp [Mold.invoice,Mold.map,Mold.lock,Mold.stamp,Kiln.glass]
    exact sub_eq_self.mpr (hw.db.zero _))
  rw [d]; exact g.reads ω

theorem pane_dim (h : x.Ready) :
    (x.pane ω v h).dim = z.G.res (span v) * x.rate ω := by
  rw [← HX.Zone.image_id (x.pane ω v h),← (x.image_record ω v h _).fare]
  rw [Scan.step_like ω _ h (by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1), Function.Injective (α := (Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C)))
                                  (β := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) { Dest := Shape.Label capture_1, fn := DFunLike.coe (F := Shape.Label capture_1 →+ Shape.Label capture_1) (β := fun
                                                                                                                            (x : Shape.Label capture_1) => Shape.Label capture_1) (liftHom LinearMap.id) })
                                  (Shot.fn { Dest := Shape.Label capture_1, fn := DFunLike.coe (F := Shape.Label capture_1 →+ Shape.Label capture_1) (β := fun (x : Shape.Label capture_1) => Shape.Label capture_1)
                                               (liftHom LinearMap.id) }) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q7 := Input.shapes z
                                   have q59 := fun (q17 : ShelfModel.Stage) => have q57 := (fun (q18 : ShelfModel.Sample → Frame) (q19 : Rep q17 z.f q18) => have q55 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → Shape (q18
                                     (q20.run i)).g) (q22 : Rep q20.stage a.val q21) => have q53 := (fun (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → Shape (q18 (q20.run (q23.run i))).g) (q25 : Rep q23.stage a.val q24) =>
                                     have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q19 q20) q23) :);
                                     have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q21 (q23.run i)) q26 (@Rep.reidx _ q7 _ a.val q21 q22 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Shape ρ.1.2.g) q7 _ a.val _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q28 :); have q51 := (fun (q30 : Reidx q23.stage)
                                     (q31 : (i : ShelfModel.Sample) → Shape.Hom (q21 (q23.run (q30.run i))) (q24 (q30.run i))) (q32 : Rep q30.stage (HX.Knobs.id a) q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q20) q23) q30 :);
                                     have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run (q23.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q33 :);
                                     have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q21 (q23.run (q30.run i))) q34 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q21 q22 q23) q30) :);
                                     have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q35 :); have q50 := (fun (q37 : Reidx q30.stage) (q38 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q18
                                     (q20.run (q23.run (q30.run (q37.run i))))).C) (q21 (q23.run (q30.run (q37.run i))))) (q39 : Rep q37.stage x q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                     (fun i => q18 (q20.run (q23.run (q30.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q33 q37) :); have q41 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _
                                     (@Rep.reidx _ q7 _ a.val q21 q22 q23) q30) q37 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q21 (q23.run (q30.run (q37.run i)))) q40 q41 :);
                                     have q43 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q38 q42 q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ a.val _
                                     (fun i => q24 (q30.run (q37.run i))) q43 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q24 q25 q30) q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.2)
                                     (Input.Map z a a) _ (HX.Knobs.id a) _ (fun i => q31 (q37.run i)) q44 (@Rep.reidx _ _ _ _ q31 q32 q37) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q43 :);
                                     have q47 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                     (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q18 (q20.run (q23.run (q30.run (q37.run i))))⟩) (fun i => Bundle.ctx (q38 i)) q40 q46 :); have q48 := (Transfer.Prog.rep_readType _
                                     (fun ρ => Shot ρ.2.Ω) _ _ q47 :); have q49 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                     (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.2) (fun ρ => Shot (Bundle.ctx ρ.1.1.2).Ω) (fun ρ => { Dest := Shape.Label ρ.1.2, fn := DFunLike.coe (liftHom ρ.2) })
                                     (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z a a)
                                     (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push
                                     ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) a.val) (HX.Knobs.id a)) (scans (stage x)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q18 (q20.run (q23.run (q30.run
                                     (q37.run i))))⟩, q21 (q23.run (q30.run (q37.run i)))⟩, q38 i⟩, q24 (q30.run (q37.run i))⟩, q31 (q37.run i)⟩) q45 q48 :); (Transfer.doneBase q37.stage _ q49 :) :); (Transfer.discharge _ _
                                     (batches a) _ _ q36 q50 :) :); (Transfer.discharge _ _ (Input.Map z a a) _ _ q29 q51 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                     (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q17 _ _ z.f q18 q19 q20))) q53 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q17 _ _ _ _
                                     (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ z.f _ q18 (@Transfer.Prog.models_empty q17) q19)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Frame) q57 :)
                                   have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q73 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                     (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                     (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                     (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q9 :); have q72 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run i))).C) (q5 (q11.run i)))
                                     (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
                                     (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q12 (@Transfer.Prog.models_push _ _ _ q7 _ a.val _ _ q14
                                     (@Rep.reidx _ q7 _ a.val q5 q6 q11)) q13) :); have q16 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => Bundle.ctx (q12 i)) q14 q15 :);
                                     have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run i)) q14 (@Rep.reidx _ q7 _ a.val q5 q6 q11) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q12 q60 q13 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ a.val _ (fun i => q5 (q11.run i)) q61
                                     (Rep.reidx q6 q11) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q60 :); have q64 := (@Transfer.Prog.models_push q11.stage
                                     ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z a a) (Transfer.Prog.push
                                     ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
                                     (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                     (fixed Frame) Transfer.Prog.empty z.f) a.val) x) a.val) (HX.Knobs.id a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩, q5 (q11.run i)⟩) (fun i => LinearMap.id) q62 q63 :);
                                     have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q64 :); have q66 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
                                     (Catalog.tokens ρ.2.C))) (fun ρ => Shot ρ.2.Ω) (scans (stage x)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (scan x (HX.Knobs.id a)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Bundle.ctx (q12 i)⟩) (fun i =>
                                     { Dest := Shape.Label (q5 (q11.run i)), fn := DFunLike.coe (liftHom LinearMap.id) }) q16 q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Injective ρ.2.fn) _ _ q66 :); have q70 := (fun
                                     (q68 : ShelfModel.Sample) => q0 (q2 (q4.run (q11.run q68))) (q5 (q11.run q68)) (q12 q68) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q67 q70) :) :); (Transfer.discharge _ _
                                     (batches a) _ _ q10 q72 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                     (@Transfer.Prog.models_empty q1) q3)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q75 :)
                                   exact Transfer.doneClose _ _ q77); clear x pane_dim h; intro capture capture x); exact fun _ _ => _root_.id) _ (span_size v).2,
    max_eq_left (span_size v).1]

/-- Cold pane. -/
abbrev sale (h : x.Ready) := x.pane ω (cold z) h

theorem legal_sale : Legal (@sale z ω) := by unfold sale; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_pane ω (cold z) J_2) (Plot.app
                                               (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_proof fun i => x_2 i)

theorem sale_dim (h : x.Ready) : (x.sale ω h).dim = x.rate ω := by
  simp [sale,pane_dim]

theorem dim_reads (h : x.Ready) : Reads z ω x.stage.rateRead (x.sale ω h).dim := by
  rw [sale_dim]; exact h.rate_reads ω

theorem sale_record (h : x.Ready) (f : z.sig.Arr a b) :
    Record ω (x.scan f).one ((x.sale ω h).image f).dim := by
  simpa only [span_cold] using! x.image_record ω (cold z) h f

theorem scan_eq (h : x.Ready) (f : z.sig.Arr a b) :
    (x.scan f).h ω = ((x.sale ω h).image f).dim :=
  (x.sale_record ω h f).fare

/-- Cold batch zone at master. -/
abbrev zone (h : x.Ready) := x.sale Oracle.master h

theorem legal_zone : Legal (@zone z) := by unfold zone; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_sale Oracle.master J_2) (Plot.app
                                             (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                             (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_proof fun i => x_2 i)
