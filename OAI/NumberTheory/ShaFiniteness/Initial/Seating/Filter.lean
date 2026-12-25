-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Collect

/-!
# Local selector plans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Forge

open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine Classical
set_option synthInstance.maxSize 4096

variable {z : Input} {a b : z.sig.Wire}

/-- Extra output test outside a selected set of hot modes. -/
def outEye (F : Frame) (a : Shape F.g) (s : F.K.V → Prop) :
    (letters F).Sensor (port F a) :=
  fun i => if s i then 0 else eye F a i

lemma outEye_ok {F : Frame} {a : Shape F.g} {s} :
    SensorOk (outEye F a s) := by
  intro i
  unfold outEye; split
  · exact Frame.Valid.zero (r:=Voice.std a) i
  · exact ok_eye i

def outSensor (a : z.Reg) (s : IPred z.loc) : Sensor (socket a) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × ((delta% (delta% ρ.1).2).K.V → Prop)) (fun ρ => (letters (delta% (delta% (delta% ρ.1).1).2)).Sensor (port (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2))) (fun ρ => outEye (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => (delta% (delta% ρ.1).2).K.V → Prop)
    (IPred (Input.loc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) s)
    (sensors (socket a)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run i)).K.V) (@Transfer.Prog.models_empty q4.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q22 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run i))).K.V → Prop) (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13
         (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) _ s _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q13 :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
         (@socket._proof_1 z a) _ q14 :); have q19 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
         (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a) (fun i => ⟨PUnit.unit, letters (q2 (q4.run (q10.run i)))⟩) (fun i => port (q2 (q4.run (q10.run i))) (q5 (q10.run i))) q17 q18 :); have q20 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × (ρ.1.2.K.V → Prop)) (fun ρ => (letters ρ.1.1.2).Sensor (port ρ.1.1.2 ρ.1.2)) (fun ρ =>
         outEye ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) s) (sensors (socket a)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q20 :);
         (Transfer.doneBase q10.stage _ q21 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q9 q22 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q26 :)
       exact Transfer.doneClose _ _ q28))

namespace Plan
variable (E : Plan a) (s : IPred z.loc)

def filter : Plan a :=
  E.plus (Budget.see_ok (r := outSensor a s)
    ⟨((layout z).sense_eye a).1, by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (s : capture.K.V → Prop), SensorOk (outEye capture capture_1 s) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q43 := fun (q16 : ShelfModel.Stage) => have q41 := (fun (q17 : ShelfModel.Sample → Frame) (q18 : Rep q16 z.f q17) => have q39 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Shape (q17
                                          (q19.run i)).g) (q21 : Rep q19.stage a.val q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q17 (q19.run i)).K.V)
                                          (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q19.stage)
                                          (@Rep.reidx q16 _ _ z.f q17 q18 q19))) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q22
                                          (@Transfer.tr_std q19.stage Type Prop) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q37 := (fun (q25 : Reidx q19.stage) (q26 : (i : ShelfModel.Sample) → (q17
                                          (q19.run (q25.run i))).K.V → Prop) (q27 : Rep q25.stage s q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q17 (q19.run (q25.run i)))
                                          (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q18 q19) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q20
                                          (q25.run i)) q28 (@Rep.reidx _ _ _ a.val q20 q21 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) _ s _ q26 q29 q27 :);
                                          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q17 (q19.run
                                          (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q29 :); have q34 := (@Transfer.Prog.models_push q25.stage
                                          ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a) (fun i =>
                                          ⟨PUnit.unit, letters (q17 (q19.run (q25.run i)))⟩) (fun i => port (q17 (q19.run (q25.run i))) (q20 (q25.run i))) q32 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          ρ.1.2.Sensor ρ.2) _ _ q34 :); have q36 := (@Transfer.Prog.fits q25.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × (ρ.1.2.K.V → Prop)) (fun ρ => (letters ρ.1.1.2).Sensor
                                          (port ρ.1.1.2 ρ.1.2)) (fun ρ => outEye ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push
                                          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) s) (sensors (socket a)) (fun i =>
                                          ⟨⟨⟨PUnit.unit, q17 (q19.run (q25.run i))⟩, q20 (q25.run i)⟩, q26 i⟩) q30 q35 :); (Transfer.doneBase q25.stage _ q36 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q24 q37 :) :);
                                          (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ z.f _ q17 (@Transfer.Prog.models_empty q16) q18)) q39 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Frame) q41 :)
                                        have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                          (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run i)).K.V)
                                          (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q4.stage)
                                          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :);
                                          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q51 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run i))).K.V → Prop)
                                          (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                          (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13 (@Rep.reidx _ _ _ a.val q5 q6 q10)) :);
                                          have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                          (fixed Frame) Transfer.Prog.empty z.f) (socket a) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => port (q2 (q4.run (q10.run i))) (q5 (q10.run i))) q13 q14 :);
                                          have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13
                                          (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q45 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) (fun ρ => (letters ρ.1.2).Sensor ρ.2) (sensors
                                          (socket a)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
                                          (socket a)) (outSensor a s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, port (q2 (q4.run (q10.run i))) (q5 (q10.run i))⟩) (fun i => outEye (q2 (q4.run (q10.run i))) (q5 (q10.run i))
                                          (q11 i)) q15 q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => SensorOk ρ.2) _ _ q45 :); have q49 := (fun (q47 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run q47))) (q5 (q10.run q47))
                                          (q11 q47) :); (Transfer.doneBase q10.stage _ (Transfer.finish (Safe (outSensor a s)) _ q46 q49) :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q9 q51 :) :); (Transfer.discharge _ _
                                          (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q55 :)
                                        exact Transfer.doneClose _ _ q57); clear s; intro capture capture s); exact outEye_ok⟩ z.G.mod_zero E.good)

lemma zone_filter (i : z.loc) : (localAt i).zone (E.filter s) =
    if i ∈ s then (localAt i).zone E else ⊥ := by
  split_ifs with h
  · apply HX.Zone.eq_of_le_of_dim_ge ((localAt i).motor.plus_le E _)
    change Lab.length _ _ _ ≤ Lab.length _ _ _
    rw [Lab.length_eq_cost, Lab.length_eq_cost]
    refine sub_le_sub (Firing.mono _ _ (E.filter s).ok_lockup (sup_le_sup le_sup_left le_rfl)) ?_
    apply Firing.compare _ _ (E.filter s).ok E.ok
    change ∀ x p, Firing.panel (x := x) p _
      (E.g ⊔ {see (outSensor a s) 0 E.x}) ≤ _
    (suffices q0 : ∀ (capture : Frame) (s : capture.K.V → Prop) (i : capture.K.V), s i → ∀ (capture_1 : Finset (Alphabet.Claim (letters capture))) (capture_2 : Shape capture.g) (capture_3 : Alphabet.Expr (letters capture)
       (port capture capture_2)) (x : Slab (Catalog.Sym (Catalog.tokens capture.C))) (p : Assign x), Assign.panel p (some i)
       (capture_1 ∪ {{ target := port capture capture_2, sensor := outEye capture capture_2 s, offset := 0, expr := capture_3 }}) ≤ Assign.panel p (some i) capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q30 := claims (abc z)
        let q36 := HFinset q30
        let q37 := socket a
        let q69 := hot z i
        let q72 := see (outSensor a s) 0 E.x
        let q73 : (Guard (abc z)) := {q72}
        let q74 := E.g ⊔ q73
        have q111 := fun (q85 : ShelfModel.Stage) => have q109 := (fun (q86 : ShelfModel.Sample → Frame) (q87 : Rep q85 z.f q86) => have q107 := (fun (q88 : Reidx q85) (q89 : (i : ShelfModel.Sample) → Shape (q86 (q88.run i)).g)
          (q90 : Rep q88.stage a.val q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q86 (q88.run i)).K.V) (@Transfer.Prog.models_empty q88.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q88.stage) (@Rep.reidx q85 _ _ z.f q86 q87 q88))) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q91 (@Transfer.tr_std q88.stage Type Prop) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q105 := (fun (q94 : Reidx q88.stage)
          (q95 : (i : ShelfModel.Sample) → (q86 (q88.run (q94.run i))).K.V → Prop) (q96 : Rep q94.stage s q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q86 (q88.run (q94.run i)))
          (@Transfer.Prog.models_empty q94.stage) (Rep.reidx (Rep.reidx q87 q88) q94) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q89 (q94.run i)) q97
          (@Rep.reidx _ _ _ a.val q89 q90 q94) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) _ s _ q95 q98 q96 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
          (fixed Alphabet) _ (abc z) _ (fun i => letters (q86 (q88.run (q94.run i)))) (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q97) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _
          (@socket._proof_1 z a) _ q98 :); have q102 := (@Transfer.Prog.models_push q94.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
          (fixed Alphabet) Transfer.Prog.empty (abc z)) q37 (fun i => ⟨PUnit.unit, letters (q86 (q88.run (q94.run i)))⟩) (fun i => port (q86 (q88.run (q94.run i))) (q89 (q94.run i))) q100 q101 :); have q103 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q102 :); have q104 := (@Transfer.Prog.fits q94.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × (ρ.1.2.K.V → Prop)) (fun ρ => (letters ρ.1.1.2).Sensor (port ρ.1.1.2 ρ.1.2)) (fun ρ =>
          outEye ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) s) (sensors q37) (fun i => ⟨⟨⟨PUnit.unit, q86 (q88.run (q94.run i))⟩, q89 (q94.run i)⟩, q95 i⟩) q99 q103 :);
          (Transfer.doneBase q94.stage _ q104 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q93 q105 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q85 _ _ _ _ (@Transfer.Prog.models_push q85
          (PUnit.{1}) _ _ _ z.f _ q86 (@Transfer.Prog.models_empty q85) q87)) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 2) Frame) q109 :)
        have q149 := fun (q1 : ShelfModel.Stage) => have q147 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i =>
          (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q145 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → (q2 (q9.run i)).K.V → Prop) (q11 : Rep q9.stage s q10) => have q143 := (fun
          (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → (q2 (q9.run (q12.run i))).K.V) (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run
          (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q9.run (q12.run i))).K.V) (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q12.stage Type Prop) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) (fixed Prop)) _ s _ (fun i => q10 (q12.run i)) q18
          (@Rep.reidx _ _ _ s q10 q11 q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q13 q19 q14 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z)
          (fixed Prop) s i) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval s i) _ (fun i => q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) q21 :);
          have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :); have q142 := (fun (q24 : Reidx q12.stage) (q25 : ∀ (i : ShelfModel.Sample), q10 (q12.run (q24.run i)) (q13 (q24.run i))) =>
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q9.run (q12.run (q24.run i)))))
          (@Transfer.Prog.models_empty q24.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q30 _
          (fun i => Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q31 :); have q141 := (fun
          (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run i)))))))) (q35 : Rep q33.stage E.g q34) => have q139 := (fun (q38 : Reidx q33.stage)
          (q39 : (i : ShelfModel.Sample) → Shape (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i)))))).g) (q40 : Rep q38.stage a.val q39) => have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33) q38)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i))))))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q33.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q9) q12) q24) q33) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q39 q43 q40 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q44 :);
          have q46 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q37 (fun i =>
          ⟨PUnit.unit, letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i))))))⟩) (fun i => port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i)))))) (q39 i)) q42 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Alphabet.Expr ρ.1.2 ρ.2) _ _ q46 :); have q112 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q10 q11 q12) q24) q33) q38 :); have q138 := (fun (q48 : Reidx q38.stage)
          (q49 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i)))))))) (port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i))))
          (q50 : Rep q48.stage E.x q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33) q38) q48) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) _ _ q51 :); have q65 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q13 q14 q24) q33) q38) q48 :); have q132 := (fun (q53 : Bed z) (q54 : Reidx q48.stage)
          (q55 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))).C))) (q56 : Rep q54.stage q53 q55) => have q57 := (Rep.reidx (@Rep.reidx _ _ _ z.f _
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33) q38) q48) q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run
          (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))) (@Transfer.Prog.models_empty q54.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q53 _ q55 q58 q56 :);
          have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q59 :); have q130 := (fun (q61 : Firing q53) (q62 : Reidx q54.stage) (q63 : (i : ShelfModel.Sample) → Assign (q55 (q62.run i))) (q64 : Rep q62.stage q61 q63) =>
          have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (@Transfer.Prog.models_empty q62.stage)
          (@Rep.reidx _ _ _ z.f _ q57 q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))) q66 (Rep.reidx
          (Rep.reidx q65 q54) q62) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q67 :); have q70 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q69 (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))⟩) (fun i => some (q13 (q24.run
          (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) q66 q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ q53 _ (fun i => q55 (q62.run i)) q70
          (@Rep.reidx _ _ _ q53 q55 q56 q62) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q53 _ (fun i => q55 (q62.run i)) q66 (@Rep.reidx _ _ _ q53 q55 q56 q62) :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings q53) _ q61 _ q63 q75 q64 :); have q77 := (@Transfer.Prog.models_push q62.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings q53) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q53) q61) q69 (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run
          (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))⟩, q55 (q62.run i)⟩, q63 i⟩) (fun i => some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) q76 q68 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q30 _ (fun i => Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))))
          (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (abc._proof_1 z) _ q66))) :); have q79 := (Rep.reidx (@Rep.reidx _ q36 _ E.g _ (@Rep.reidx _ q36 _ E.g _ (@Rep.reidx _ q36 _ E.g q34 q35 q38) q48) q54) q62 :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset ρ.2) q36 _ E.g _ (fun i => q34 (q38.run (q48.run (q54.run (q62.run i))))) q78 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q39 (q48.run (q54.run
          (q62.run i)))) q66 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q39 q40 q48) q54) q62) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q81 :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))
          (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q66) :); have q84 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q37 (fun i => ⟨PUnit.unit, letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))⟩) (fun i =>
          port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i))))) q83 q82 :); have q113 := (Rep.reidx (Rep.reidx (Rep.reidx q112 q48) q54) q62 :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) _ s _ (fun i => q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) q81 q113 :);
          have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q114 :); have q116 := (@Transfer.Prog.models_push q62.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q37)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q37) (outSensor a s) (fun i =>
          ⟨⟨PUnit.unit, letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))⟩, port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run
          (q62.run i))))⟩) (fun i => outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
          (q62.run i))))))))) q84 q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q116 (@Transfer.tr_std q62.stage ℝ 0) :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q37) _ E.x _ (fun i => q49 (q54.run (q62.run i))) q117 (@Rep.reidx _ _ _ E.x _ (@Rep.reidx _ _ _ E.x q49 q50 q54) q62) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1
          (abc z) q37 (outSensor a s) 0 E.x) _ q118 :); have q120 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) Transfer.Prog.empty q30) q72 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))⟩) (fun i =>
          { target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
              (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run (q62.run i)) }) q78 q119 :);
          have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q30 q72) _ q120 :); have q122 := (@Transfer.Prog.models_push q62.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q36
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q30) E.g) q73 (fun i => ⟨⟨PUnit.unit, Alphabet.Claim
          (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))⟩, q34 (q38.run (q48.run (q54.run (q62.run i))))⟩) (fun i =>
          {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
               (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run (q62.run i)) }}) q80 q121 :);
          have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q30 E.g q73) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q36 _ q74 _ (fun i => q34
          (q38.run (q48.run (q54.run (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run
                                                           (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
                                                           (q62.run i)))))))), offset := 0, expr := q49 (q54.run (q62.run i)) }}) q77 q123 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Firing.panel._proof_1 z q53 q61 q69 q74) _ q124 :); have q126 := (@Transfer.Prog.models_push ((q62.stage : ShelfModel.Stage) :) ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (((fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) : ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)) → Type 1)) :) (((songs q53 q69) : Obj) :) (((Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q69) q53) : (Transfer.Prog.Env ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))))) :)
          (((Firing.panel q61 q69 q74) : (Song q53 q69)) :) (((fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))⟩, some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run
          (q62.run i)))))))⟩, q55 (q62.run i)⟩) : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))) :) (((fun i => Assign.panel (q63 i) (some (q13 (q24.run (q33.run
          (q38.run (q48.run (q54.run (q62.run i)))))))) (q34 (q38.run (q48.run (q54.run
          (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }})) : ((i : ShelfModel.Sample) → Test (Clock.ports (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))).K (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))
          (q55 (q62.run i)).A)) :) q71 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q53 q61 q69 E.g) _ (@Transfer.Prog.models_push _ _ _ q36 _ _ _ _ q77 q79) :);
          have q128 := (@Transfer.Prog.models_push q62.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test
          (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs q53 q69) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q53 q69) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q69) q53) (Firing.panel q61 q69 q74)) (Firing.panel q61 q69 E.g) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))⟩, some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))⟩, q55 (q62.run i)⟩, Assign.panel (q63 i) (some (q13
          (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) (q34 (q38.run (q48.run (q54.run
          (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run (q62.run i)) }})⟩)
          (fun i => Assign.panel (q63 i) (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) (q34 (q38.run (q48.run (q54.run (q62.run i)))))) q126 q127 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q128 :) :); (@Transfer.tr_all q54.stage (firings q53) (fun i => Assign (q55 i)) (fun p => Firing.panel p q69 q74 ≤ Firing.panel p q69 E.g) (fun i p => Assign.panel p (some (q13 (q24.run (q33.run (q38.run (q48.run
          (q54.run i))))))) (q34 (q38.run (q48.run (q54.run i))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))) (q39 (q48.run (q54.run i))), sensor := outEye (q2 (q9.run (q12.run (q24.run
                                                                        (q33.run (q38.run (q48.run (q54.run i)))))))) (q39 (q48.run (q54.run i))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i))))))), offset := 0, expr := q49
                                                                        (q54.run i) }}) ≤ Assign.panel p (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run i))))))) (q34 (q38.run (q48.run (q54.run i))))) q60 q130 :) :);
          have q133 := (Transfer.tr_all (beds z) _ (fun x => ∀ (p : Firing x), Firing.panel p q69 q74 ≤ Firing.panel p q69 E.g) (fun i x => ∀ (p : Assign x), Assign.panel p (some (q13 (q24.run (q33.run (q38.run (q48.run i)))))) (q34
          (q38.run (q48.run i)) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i)), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i))
                                       (q10 (q12.run (q24.run (q33.run (q38.run (q48.run i)))))), offset := 0, expr := q49 i }}) ≤ Assign.panel p (some (q13 (q24.run (q33.run (q38.run (q48.run i)))))) (q34 (q38.run
          (q48.run i)))) q52 q132 :); have q136 := (fun (q134 : ShelfModel.Sample) => q0 _ _ _ (q25 (q33.run (q38.run (q48.run q134)))) (q34 (q38.run (q48.run q134))) (q39 (q48.run q134)) (q49 q134) :); (Transfer.doneBase q48.stage _
          (Transfer.finish _ _ q133 q136) :) :); (Transfer.discharge _ _ (exprs q37) _ _ q47 q138 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33))) q139 :) :); (Transfer.discharge _ _ q36 _ _ q32 q141 :) :);
          (Transfer.dischargeProof _ _ _ h _ q23 q142 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q9))) q143 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q8 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q147 :)
        exact Transfer.doneClose _ _ q149); clear s zone_filter i h; intro capture s i h capture capture capture)
    intro x p; apply Assign.add_claim
    simp [Assign.probe,outEye,h]
  · symm; apply HX.Zone.eq_of_le_of_dim_ge bot_le
    rw [HX.Zone.dim_bot]
    change Lab.length _ _ _ ≤ _
    rw [Lab.length_eq_cost, sub_nonpos]
    apply Firing.compare _ _ (E.filter s).ok_lockup (E.filter s).ok
    let g : Guard (abc z) := E.g ⊔ {see (outSensor a s) 0 E.x}
    change ∀ x p, Firing.panel (x := x) p _
      (g ⊔ {see (seeAll a) 0 E.x}) ≤ Firing.panel _ _ g
    unfold g
    (suffices q0 : ∀ (capture : Frame) (s : capture.K.V → Prop) (i : capture.K.V), ¬s i → ∀ (capture_1 : Finset (Alphabet.Claim (letters capture))) (capture_2 : Shape capture.g) (capture_3 : Alphabet.Expr (letters capture)
       (port capture capture_2)) (x : Slab (Catalog.Sym (Catalog.tokens capture.C))) (p : Assign x), Assign.panel p (some i)
       (capture_1 ∪ {{ target := port capture capture_2, sensor := outEye capture capture_2 s, offset := 0, expr := capture_3 }} ∪ {{ target := port capture capture_2, sensor := eye capture capture_2, offset := 0, expr := capture_3 }}) ≤ Assign.panel p
       (some i) (capture_1 ∪ {{ target := port capture capture_2, sensor := outEye capture capture_2 s, offset := 0, expr := capture_3 }}) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q30 := claims (abc z)
        let q36 := HFinset q30
        let q37 := socket a
        let q69 := hot z i
        let q72 := see (outSensor a s) 0 E.x
        let q73 : (Guard (abc z)) := {q72}
        let q74 := E.g ⊔ q73
        let q75 := see (seeAll a) 0 E.x
        let q76 : (Guard (abc z)) := {q75}
        let q77 := q74 ⊔ q76
        have q114 := fun (q88 : ShelfModel.Stage) => have q112 := (fun (q89 : ShelfModel.Sample → Frame) (q90 : Rep q88 z.f q89) => have q110 := (fun (q91 : Reidx q88) (q92 : (i : ShelfModel.Sample) → Shape (q89 (q91.run i)).g)
          (q93 : Rep q91.stage a.val q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q89 (q91.run i)).K.V) (@Transfer.Prog.models_empty q91.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx q88 _ _ z.f q89 q90 q91))) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q94 (@Transfer.tr_std q91.stage Type Prop) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q95 :); have q108 := (fun (q97 : Reidx q91.stage)
          (q98 : (i : ShelfModel.Sample) → (q89 (q91.run (q97.run i))).K.V → Prop) (q99 : Rep q97.stage s q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q89 (q91.run (q97.run i)))
          (@Transfer.Prog.models_empty q97.stage) (Rep.reidx (Rep.reidx q90 q91) q97) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q92 (q97.run i)) q100
          (@Rep.reidx _ _ _ a.val q92 q93 q97) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) _ s _ q98 q101 q99 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
          (fixed Alphabet) _ (abc z) _ (fun i => letters (q89 (q91.run (q97.run i)))) (@Transfer.Prog.models_empty q97.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q100) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
          (@socket._proof_1 z a) _ q101 :); have q105 := (@Transfer.Prog.models_push q97.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
          (fixed Alphabet) Transfer.Prog.empty (abc z)) q37 (fun i => ⟨PUnit.unit, letters (q89 (q91.run (q97.run i)))⟩) (fun i => port (q89 (q91.run (q97.run i))) (q92 (q97.run i))) q103 q104 :); have q106 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q105 :); have q107 := (@Transfer.Prog.fits q97.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × (ρ.1.2.K.V → Prop)) (fun ρ => (letters ρ.1.1.2).Sensor (port ρ.1.1.2 ρ.1.2)) (fun ρ =>
          outEye ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) s) (sensors q37) (fun i => ⟨⟨⟨PUnit.unit, q89 (q91.run (q97.run i))⟩, q92 (q97.run i)⟩, q98 i⟩) q102 q106 :);
          (Transfer.doneBase q97.stage _ q107 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q96 q108 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q88 _ _ _ _ (@Transfer.Prog.models_push q88
          (PUnit.{1}) _ _ _ z.f _ q89 (@Transfer.Prog.models_empty q88) q90)) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 (Type 2) Frame) q112 :)
        have q163 := fun (q1 : ShelfModel.Stage) => have q161 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i =>
          (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q159 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → (q2 (q9.run i)).K.V → Prop) (q11 : Rep q9.stage s q10) => have q157 := (fun
          (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → (q2 (q9.run (q12.run i))).K.V) (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run
          (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q9.run (q12.run i))).K.V) (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q12.stage Type Prop) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) (fixed Prop)) _ s _ (fun i => q10 (q12.run i)) q18
          (@Rep.reidx _ _ _ s q10 q11 q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q13 q19 q14 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z)
          (fixed Prop) s i) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval s i) _ (fun i => q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) q21 :);
          have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :); have q155 := (fun (q24 : Reidx q12.stage) (q25 : ∀ (i : ShelfModel.Sample), ¬q10 (q12.run (q24.run i)) (q13 (q24.run i))) =>
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q9.run (q12.run (q24.run i)))))
          (@Transfer.Prog.models_empty q24.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q30 _
          (fun i => Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q31 :); have q154 := (fun
          (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run i)))))))) (q35 : Rep q33.stage E.g q34) => have q152 := (fun (q38 : Reidx q33.stage)
          (q39 : (i : ShelfModel.Sample) → Shape (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i)))))).g) (q40 : Rep q38.stage a.val q39) => have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33) q38)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i))))))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q33.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q9) q12) q24) q33) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q39 q43 q40 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q44 :);
          have q46 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q37 (fun i =>
          ⟨PUnit.unit, letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i))))))⟩) (fun i => port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run i)))))) (q39 i)) q42 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Alphabet.Expr ρ.1.2 ρ.2) _ _ q46 :); have q115 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q10 q11 q12) q24) q33) q38 :); have q151 := (fun (q48 : Reidx q38.stage)
          (q49 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i)))))))) (port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i))))
          (q50 : Rep q48.stage E.x q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33) q38) q48) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) _ _ q51 :); have q65 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q13 q14 q24) q33) q38) q48 :); have q145 := (fun (q53 : Bed z) (q54 : Reidx q48.stage)
          (q55 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))).C))) (q56 : Rep q54.stage q53 q55) => have q57 := (Rep.reidx (@Rep.reidx _ _ _ z.f _
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33) q38) q48) q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run
          (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))) (@Transfer.Prog.models_empty q54.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q53 _ q55 q58 q56 :);
          have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q59 :); have q143 := (fun (q61 : Firing q53) (q62 : Reidx q54.stage) (q63 : (i : ShelfModel.Sample) → Assign (q55 (q62.run i))) (q64 : Rep q62.stage q61 q63) =>
          have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (@Transfer.Prog.models_empty q62.stage)
          (@Rep.reidx _ _ _ z.f _ q57 q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))) q66 (Rep.reidx
          (Rep.reidx q65 q54) q62) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q67 :); have q70 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q69 (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))⟩) (fun i => some (q13 (q24.run
          (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) q66 q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ q53 _ (fun i => q55 (q62.run i)) q70
          (@Rep.reidx _ _ _ q53 q55 q56 q62) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q53 _ (fun i => q55 (q62.run i)) q66 (@Rep.reidx _ _ _ q53 q55 q56 q62) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings q53) _ q61 _ q63 q78 q64 :); have q80 := (@Transfer.Prog.models_push q62.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2) (firings q53) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q53) q61) q69 (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run
          (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))⟩, q55 (q62.run i)⟩, q63 i⟩) (fun i => some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) q79 q68 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q30 _ (fun i => Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))))
          (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (abc._proof_1 z) _ q66))) :); have q82 := (Rep.reidx (@Rep.reidx _ q36 _ E.g _ (@Rep.reidx _ q36 _ E.g _ (@Rep.reidx _ q36 _ E.g q34 q35 q38) q48) q54) q62 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset ρ.2) q36 _ E.g _ (fun i => q34 (q38.run (q48.run (q54.run (q62.run i))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q39 (q48.run (q54.run
          (q62.run i)))) q66 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q39 q40 q48) q54) q62) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q84 :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))
          (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q66) :); have q87 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q37 (fun i => ⟨PUnit.unit, letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))⟩) (fun i =>
          port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i))))) q86 q85 :); have q116 := (Rep.reidx (Rep.reidx (Rep.reidx q115 q48) q54) q62 :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) _ s _ (fun i => q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) q84 q116 :);
          have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q114) _ q117 :); have q119 := (@Transfer.Prog.models_push q62.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q37)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q37) (outSensor a s) (fun i =>
          ⟨⟨PUnit.unit, letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))⟩, port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run
          (q62.run i))))⟩) (fun i => outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
          (q62.run i))))))))) q87 q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q119 (@Transfer.tr_std q62.stage ℝ 0) :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q37) _ E.x _ (fun i => q49 (q54.run (q62.run i))) q120 (@Rep.reidx _ _ _ E.x _ (@Rep.reidx _ _ _ E.x q49 q50 q54) q62) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1
          (abc z) q37 (outSensor a s) 0 E.x) _ q121 :); have q123 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) Transfer.Prog.empty q30) q72 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))⟩) (fun i =>
          { target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
              (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run (q62.run i)) }) q81 q122 :);
          have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q30 q72) _ q123 :); have q125 := (@Transfer.Prog.models_push q62.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q36
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q30) E.g) q73 (fun i => ⟨⟨PUnit.unit, Alphabet.Claim
          (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))⟩, q34 (q38.run (q48.run (q54.run (q62.run i))))⟩) (fun i =>
          {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
               (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run (q62.run i)) }}) q83 q124 :);
          have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q30 E.g q73) _ q125 :); have q127 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q36
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q30) q74 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
          (q62.run i))))))))))⟩) (fun i => q34 (q38.run (q48.run (q54.run (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run
                                                                                                (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run
                                                                                                (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }}) q81 q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@seeAll._proof_1 z a) _ q84 :); have q129 := (@Transfer.Prog.models_push q62.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
          ρ.1.2.Sensor ρ.2) (sensors q37) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q37)
          (seeAll a) (fun i => ⟨⟨PUnit.unit, letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))⟩, port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39
          (q48.run (q54.run (q62.run i))))⟩) (fun i => eye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i))))) q87 q128 :); have q130 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q129 (@Transfer.tr_std q62.stage ℝ 0) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q37) _ E.x _ (fun i => q49 (q54.run (q62.run i))) q130
          (@Rep.reidx _ _ _ E.x _ (@Rep.reidx _ _ _ E.x q49 q50 q54) q62) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) q37 (seeAll a) 0 E.x) _ q131 :); have q133 := (@Transfer.Prog.models_push q62.stage
          ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q30) q75 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run
          (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))⟩) (fun i => { target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := eye (q2
                                                                                   (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }) q81 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q30 q75) _ q133 :); have q135 := (@Transfer.Prog.models_push q62.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2)
          (fun ρ => Finset ρ.1.2) q36 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q30) q74) q76 (fun i =>
          ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))))⟩, q34 (q38.run (q48.run (q54.run
          (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run (q62.run i)) }}⟩)
          (fun i => {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := eye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run
                         (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), offset := 0, expr := q49 (q54.run (q62.run i)) }}) q127 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instUnionEl._proof_1 q30 q74 q76) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q36 _ q77 _ (fun i => q34 (q38.run (q48.run (q54.run
          (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }} ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := eye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                 (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), offset := 0, expr := q49 (q54.run (q62.run i)) }}) q80 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Firing.panel._proof_1 z q53 q61 q69 q77) _ q137 :); have q139 := (@Transfer.Prog.models_push ((q62.stage : ShelfModel.Stage) :) ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (((fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) : ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)) → Type 1)) :) (((songs q53 q69) : Obj) :) (((Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q69) q53) : (Transfer.Prog.Env ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))))) :)
          (((Firing.panel q61 q69 q77) : (Song q53 q69)) :) (((fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))⟩, some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run
          (q62.run i)))))))⟩, q55 (q62.run i)⟩) : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))) :) (((fun i => Assign.panel (q63 i) (some (q13 (q24.run (q33.run
          (q38.run (q48.run (q54.run (q62.run i)))))))) (q34 (q38.run (q48.run (q54.run
          (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }} ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := eye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                 (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), offset := 0, expr := q49 (q54.run (q62.run i)) }})) : ((i : ShelfModel.Sample) → Test (Clock.ports (q2 (q9.run (q12.run (q24.run
          (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))).K (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q55 (q62.run i)).A)) :) q71 q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Firing.panel._proof_1 z q53 q61 q69 q74) _ (@Transfer.Prog.models_push _ _ _ q36 _ q74 _ _ q80 q126) :); have q141 := (@Transfer.Prog.models_push ((q62.stage : ShelfModel.Stage) :)
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (((fun ρ => Test
          (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) : ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A → Type 1)) :)
          (((songs q53 q69) : Obj) :) (((Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q53 q69)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q69) q53) (Firing.panel q61 q69 q77)) : (Transfer.Prog.Env ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A))) :) (((Firing.panel q61 q69 q74) : (Song q53 q69)) :) (((fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
          (q62.run i))))))))⟩, some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))⟩, q55 (q62.run i)⟩, Assign.panel (q63 i) (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) (q34 (q38.run
          (q48.run (q54.run (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run
                                                  (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run
                                                  (q62.run i)))))))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }} ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := eye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                 (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }})⟩) : (ShelfModel.Sample → (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)) :) (((fun i => Assign.panel (q63 i)
          (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))) (q34 (q38.run (q48.run (q54.run
          (q62.run i)))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                (q48.run (q54.run (q62.run i))))))))) (q39 (q48.run (q54.run (q62.run i)))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))), offset := 0, expr := q49 (q54.run
          (q62.run i)) }})) : ((i : ShelfModel.Sample) → Test (Clock.ports (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i))))))))).K (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run (q62.run i)))))))))
          (q55 (q62.run i)).A)) :) q139 q140 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q141 :) :); (@Transfer.tr_all q54.stage (firings q53) (fun i => Assign (q55 i)) (fun p =>
          Firing.panel p q69 q77 ≤ Firing.panel p q69 q74) (fun i p => Assign.panel p (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run i))))))) (q34 (q38.run (q48.run
          (q54.run i))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))) (q39 (q48.run (q54.run i))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run
                               (q54.run i)))))))) (q39 (q48.run (q54.run i))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i))))))), offset := 0, expr := q49
                               (q54.run i) }} ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))) (q39 (q48.run (q54.run i))), sensor := eye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                                     (q48.run (q54.run i)))))))) (q39 (q48.run (q54.run i))), offset := 0, expr := q49 (q54.run i) }}) ≤ Assign.panel p (some (q13 (q24.run (q33.run (q38.run (q48.run (q54.run i))))))) (q34
          (q38.run (q48.run (q54.run i))) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i)))))))) (q39 (q48.run (q54.run i))), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run
                                                 (q54.run i)))))))) (q39 (q48.run (q54.run i))) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run (q54.run i))))))), offset := 0, expr := q49 (q54.run i) }})) q60 q143 :) :);
          have q146 := (Transfer.tr_all (beds z) _ (fun x => ∀ (p : Firing x), Firing.panel p q69 q77 ≤ Firing.panel p q69 q74) (fun i x => ∀ (p : Assign x), Assign.panel p (some (q13 (q24.run (q33.run (q38.run (q48.run i)))))) (q34
          (q38.run (q48.run i)) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i)), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i))
                                       (q10 (q12.run (q24.run (q33.run (q38.run
                                       (q48.run i)))))), offset := 0, expr := q49 i }} ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i)), sensor := eye (q2 (q9.run (q12.run (q24.run
                                                                                              (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i)), offset := 0, expr := q49 i }}) ≤ Assign.panel p (some (q13 (q24.run (q33.run (q38.run
          (q48.run i)))))) (q34 (q38.run (q48.run i)) ∪ {{ target := port (q2 (q9.run (q12.run (q24.run (q33.run (q38.run (q48.run i))))))) (q39 (q48.run i)), sensor := outEye (q2 (q9.run (q12.run (q24.run (q33.run (q38.run
                                                             (q48.run i))))))) (q39 (q48.run i)) (q10 (q12.run (q24.run (q33.run (q38.run (q48.run i)))))), offset := 0, expr := q49 i }})) q52 q145 :); have q149 := (fun
          (q147 : ShelfModel.Sample) => q0 _ _ _ (q25 (q33.run (q38.run (q48.run q147)))) (q34 (q38.run (q48.run q147))) (q39 (q48.run q147)) (q49 q147) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q146 q149) :) :);
          (Transfer.discharge _ _ (exprs q37) _ _ q47 q151 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q33))) q152 :) :); (Transfer.discharge _ _ q36 _ _ q32 q154 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (i ∈ s) _ q23) q155 :) :);
          (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) q157 :) :);
          (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q8 q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q161 :)
        exact Transfer.doneClose _ _ q163); clear s zone_filter i h g; intro capture s i h capture capture capture)
    intro x p; apply Assign.add_claim
    refine le_trans ?_ (p.probe_le _ _
      (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    simp only [Assign.probe,ping_some,outEye, if_neg h,le_refl]

lemma filter_mono {E F : Plan a}
    (h : (ambient z).zone E ≤ (ambient z).zone F) :
    (ambient z).zone (E.filter s) ≤ (ambient z).zone (F.filter s) := by
  have key : (ambient z).zone (E.filter s) ⊓ (ambient z).zone F ≤
      (ambient z).zone (F.filter s) := by
    rw [← Lab.zone_both]; apply ambient_le; intro i
    rw [Lab.zone_both, zone_filter, zone_filter]; split <;> simp
  apply le_trans _ key
  exact le_inf le_rfl (le_trans ((ambient z).motor.plus_le E _) h)

end Plan
end OAI.NumberTheory.EllipticRank.Forge
