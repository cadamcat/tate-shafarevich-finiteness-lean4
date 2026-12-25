-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Plant
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Forge
public import OAI.NumberTheory.EllipticRank.FQ.Finish

/-!
# Delivery is colored
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.FQ

open OAI.NumberTheory.RankCircuits NSA Growth HX Forge
set_option synthInstance.maxSize 4096

theorem colored (z : Input) : (delivery.gives z).toPlant.Colored := by
  intro p hp I _ τ h
  refine ⟨colors τ, ?_, ?_⟩
  · intro a U i
    exact gate_dim (part τ {i}) hp _ (by (suffices q0 : ∀ (capture : Frame), ∀ (x12 : capture.K.V → I), ∀ (x13 : capture.Label), (∀ (x14 : I), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum capture.K.V ℝ _ (@Finset.filter capture.K.V (fun v =>
                                            x12 v = x14) (fun a => Classical.propDecidable (x12 a = x14)) (capture.group x13)) (fun v => capture.K.wt v)) (Nat.cast (Fintype.card I))) 1) → @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _
                                            (@Finset.sum capture.K.V ℝ _ (@Finset.filter capture.K.V (fun (v : capture.K.V) => @Membership.mem I (Set I) _ ({i}) (x12 v)) (fun (x15 : capture.K.V) => @Classical.propDecidable ((fun
                                            (v : capture.K.V) => @Membership.mem I (Set I) (@Set.instMembership I) (@singleton I (Set I) (@Set.instSingletonSet I) i) (x12 v)) x15)) (capture.group x13)) (fun v => capture.K.wt v)) (Nat.cast
                                            (Fintype.card I))) 1 from (by
                                             rename_i qi1
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                               (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                               (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                               (fixed I) _ (fun i => I) q6 (@Transfer.tr_std q1 Type I) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q32 := (fun (q9 : Reidx q1)
                                               (q10 : (i : ShelfModel.Sample) → (q2 (q9.run i)).K.V → I) (q11 : Rep q9.stage τ q10) => have q30 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → (q2 (q9.run (q12.run i))).Label)
                                               (q14 : Rep q12.stage p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage)
                                               (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V → I) (Arr (Input.loc z) (fixed I)) _ τ _ (fun i => q10 (q12.run i)) q15
                                               (@Rep.reidx _ _ _ τ q10 q11 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Label) (Input.P z) _ p _ q13 q16 q14 :); have q18 := (Transfer.Prog.tr_readProp _ (fun
                                               (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) × ρ.1.2.Label) => ∀ (x13 : I), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum ρ.1.1.2.K.V ℝ _ (@Finset.filter ρ.1.1.2.K.V (fun v =>
                                               ρ.1.2 v = x13) (fun a => Classical.propDecidable (ρ.1.2 a = x13)) (ρ.1.1.2.group ρ.2)) (fun v => ρ.1.1.2.K.wt v)) (Nat.cast (Fintype.card I))) 1) _ _ q17 :); have q29 := (fun
                                               (q19 : Reidx q12.stage) (q20 : ∀ (x31 : ShelfModel.Sample), ∀ (x32 : I), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum ((q2 (q9.run (q12.run (q19.run x31)))).K.V) ℝ _ (@Finset.filter ((q2 (q9.run
                                               (q12.run (q19.run x31)))).K.V) (fun v => q10 (q12.run (q19.run x31)) v = x32) (fun a => Classical.propDecidable (q10 (q12.run (q19.run x31)) a = x32)) ((q2 (q9.run (q12.run
                                               (q19.run x31)))).group (q13 (q19.run x31)))) (fun v => (q2 (q9.run (q12.run (q19.run x31)))).K.wt v)) (Nat.cast (Fintype.card I))) 1) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q19) :);
                                               have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@part._proof_1 z I τ ({i})) _ (@Transfer.Prog.models_push _ _ _ _ _ τ _ _ q21 (@Rep.reidx _ _ _ τ _ (@Rep.reidx _ _ _ τ q10 q11 q12) q19)) :);
                                               have q23 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                               (fixed Frame) Transfer.Prog.empty z.f) (part τ {i}) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q19.run i)))⟩) (fun (i_1 : ShelfModel.Sample) (v : (q2 (q9.run (q12.run (q19.run i_1)))).K.V) =>
                                               Membership.mem (γ := Set I) {i} (q10 (q12.run (q19.run i_1)) v)) q21 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Label) (Input.P z) _ p _ (fun i => q13 (q19.run i)) q23
                                               (Rep.reidx q14 q19) :); have q25 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → Prop)) × ρ.1.2.Label) => @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _
                                               (@Finset.sum ρ.1.1.2.K.V ℝ _ (@Finset.filter ρ.1.1.2.K.V ρ.1.2 (fun a => Classical.propDecidable (ρ.1.2 a)) (ρ.1.1.2.group ρ.2)) (fun v => ρ.1.1.2.K.wt v)) (Nat.cast
                                               (Fintype.card I))) 1) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ _ _ (q20 q26) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q25 q27) :) :);
                                               (Transfer.dischargeProof _ _ _ h _ q18 q29 :) :); (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                               (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) q30 :) :); (Transfer.discharge _ _ (Arr (Input.loc z) (fixed I)) _ _ q8 q32 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q34 :)
                                             exact Transfer.doneClose _ _ q36); clear p hp τ h; intro capture τ p h); exact h i) U
  · intro s a x r hx m e
    exact pick_mute (part τ s) p hx (by
      (suffices q0 : ∀ (capture : Frame) (p : capture.Label) (m : capture.K.V → Prop) (τ : capture.K.V → I), (∀ v ∈ capture.group p, m v ↔ τ v ∉ s) → ∀ (i : capture.K.V), p ∈ capture.labels ∧ i ∈ capture.group p → (m i ↔ ¬(fun v =>
         τ v ∈ s) i) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q62 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Label)
            (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run i)).K.V) (@Transfer.Prog.models_empty q4.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q60 := (fun (q10 : Reidx q4.stage)
            (q11 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run i))).K.V → Prop) (q12 : Rep q10.stage m q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
            (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run (q10.run i))).K.V) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
            (fixed I) _ (fun i => I) q15 (@Transfer.tr_std q10.stage Type I) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q58 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → (q2
            (q4.run (q10.run (q18.run i)))).K.V → I) (q20 : Rep q18.stage τ q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run i))))
            (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q5 (q10.run (q18.run i))) q21 (Rep.reidx
            (Rep.reidx q6 q10) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V → Prop) (IPred (Input.loc z)) _ m _ (fun i => q11 (q18.run i)) q22 (Rep.reidx q12 q18) :); have q24 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.1.2.K.V → I) (Arr (Input.loc z) (fixed I)) _ τ _ q19 q23 q20 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ v ∈ ρ.1.1.1.2.group ρ.1.1.2, ρ.1.2 v ↔ ρ.2 v ∉ s) _ _ q24 :); have q57 := (fun
            (q26 : Reidx q18.stage) (q27 : ∀ (i : ShelfModel.Sample), ∀ v ∈ (q2 (q4.run (q10.run (q18.run (q26.run i))))).group (q5 (q10.run (q18.run (q26.run i)))), q11 (q18.run (q26.run i)) v ↔ q19 (q26.run i) v ∉ s) => have q52 := (fun
            (q28 : NSA.Obj.El (Input.loc z)) (q29 : Reidx q26.stage) (q30 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run (q18.run (q26.run (q29.run i)))))).K.V) (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.models_push _
            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run (q26.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q4) q10) q18) q26) q29) :); have q33 := (Rep.reidx (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q6 q10) q18) q26) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q5
            (q10.run (q18.run (q26.run (q29.run i))))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V) (Input.loc z) _ q28 _ q30 q34 q31 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run (q10.run (q18.run (q26.run
            (q29.run i)))))).K.V) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
            Prop) q37 (@Transfer.tr_std q29.stage Type Prop) :); have q39 := (Rep.reidx (@Rep.reidx _ _ _ m _ (Rep.reidx q12 q18) q26) q29 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z)
            (fixed Prop)) _ m _ (fun i => q11 (q18.run (q26.run (q29.run i)))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ q28 _ q30 q40 q31 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 (Input.loc z) (fixed Prop) m q28) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval m q28) _ (fun i => q11 (q18.run (q26.run (q29.run i))) (q30 i))
            (@Transfer.Prog.models_empty q29.stage) q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q45 := (@ieval._proof_1 (Input.loc z) (fixed Prop) (part τ s) q28 :);
            have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@part._proof_1 z I τ s) _ (@Transfer.Prog.models_push _ _ _ _ _ τ _ _ q32 (@Rep.reidx _ _ _ τ _ (@Rep.reidx _ _ _ τ q19 q20 q26) q29)) :);
            have q47 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Input.loc z)) (fixed Prop)) (part τ s) (fun i => ⟨⟨PUnit.unit, (q2 (q4.run (q10.run (q18.run (q26.run
            (q29.run i)))))).K.V⟩, Prop⟩) (fun i v => q19 (q26.run (q29.run i)) v ∈ s) q38 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ q28 _ q30 q47 q31 :); have q49 := (Transfer.Prog.models_push _
            (fun ρ => Prop) (fixed Prop) _ (ieval (part τ s) q28) _ (fun i => q19 (q26.run (q29.run i)) (q30 i) ∈ s) (@Transfer.Prog.models_empty q29.stage) (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q48) :);
            have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q49 :); have q51 := (Transfer.tr_iff (q28 ∈ m) _ _ _ q44 (Transfer.tr_not (q28 ∈ part τ s) _ q50) :); (Transfer.tr_arrow (Inside p q28) _ _ _ q36 q51 :) :);
            have q53 := (Transfer.tr_all (Input.loc z) _ (fun i => Inside p i → (i ∈ m ↔ i ∉ part τ s)) (fun i i_1 => q5 (q10.run (q18.run (q26.run i))) ∈ (q2 (q4.run (q10.run (q18.run (q26.run i))))).labels ∧ i_1 ∈ (q2 (q4.run (q10.run
            (q18.run (q26.run i))))).group (q5 (q10.run (q18.run (q26.run i)))) → (q11 (q18.run (q26.run i)) i_1 ↔ q19 (q26.run i) i_1 ∉ s)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q26))) q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 _ _ _ _ (q27 q54) :); (Transfer.doneBase q26.stage _
            (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ e _ q25 q57 :) :); (Transfer.discharge _ _ (Arr (Input.loc z) (fixed I)) _ _ q17 q58 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q9 q60 :) :);
            (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q62 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q64 :)
          exact Transfer.doneClose _ _ q66); clear p hp τ h m e; intro capture p m τ e)
      exact fun i k => e i k.2)

end OAI.NumberTheory.EllipticRank.FQ
