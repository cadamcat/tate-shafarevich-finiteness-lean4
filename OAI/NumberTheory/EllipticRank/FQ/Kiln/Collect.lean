-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Red
public import OAI.NumberTheory.RankCircuits.HX.Bar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical

theorem rain_ingress (F : Frame) {p} (hp : p ∈ F.labels) (f : F.K.V → ℝ) :
    (rain F).eval (fun i => if p ∈ F.labels ∧ i ∈ F.group p then f i else 0) =
      ∑ i ∈ F.group p, F.K.wt i * f i := by
  simp [hp,mul_ite]

theorem ingress {p : z.P} (hp : p ∈ z.marks) (x : z.G.R) :
    reval (cloud z) (fun i => if Inside p i then x else 0) = x := by
  let f := opack fun i => if Inside p i then x.val else 0
  have h (i) : f i =ₐ[z.G.v] (if Inside p i then x else 0).val := by
    rw [show f i = if Inside p i then x.val else 0 from by (suffices q0 : ∀ (capture : Frame), ∀ {x8 : capture.Label}, ∀ (x9 : ℝ), ∀ (x10 : capture.K.V), @Eq ℝ ((fun (i : capture.K.V) => @ite Real (And (@Membership.mem capture.Label
                                                              (Finset capture.Label) (@SetLike.instMembership (Finset capture.Label) capture.Label (@Finset.instSetLike capture.Label)) capture.labels x8) (@Membership.mem capture.K.V
                                                              (Finset capture.K.V) (@SetLike.instMembership (Finset capture.K.V) capture.K.V (@Finset.instSetLike capture.K.V)) (capture.group x8) i)) (propDecidable (And
                                                              (@Membership.mem capture.Label (Finset capture.Label) (@SetLike.instMembership (Finset capture.Label) capture.Label (@Finset.instSetLike capture.Label)) capture.labels x8)
                                                              (@Membership.mem capture.K.V (Finset capture.K.V) (@SetLike.instMembership (Finset capture.K.V) capture.K.V (@Finset.instSetLike capture.K.V)) (capture.group x8) i))) x9
                                                              (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x10) (@ite ℝ (x8 ∈ capture.labels ∧ x10 ∈ capture.group x8) (propDecidable
                                                              (x8 ∈ capture.labels ∧ x10 ∈ capture.group x8)) x9 0) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q9 := fixed ℝ
                                                               have q37 := @ite_internal q9 (Inside p i) (propDecidable (Inside p i)) (Scale.R.val x) 0
                                                               have q38 := @icond._proof_1 q9 (truthData (Inside p i)) (Scale.R.val x) 0
                                                               have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q55 := (fun (q4 : Reidx q1)
                                                                 (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Label) (q6 : Rep q4.stage p q5) => have q53 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage (Scale.R.val x) q7) =>
                                                                 have q51 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run i))).K.V) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                                                 have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _
                                                                 (fun i => (q2 (q4.run (q10.run i))).K.V) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q15 (@Transfer.tr_std q10.stage Type ℝ) :); have q32 := (fun (q17 : Obj.El (Input.loc z)) (q18 : Reidx q10.stage)
                                                                 (q19 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run (q18.run i)))).K.V) (q20 : Rep q18.stage q17 q19) => have q21 := (@ite_internal q9 (Inside p q17) (propDecidable
                                                                 (Inside p q17)) (Scale.R.val x) 0 :); have q22 := (@icond._proof_1 q9 (truthData (Inside p q17)) (Scale.R.val x) 0 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type ℝ) :); have q24 := (Transfer.Prog.models_push _
                                                                 (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
                                                                 (Rep.reidx q3 q4) q10) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q5 (q10.run (q18.run i))) q24 (Rep.reidx
                                                                 (Rep.reidx q6 q10) q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V) (Input.loc z) _ q17 _ q19 q25 q20 :); have q27 := (Transfer.Prog.tr_readProp _
                                                                 (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (Inside p q17)) _
                                                                 (fun i => q5 (q10.run (q18.run i)) ∈ (q2 (q4.run (q10.run (q18.run i)))).labels ∧ q19 i ∈ (q2 (q4.run (q10.run (q18.run i)))).group (q5 (q10.run (q18.run i)))) q23
                                                                 (Transfer.rep_truthData (Inside p q17) _ q27) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ (Scale.R.val x) _ (fun i => q7 (q10.run (q18.run i))) q28
                                                                 (Rep.reidx (Rep.reidx q8 q10) q18) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q9 _ 0 _ (fun i => 0) q29 (@Transfer.tr_std q18.stage ℝ 0) :);
                                                                 (Transfer.rep_rewrite _ _ _ q21 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q30) :) :); have q33 := (opack_rep (Input.loc z) _ (fun i =>
                                                                 if Inside p i then Scale.R.val x else 0) _ _ (fun (x25 : ShelfModel.Sample) => fun (x26 : (q2 (q4.run (q10.run x25))).K.V) => @ite ℝ (q5 (q10.run x25) ∈ (q2 (q4.run
                                                                 (q10.run x25))).labels ∧ x26 ∈ (q2 (q4.run (q10.run x25))).group (q5 (q10.run x25))) (propDecidable (q5 (q10.run x25) ∈ (q2 (q4.run (q10.run x25))).labels ∧ x26 ∈ (q2 (q4.run
                                                                 (q10.run x25))).group (q5 (q10.run x25)))) (q7 (q10.run x25)) 0) q14 (@Transfer.tr_std q10.stage Type ℝ) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) q9) _ f _ (fun (x25 : ShelfModel.Sample) => fun (x26 : (q2 (q4.run (q10.run x25))).K.V) => @ite ℝ (q5 (q10.run x25) ∈ (q2 (q4.run
                                                                 (q10.run x25))).labels ∧ x26 ∈ (q2 (q4.run (q10.run x25))).group (q5 (q10.run x25))) (propDecidable (q5 (q10.run x25) ∈ (q2 (q4.run (q10.run x25))).labels ∧ x26 ∈ (q2 (q4.run
                                                                 (q10.run x25))).group (q5 (q10.run x25)))) (q7 (q10.run x25)) 0) q16 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q11 q34 q12 :);
                                                                 have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q9 f i) _ q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type ℝ) :); have q40 := (Transfer.Prog.models_push _
                                                                 (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V)
                                                                 (Input.loc z) _ i _ q11 q40 q12 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q41 :);
                                                                 have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (Inside p i)) _ (fun i => q5 (q10.run i) ∈ (q2 (q4.run (q10.run i))).labels ∧ q11 i ∈ (q2
                                                                 (q4.run (q10.run i))).group (q5 (q10.run i))) q39 (Transfer.rep_truthData (Inside p i) _ q42) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _
                                                                 (Scale.R.val x) _ (fun i => q7 (q10.run i)) q43 (Rep.reidx q8 q10) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q9 _ 0 _ (fun i => 0) q44
                                                                 (@Transfer.tr_std q10.stage ℝ 0) :); have q46 := (Transfer.rep_rewrite _ _ _ q37 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q45) :); have q49 := (fun
                                                                 (q47 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q47))) (q5 (q10.run q47)) (q7 (q10.run q47)) (q11 q47) :); have q50 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                                                 (ieval f i) _ _ _ q36 q46) q49 :); (Transfer.doneBase q10.stage _ q50 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q4.stage Type ℝ) q53 :) :); (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q57 :)
                                                               exact Transfer.doneClose _ _ q59); clear p hp f i; intro capture p capture i); rfl]
    split_ifs <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      have q4 := Tropic.Op.subRow q3 (Scale.R.val x) (Scale.R.val x)
                      have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 0 (Scale.R.val x - Scale.R.val x) 5 rfl rfl
                      have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 1 (Scale.R.val x) 5 rfl rfl
                      have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                      have q8 := Tropic.Lin.ofZero _ _ false (Scale.R.val x - Scale.R.val x) _ q7
                      let q10 := Tropic.Step.one q3
                      have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                      have q17 := fun (q1 : ¬AlmostEq (Scale.v z.G) (Scale.R.val x) (Scale.R.val x)) => have q11 := (fun (q9 : ¬Tropic.Cmp q3 (Scale.v z.G) q10 (Scale.R.val x - Scale.R.val x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                        have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                      exact byContradiction q17)
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                      have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) (fun h =>
                        Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) 5 rfl rfl
                      have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) (fun h =>
                        Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                      have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                      have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) _ q7
                      let q10 := Tropic.Step.one q3
                      have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                      have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v z.G) 0 (@Scale.R.val z.G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v z.G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ))
                        (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :);
                        (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                      exact byContradiction q17))
  have k := reval_approx (cloud z) (by exact fun I => legal_ieval_const f I)
    (f := fun i => if Inside p i then x else 0) h
  have e : heval (cloud z) f = x.val := by
    (suffices q0 : ∀ (F : Frame), ∀ {x9 : F.Label}, (x9 ∈ F.labels) → ∀ (capture : ℝ), @Eq ℝ (@FMeasure.eval F.K.V (rain F) (fun (x12 : F.K.V) => (fun (i : F.K.V) => @ite Real (And (@Membership.mem F.Label (Finset F.Label)
       (@SetLike.instMembership (Finset F.Label) F.Label (@Finset.instSetLike F.Label)) F.labels x9) (@Membership.mem F.K.V (Finset F.K.V) (@SetLike.instMembership (Finset F.K.V) F.K.V (@Finset.instSetLike F.K.V)) (F.group x9) i))
       (propDecidable (And (@Membership.mem F.Label (Finset F.Label) (@SetLike.instMembership (Finset F.Label) F.Label (@Finset.instSetLike F.Label)) F.labels x9) (@Membership.mem F.K.V (Finset F.K.V) (@SetLike.instMembership
       (Finset F.K.V) F.K.V (@Finset.instSetLike F.K.V)) (F.group x9) i))) capture (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x12)) capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q20 := fixed ℝ
        let q21 := HFinset.pred (HMeasure.supp (cloud z))
        have q22 := @HMeasure.eval._proof_1 (Input.loc z) (cloud z) (opackOn q21 (ieval f))
        have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q66 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q64 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → (q2 (q4.run (q6.run i))).Label) (q8 : Rep q6.stage p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Input.P z) _ (fun i => (q2 (q4.run (q6.run i))).Label) (@Transfer.Prog.models_empty q6.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.marks._proof_1 z) _ q9 :);
          have q13 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Input.P z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Input.P z))
          (Input.marks z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q6.run i))).Label⟩) (fun i => (q2 (q4.run (q6.run i))).labels) q11 q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Input.P z) _ p _ q7 q13 q8 :);
          have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q14 :); have q63 := (fun (q16 : Reidx q6.stage) (q17 : ∀ (i : ShelfModel.Sample), q7 (q16.run i) ∈ (q2 (q4.run (q6.run (q16.run i)))).labels) =>
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run (q6.run (q16.run i)))).K.V) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q6) q16))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q16) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
          (cloud._proof_1 z) _ q24 :); have q26 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (Input.loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (Input.loc z)) (cloud z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q6.run (q16.run i)))).K.V⟩) (fun i => rain (q2 (q4.run (q6.run (q16.run i))))) q23 q25 :); have q61 := (fun
          (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q16.stage (Scale.R.val x) q18) => have q54 := (fun (q27 : Obj.El (Input.loc z)) (q28 : Reidx q16.stage) (q29 : (i : ShelfModel.Sample) → (q2 (q4.run (q6.run (q16.run (q28.run i))))).K.V)
          (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run (q6.run (q16.run (q28.run i))))).K.V)
          (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q6) q16) q28))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => ℝ) q31 (@Transfer.tr_std q28.stage Type ℝ) :); have q49 := (fun (q33 : Obj.El
          (Input.loc z)) (q34 : Reidx q28.stage) (q35 : (i : ShelfModel.Sample) → (q2 (q4.run (q6.run (q16.run (q28.run (q34.run i)))))).K.V) (q36 : Rep q34.stage q33 q35) => have q37 := (@ite_internal q20 (Inside p q33) (propDecidable
          (Inside p q33)) (Scale.R.val x) 0 :); have q38 := (@icond._proof_1 q20 (truthData (Inside p q33)) (Scale.R.val x) 0 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => ℝ)
          (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage Type ℝ) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q16.run (q28.run (q34.run i))))))
          (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q16) q28) q34) :); have q41 := (Rep.reidx (@Rep.reidx _ _ _ p _
          (@Rep.reidx _ _ _ p q7 q8 q16) q28) q34 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q7 (q16.run (q28.run (q34.run i)))) q40 q41 :); have q43 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2.K.V) (Input.loc z) _ q33 _ q35 q42 q36 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Prop)
          (fixed Prop) _ (truthData (Inside p q33)) _ (fun i => q7 (q16.run (q28.run (q34.run i))) ∈ (q2 (q4.run (q6.run (q16.run (q28.run (q34.run i)))))).labels ∧ q35 i ∈ (q2 (q4.run (q6.run (q16.run (q28.run (q34.run i)))))).group (q7
          (q16.run (q28.run (q34.run i))))) q39 (Transfer.rep_truthData (Inside p q33) _ q44) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q20 _ (Scale.R.val x) _ (fun i => q18 (q28.run (q34.run i))) q45 (Rep.reidx
          (Rep.reidx q19 q28) q34) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ 0 _ (fun i => 0) q46 (@Transfer.tr_std q34.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q37 _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q47) :) :); have q50 := (opack_rep (Input.loc z) _ (fun i => if Inside p i then Scale.R.val x else 0) _ _ (fun (i : ShelfModel.Sample) => fun (x43 : (q2 (q4.run (q6.run (q16.run
          (q28.run i))))).K.V) => @ite ℝ (q7 (q16.run (q28.run i)) ∈ (q2 (q4.run (q6.run (q16.run (q28.run i))))).labels ∧ x43 ∈ (q2 (q4.run (q6.run (q16.run (q28.run i))))).group (q7 (q16.run (q28.run i)))) (propDecidable (q7 (q16.run
          (q28.run i)) ∈ (q2 (q4.run (q6.run (q16.run (q28.run i))))).labels ∧ x43 ∈ (q2 (q4.run (q6.run (q16.run (q28.run i))))).group (q7 (q16.run (q28.run i))))) (q18 (q28.run i)) 0) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q16) q28))) (@Transfer.tr_std q28.stage Type ℝ) q49 :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) q20) _ f _ (fun (i : ShelfModel.Sample) => fun (x43 : (q2 (q4.run (q6.run (q16.run (q28.run i))))).K.V) => @ite ℝ (q7 (q16.run
          (q28.run i)) ∈ (q2 (q4.run (q6.run (q16.run (q28.run i))))).labels ∧ x43 ∈ (q2 (q4.run (q6.run (q16.run (q28.run i))))).group (q7 (q16.run (q28.run i)))) (propDecidable (q7 (q16.run (q28.run i)) ∈ (q2 (q4.run (q6.run (q16.run
          (q28.run i))))).labels ∧ x43 ∈ (q2 (q4.run (q6.run (q16.run (q28.run i))))).group (q7 (q16.run (q28.run i))))) (q18 (q28.run i)) 0) q32 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (Input.loc z) _ q27 _ q29 q51 q30 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q20 f q27) _ q52 :) :); have q55 := (opackOn_rep (Input.loc z) _ (ieval f) _ _ (fun (i : ShelfModel.Sample) => fun (x37 : (q2
          (q4.run (q6.run (q16.run i)))).K.V) => @ite ℝ (q7 (q16.run i) ∈ (q2 (q4.run (q6.run (q16.run i)))).labels ∧ x37 ∈ (q2 (q4.run (q6.run (q16.run i)))).group (q7 (q16.run i))) (propDecidable (q7 (q16.run i) ∈ (q2 (q4.run (q6.run
          (q16.run i)))).labels ∧ x37 ∈ (q2 (q4.run (q6.run (q16.run i)))).group (q7 (q16.run i)))) (q18 i) 0) (@Transfer.Prog.rep_readType _ _ _ _ _ q24) (@Transfer.tr_std q16.stage Type ℝ) q54 q21 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (NSA.Arr (Input.loc z) q20) _ (opackOn q21 (ieval f)) _ (fun (i : ShelfModel.Sample) => fun (x37 : (q2 (q4.run (q6.run (q16.run i)))).K.V) => @ite ℝ (q7
          (q16.run i) ∈ (q2 (q4.run (q6.run (q16.run i)))).labels ∧ x37 ∈ (q2 (q4.run (q6.run (q16.run i)))).group (q7 (q16.run i))) (propDecidable (q7 (q16.run i) ∈ (q2 (q4.run (q6.run (q16.run i)))).labels ∧ x37 ∈ (q2 (q4.run (q6.run
          (q16.run i)))).group (q7 (q16.run i)))) (q18 i) 0) q26 q55 :); have q57 := (Transfer.tr_eq _ _ (heval (cloud z) (ieval f)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q56) q19 :); have q59 := (fun (q58 : ShelfModel.Sample) =>
          q0 _ (q17 q58) (q18 q58) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q57 q59) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q61 :) :); (Transfer.dischargeProof _ _ _ hp _ q15 q63 :) :);
          (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q64 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q68 :)
        exact Transfer.doneClose _ _ q70); clear p hp f h k; intro F p hp capture)
    simp [hp,mul_ite,← Finset.sum_mul,F.grouped _ hp]
  rw [e] at k; (set_option backward.isDefEq.respectTransparency false in
                have q2 := @instModMassGCloud z
                let q3 := reval (cloud z) fun i => if Inside p i then x else 0
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Scale.R.val q3
                let q8 := Tropic.Op.sub q6 q7 (Scale.R.val x)
                have q9 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Scale.R.val x)
                  fun h => q7)) }) 2 q8 9 rfl rfl
                have q10 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Scale.R.val x)
                  fun h => q7)) }) 3 (Scale.R.val x) 9 rfl rfl
                have q11 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Scale.R.val x)
                  fun h => q7)) }) 4 q7 9 rfl rfl
                have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q6 q7 (Scale.R.val x))
                have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 9 rfl rfl) q7 _ q11 _ _ q10 (@Tropic.Op.subRow q6 _ q7))
                have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                have q15 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Scale.R.val x)
                  fun h => q7)) }) 0 (Scale.R.val x - q7) 9 rfl rfl
                have q31 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Scale.R.val x)
                  fun h => q7)) }) 1 (Tropic.Step.one q6) 9 rfl rfl
                have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (Scale.R.val x - q7)) (@Iff.refl _) k
                have q33 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Scale.R.val x)
                  fun h => q7)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                have q35 := fun (q1 : ¬q3 = x) => have q19 := (fun (q17 : Tropic.Good q6 false false q8) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q3 x) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q7 _) q17)) :); have q21 := (fun (q4 : ¬Tropic.Cmp q6
                  (Tropic.Step.two q6) q8 (Scale.R.val x - q7)) => have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q14) (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q4) :);
                  (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Scale.R.val x) fun h =>
                  q7)) }) false q8 true (Tropic.Pack.spot (Nat.pow 9 2)) (@Tropic.spot_intro q6 _ 2 q8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                  (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q16 0 (@Tropic.checked q6 _ _ 9 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q21) q19 :);
                  have q25 := (fun (q24 : q7 = Scale.R.val x) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q3 x) q24) :); have q26 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G q3 x) (Iff.mpr (@Iff.refl _) q25) :); have q28 := (fun (q23 : ¬Tropic.Cmp q6
                  (Scale.v z.G) (Tropic.Step.one q6) q8) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 (q7 - Scale.R.val x)) (@Iff.refl _) q26 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
                  (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) _ _ q9 (byContradiction q28) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) k)) (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _
                  (@Tropic.Mag.weak q6 _ _ _ q8 _ q9 _ _ q15 (byContradiction q21) q19 (@Tropic.Mag.twoMark q6 _)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q31 q32 q22 _ q30 q33 :); (Tropic.Mag.finish _ _ q34 :)
                exact byContradiction q35)

theorem combine {f : z.P → z.loc → z.G.R} {g : z.loc → z.G.R}
    (hf : Legal f) (hg : Legal g) (nn : ∀ i, 0 ≤ g i)
    (out : ∀ p i, ¬Inside p i → f p i = 0)
    (est : ∀ p i, Inside p i → f p i ≤ g i) :
    Scale.sumOn z.marks (fun p => reval (cloud z) (f p)) ≤ reval (cloud z) g := by
  rw [Scale.sumOn,reval_comm _ _ hf]
  refine reval_mono _ (by exact fun I => plot_fun fun J r x a => plot_reval (legal_auto (Input.P z) J) (legal_auto (HMeasure.count (Input.marks z)) J) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (hf J_1) ‹Plot x_1›) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) hg fun i => ?_
  change Scale.sumOn z.marks _ ≤ _
  by_cases e : ∃ p, Inside p i
  · obtain ⟨p,h⟩ := e
    have hp : p ∈ z.marks := by (suffices q0 : ∀ (capture : Frame) (p : capture.Label) (i : capture.K.V), p ∈ capture.labels ∧ i ∈ capture.group p → p ∈ capture.labels from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Label)
                                      (q6 : Rep q4.stage p q5) => have q26 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q4.run (q7.run i))).K.V) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _
                                      (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.2.Label) (Input.P z) _ p _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V) (Input.loc z) _ i _ q8 q11 q9 :);
                                      have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q12 :); have q25 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q5 (q7.run
                                      (q14.run i)) ∈ (q2 (q4.run (q7.run (q14.run i)))).labels ∧ q8 (q14.run i) ∈ (q2 (q4.run (q7.run (q14.run i)))).group (q5 (q7.run (q14.run i)))) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Type) (GermKit.U.standard Type) _ (Input.P z) _ (fun i => (q2 (q4.run (q7.run (q14.run i)))).Label) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q7) q14))) :);
                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
                                      (Rep.reidx q3 q4) q7) q14) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.marks._proof_1 z) _ q17 :); have q19 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
                                      Finset ρ.2) (HFinset (Input.P z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Input.P z)) (Input.marks z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q7.run
                                      (q14.run i)))).Label⟩) (fun i => (q2 (q4.run (q7.run (q14.run i)))).labels) q16 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Input.P z) _ p _ (fun i => q5 (q7.run (q14.run i))) q19
                                      (Rep.reidx (Rep.reidx q6 q7) q14) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 _ _ _ (q15 q22) :);
                                      (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeProof _ _ _ h _ q13 q25 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q26 :) :); (Transfer.discharge _ _ (Input.P z) _ _
                                      (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q30 :)
                                    exact Transfer.doneClose _ _ q32); clear i p h; intro capture p i h); exact h.1
    rw [← Scale.sumOn_spike _ hp (g i)]
    refine Scale.sumOn_mono _ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (hf J) ‹Plot x›) (legal_auto i J))
      (by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (Input.P z) J)) (legal_auto p J)) ‹Plot x›) (legal_auto (g i) J) (legal_auto 0 J)) (fun q _ => ?_)
    split_ifs with l
    · subst q; exact est _ _ h
    · rw [out]; (suffices qqq0 : ∀ (F : Frame) (p : F.Label) (i : F.K.V), p ∈ F.labels ∧ i ∈ F.group p → ∀ (q : F.Label), ¬p = q → ¬(q ∈ F.labels ∧ i ∈ F.group q) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have qq47 := fun (qq1 : ShelfModel.Stage) => have qq45 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq43 := (fun (qq4 : Reidx qq1) (qq5 : ∀ (i : ShelfModel.Sample), qq2 (qq4.run i) = qq2
                      (qq4.run i)) => have qq41 := (fun (qq6 : Reidx qq4.stage) (qq7 : (i : ShelfModel.Sample) → (qq2 (qq4.run (qq6.run i))).Label) (qq8 : Rep qq6.stage p qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                      (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq6.run i))) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq6) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ qq9 :);
                      have qq39 := (fun (qq11 : Reidx qq6.stage) (qq12 : (i : ShelfModel.Sample) → (qq2 (qq4.run (qq6.run (qq11.run i)))).K.V) (qq13 : Rep qq11.stage i qq12) => have qq14 := (Rep.reidx (Rep.reidx
                      (Rep.reidx qq3 qq4) qq6) qq11 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq6.run (qq11.run i)))) (@Transfer.Prog.models_empty qq11.stage) qq14 :);
                      have qq16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => qq7 (qq11.run i)) qq15 (Rep.reidx qq8 qq11) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V)
                      (Input.loc z) _ i _ qq12 qq16 qq13 :); have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ qq17 :); have qq38 := (fun (qq19 : Reidx qq11.stage)
                      (qq20 : ∀ (i : ShelfModel.Sample), qq7 (qq11.run (qq19.run i)) ∈ (qq2 (qq4.run (qq6.run (qq11.run (qq19.run i))))).labels ∧ qq12 (qq19.run i) ∈ (qq2 (qq4.run (qq6.run (qq11.run (qq19.run i))))).group (qq7 (qq11.run
                      (qq19.run i)))) => have qq36 := (fun (qq21 : Reidx qq19.stage) (qq22 : (i : ShelfModel.Sample) → (qq2 (qq4.run (qq6.run (qq11.run (qq19.run (qq21.run i)))))).Label) (qq23 : Rep qq21.stage q qq22) =>
                      have qq24 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ _ _ p q _ qq22 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx qq8 qq11) qq19) qq21) qq23) :); have qq35 := (fun (qq25 : Reidx qq21.stage)
                      (qq26 : ∀ (i : ShelfModel.Sample), ¬qq7 (qq11.run (qq19.run (qq21.run (qq25.run i)))) = qq22 (qq25.run i)) => have qq27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run
                      (qq6.run (qq11.run (qq19.run (qq21.run (qq25.run i))))))) (@Transfer.Prog.models_empty qq25.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ qq14 qq19) qq21) qq25) :);
                      have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ q _ (fun i => qq22 (qq25.run i)) qq27 (@Rep.reidx _ _ _ q qq22 qq23 qq25) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V)
                      (Input.loc z) _ i _ (fun i => qq12 (qq19.run (qq21.run (qq25.run i)))) qq28 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i qq12 qq13 qq19) qq21) qq25) :); have qq30 := (Transfer.Prog.tr_readProp _
                      (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ qq29 :); have qq33 := (fun (qq31 : ShelfModel.Sample) => qqq0 _ _ _ (qq20 (qq21.run (qq25.run qq31))) _ (qq26 qq31) :);
                      have qq34 := (Transfer.finish _ _ (Transfer.tr_not (Inside q i) _ qq30) qq33 :); (Transfer.doneBase qq25.stage _ qq34 :) :); (Transfer.dischargeProof _ _ _ l _ qq24 qq35 :) :); (Transfer.discharge _ _ (Input.P z) _ _
                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ qq14 qq19))) qq36 :) :);
                      (Transfer.dischargeProof _ _ _ h _ qq18 qq38 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ qq10 qq39 :) :); (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ z.f qq2 qq3 qq4))) qq41 :) :); (Transfer.dischargeProof _ _ _ rfl _
                      (Transfer.tr_eq _ _ _ _ _ _ qq3 qq3) qq43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq45 :)
                    exact Transfer.doneClose _ _ qq47); rename_i qqc0; clear i p h hp q qqc0 l; intro F p i h q l)
      exact fun k => Finset.disjoint_left.mp (F.disjoint _ _ h.1 k.1 l) h.2 k.2
  · push Not at e
    simpa [out _ i (e _)] using nn i

open HX

theorem D_nonneg (z : Input) : 0 ≤ z.G.res z.D := by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := Scale.res z.G (Input.D z)
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      let q6 := Scale.v z.G
                                                      let q7 := Tropic.Step.one q5
                                                      let q9 := Scale.R.val q2
                                                      have q13 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                      let q15 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q9
                                                      let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Input.D z - q9) (Tropic.fork q5 1 (fun h => q7) fun h => q15))
                                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Op.sub q5 (Input.D z) (Input.B z)) (Tropic.fork q5 5 (fun h => Input.B z) fun h =>
                                                                                         Input.D z))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Input.B z) (Input.l z)) (Tropic.fork q5 8 (fun h => Input.l z) fun h =>
                                                        Tropic.Op.sub q5 (Input.l z) (Input.L z))) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Input.L z) fun h => Tropic.Op.sub q5 (Input.J z) (Input.l z)) (Tropic.fork q5 12 (fun h =>
                                                        Input.J z) fun h => Tropic.Step.zero q5))) }
                                                      have q17 := Tropic.spot_intro q5 q16 11 (Tropic.Op.sub q5 (Input.J z) (Input.l z)) 15 rfl rfl
                                                      have q18 := Tropic.spot_intro q5 q16 8 (Input.l z) 15 rfl rfl
                                                      have q19 := Tropic.spot_intro q5 q16 12 (Input.J z) 15 rfl rfl
                                                      have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 (Tropic.Op.subRow q5 (Input.J z) (Input.l z))
                                                      have q21 := Tropic.spot_intro q5 q16 9 (Tropic.Op.sub q5 (Input.l z) (Input.L z)) 15 rfl rfl
                                                      have q22 := Tropic.spot_intro q5 q16 10 (Input.L z) 15 rfl rfl
                                                      have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q18 (Tropic.Op.subRow q5 (Input.l z) (Input.L z))
                                                      have q24 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
                                                      have q25 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                      have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.J z) (Input.l z))) (Tropic.Op.leSub q5 (Input.J z) (Input.l z)) q25
                                                      have q27 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q17 q26
                                                      have q28 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q27
                                                      have q29 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.l z) (Input.L z))) (Tropic.Op.leSub q5 (Input.l z) (Input.L z)) (And.left q13)
                                                      have q30 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q21 q29
                                                      have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q35 := Tropic.Step.two q5
                                                      have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q35 (Input.J z) q7) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                                      have q37 := fun (q32 : Tropic.Good q5 true true (Input.J z)) => have q33 := (Tropic.Step.sign_zero q5 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q32 :);
                                                        (Tropic.Step.cmp_z _ _ _ _ q36 q33 :)
                                                      have q39 := fun (q14 : ¬Tropic.Promo q5 true (Input.J z) (Input.L z)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))
                                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q30 :);
                                                        (Tropic.Lin.finish q5 q16 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 15 12)) (@Tropic.spot_intro q5 _ 12 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q37 :)
                                                      have q40 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q39)
                                                      have q41 := Tropic.Step.cmp_link _ q35 _ _ q40 (Tropic.Step.cmp_z _ _ _ _ q36)
                                                      have q42 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 1 q7 15 rfl rfl) (And.right q13) q41 (Tropic.Mag.rootMark q5 q6)
                                                      have q43 := Tropic.spot_intro q5 q16 6 (Input.D z) 15 rfl rfl
                                                      have q45 := Tropic.spot_intro q5 q16 4 (Tropic.Op.sub q5 (Input.D z) (Input.B z)) 15 rfl rfl
                                                      have q46 := Tropic.spot_intro q5 q16 5 (Input.B z) 15 rfl rfl
                                                      have q47 := Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q43 (Tropic.Op.subRow q5 (Input.D z) (Input.B z))
                                                      have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 7 _ 15 rfl rfl) _ _ q18 _ _ q46
                                                        (@Tropic.Op.subRow q5 _ _)) _ q23)
                                                      have q49 := And.left (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                                                      have q50 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.D z) (Input.B z))) (Tropic.Op.leSub q5 (Input.D z) (Input.B z)) q49
                                                      have q51 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ q45 q50
                                                      have q52 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Input.D z) _ q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q51
                                                      have q53 := Tropic.spot_intro q5 q16 7 (Tropic.Op.sub q5 (Input.B z) (Input.l z)) 15 rfl rfl
                                                      have q54 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                                                      have q55 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Input.B z) (Input.l z))) (Tropic.Op.leSub q5 (Input.B z) (Input.l z)) q54
                                                      have q56 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ q53 q55
                                                      have q57 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ q21 q29
                                                      have q71 := Tropic.Lin.ofGood _ _ true q9 false _ _ q43 (@And.left _ _ (@And.right _ _ (@Input.d_size z)))
                                                      have q89 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl) q9 _
                                                        (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 13 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
                                                      have q90 := Tropic.spot_intro q5 q16 13 (Tropic.Step.zero q5) 15 rfl rfl
                                                      have q91 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                                      have q95 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                                      have q107 := Tropic.spot_intro q5 q16 0 (Input.D z - q9) 15 rfl rfl
                                                      have q108 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) 15 rfl rfl
                                                      have q110 := fun (q1 : ¬0 ≤ q2) => have q11 := (fun (q8 : Tropic.Good q5 false false q9) => have q10 := (@Iff.mpr _ (Tropic.Good q5 true false q9) (@RTrop.le z.G 0 q2)
                                                        (Tropic.Step.of_zero q5 q9 false q8) :); (q1 q10 :) :); have q12 := (Tropic.Step.cmp_link q5 q6 q9 q7 (@Scale.R.mod z.G q2) q11 :); have q67 := (fun (q3 : ¬Tropic.Cmp q5 q6
                                                        (Input.D z) q7) => have q62 := (fun (q60 : Tropic.Good q5 true true (Input.D z)) => have q61 := (Tropic.Step.sign_zero q5 (Input.D z) (@And.left _ _ (@And.right _ _
                                                        (@Input.d_size z))) q60 :); (Tropic.Step.cmp_z _ _ _ _ q3 q61 :) :); have q64 := (fun (q44 : ¬Tropic.Cmp q5 q35 (Input.D z) (Input.L z)) => have q58 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q57 :);
                                                        have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q56 _ q58 :); (Tropic.Lin.finish q5 q16 true (Input.D z) true (Tropic.Pack.spot
                                                        (Nat.pow 15 6)) q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q59) 0
                                                        (@Tropic.checked q5 q16 _ 15 rfl rfl) q62 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q22 (byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q3)
                                                        (Tropic.Mag.twoMark q5 q6) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) q3 q12 _
                                                        (Tropic.Mag.plus _ _ _ _ q42 _ q65) (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G (Input.D z))
                                                        (byContradiction q67) :); have q69 := (@Iff.mp _ (¬Tropic.Cmp q5 q6 q7 (Input.D z - q9)) (@Iff.refl _) q68 :); have q75 := (fun (q74 : Tropic.Good q5 true false q9) => q1 (@Iff.mpr _ _
                                                        (@RTrop.le z.G 0 q2) q74) :); have q77 := (fun (q70 : ¬Tropic.Promo q5 true q9 (Input.D z - q9)) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q71
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (@Tropic.Lin.ofNotPromo q5 q16 q9 _ _ _ (@Tropic.spot_intro q5 q16 0 _ 15 rfl rfl) q70) :); have q73 := (Tropic.Lin.plus _ _ _ _ _
                                                        (@Tropic.Lin.ofZero q5 q16 _ q9 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 0 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) _ _ q43
                                                        (@Tropic.Op.subRow q5 _ q9))) _ q72 :); (Tropic.Lin.finish q5 q16 true q9 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q73 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q75 :) :);
                                                        have q78 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q77) :); have q83 := (fun (q80 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q9) =>
                                                        have q81 := (Tropic.Step.of_zero q5 q9 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q9) q80) :); have q82 := (@Iff.mpr _ (Tropic.Good q5 true false q9) (@RTrop.le z.G 0 q2) q81 :);
                                                        (q1 q82 :) :); have q84 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 q2) (Iff.mpr (@Iff.refl _) q83) :); have q86 := (fun (q79 : ¬Tropic.Cmp q5 q6 q7 q15) => @Iff.mp _
                                                        (¬¬Grow q6 1 q15) (@Iff.refl _) q84 (@Iff.mpr _ _ (@Iff.refl _) q79) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q7 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl) (byContradiction q86) q12 (Tropic.Mag.rootMark q5 q6) :); have q100 := (fun (q94 : ¬Tropic.Promo q5 true q9 q15) =>
                                                        have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl) q94 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 13))
                                                        (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q90 q95) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q9 _
                                                        (@Tropic.Lin.radd q5 q16 q15 _ (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) _ _ q90 (@Tropic.Op.subRow q5 _ q9))) _ q97 :);
                                                        (Tropic.Lin.finish q5 q16 true q9 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) q98 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q75 :) :); have q101 := (Tropic.Step.promo_sign _ _ _ _ (byContradiction q100) :);
                                                        have q103 := (fun (q88 : ¬Tropic.Cmp q5 q35 q15 q9) => have q92 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) q88 :);
                                                        have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q90 q91) (Tropic.Pack.spot (Nat.pow 15 3)) q92 :);
                                                        (Tropic.Lin.finish q5 q16 true q15 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q93) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q101 :) :);
                                                        have q104 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q86) q12 :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q15 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) (byContradiction q103) q104 (Tropic.Mag.twoMark q5 q6) :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q16 q6 q35 q9 _
                                                        (Tropic.spot_intro q5 q16 3 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 0 _ 15 rfl rfl) q78 q11 (Tropic.Mag.twoMark q5 q6)) _ q105 :);
                                                        have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ q107 _ _ (Tropic.spot_intro q5 q16 1 q7 15 rfl rfl) q69 (Tropic.Step.cmp_link _ q35 _ _ q78 q11) _
                                                        (Tropic.Mag.plus _ _ _ _ q87 _ q106) q108 :); (Tropic.Mag.finish _ _ q109 :)
                                                      exact byContradiction q110)

/-- Bar formula persists by unit group weight. -/
theorem red_roll {p : z.P} (hp : p ∈ z.marks) (U : (C z).Zone a) (d : Tick z.G) :
    ((red p U).roll (z.G.res d.val)).dim = max (z.G.res z.D - z.G.res d.val) 0 * U.dim := by
  obtain ⟨x,h,rfl⟩ := rep U
  rw [Batch.red_eq, ← Lab.zone_run,ambient_dim,Batch.zone,Batch.sale_dim]
  refine (congrArg (reval (cloud z)) ?_).trans (ingress hp _)
  funext i
  change ((localAt i).zone _).dim = _
  rw [Lab.zone_run,Batch.pan_local]
  split_ifs
  · exact x.pane_roll ..
  · exact Zone.dim_eq_zero.mpr (bot_unique (Zone.roll_le_self ..))

theorem free_red {p : z.P} (hp : p ∈ z.marks) (U : (C z).Zone a) :
    (red p U).obj.Free (z.G.res z.D) U.dim := by
  refine ⟨D_nonneg z,fun t => ?_⟩
  have e := red_roll hp U (Motor.clock t)
  rw [Motor.roll_eq_push, show z.G.res (Motor.clock t).val = max t 0 from Scale.res_val _] at e
  change (((red p U).roll t ⊔ ⊥).dim - (⊥ : (H z).Zone a).dim) = _
  rw [sup_bot_eq,Zone.dim_bot,sub_zero]
  exact e
