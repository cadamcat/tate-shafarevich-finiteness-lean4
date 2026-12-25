-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
open Classical
variable (z : Params)

@[simp] theorem scalar_one : z.scalar 1 = 1 := by (suffices q0 : ∀ (capture : Type), ∀ (x3 : StationField), @Eq (Matrix capture capture x3.K) (@HSMul.hSMul x3.K (Matrix capture capture x3.K) (Matrix capture capture x3.K) _ 1 1) 1 from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let q4 := z.L
                                                      let q7 := z.k
                                                      have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q19 := (fun (q5 : ShelfModel.Sample → StationField)
                                                        (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q8 q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ q4 _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElK._proof_1 q7) _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ρ.1.1.2.K) (NF.K q7) _ 1 _ (fun i => 1) q10 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q7 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ q5
                                                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) q6) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (NF.mat q7 q4 q4) _ 1 _ (fun i => 1) q12 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q7 q4 q4 1 1) _ q14 :);
                                                        have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q2 q16) (q5 q16) :); have q18 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (scalar z 1) _ _ _ q15 q13) q17 :);
                                                        (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q19 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                                                      exact Transfer.doneClose _ _ q23); intro capture capture); rw [one_smul]
@[simp] theorem scalar_zero : z.scalar 0 = 0 := by (suffices q0 : ∀ (capture : Type), ∀ (x3 : StationField), @Eq (Matrix capture capture x3.K) (@HSMul.hSMul x3.K (Matrix capture capture x3.K) (Matrix capture capture x3.K) _ 0 1) 0 from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q4 := z.L
                                                       let q7 := z.k
                                                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q20 := (fun (q5 : ShelfModel.Sample → StationField)
                                                         (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q8 q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ q4 _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElK._proof_1 q7) _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         ρ.1.1.2.K) (NF.K q7) _ 0 _ (fun i => 0) q10 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q7 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ q5
                                                         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) q6) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (NF.mat q7 q4 q4) _ 1 _ (fun i => 1) q12 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q7 q4 q4 0 1) _ q14 :);
                                                         have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElMat._proof_1 q7 q4 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ q5 (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2
                                                         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) q3) q6) :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 (q2 q17) (q5 q17) :);
                                                         have q19 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (scalar z 0) _ _ _ q15 q16) q18 :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                         (Type 1) StationField) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
                                                       exact Transfer.doneClose _ _ q24); intro capture capture); rw [zero_smul]
theorem scalar_add (x y) : z.scalar (x+y) = z.scalar x + z.scalar y := by (suffices q0 : ∀ (capture : Type), ∀ (x5 : StationField), ∀ (x6 : x5.K), ∀ (x7 : x5.K), @Eq (Matrix capture capture x5.K) ((x6 + x7) • 1) (x6 • 1 + x7 • 1) from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              let q4 := z.L
                                                                              let q7 := z.k
                                                                              let q22 := NF.mat q7 q4 q4
                                                                              have q25 := NF.instAddElMat._proof_1 q7 q4 q4 (scalar z x) (scalar z y)
                                                                              have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q44 := (fun
                                                                                (q5 : ShelfModel.Sample → StationField) (q6 : Rep q1 q7 q5) => have q42 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → (q5 (q8.run i)).K)
                                                                                (q10 : Rep q8.stage x q9) => have q40 := (fun (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → (q5 (q8.run (q11.run i))).K)
                                                                                (q13 : Rep q11.stage y q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => q5 (q8.run (q11.run i)))
                                                                                (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q6 q8) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q11.run i))) q14 (Rep.reidx (Rep.reidx q3 q8) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q11.run i))) q15 (Rep.reidx (Rep.reidx q3 q8) q11) :); have q17 := (Transfer.Prog.models_push _
                                                                                (fun ρ => ρ.2.K) (NF.K q7) _ x _ (fun i => q9 (q11.run i)) q14 (Rep.reidx q10 q11) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K)
                                                                                (NF.K q7) _ y _ q12 q17 q13 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElK._proof_1 q7 x y) _ q18 :); have q20 := (Transfer.Prog.models_push _
                                                                                (fun ρ => ρ.1.1.2.K) (NF.K q7) _ (x + y) _ (fun i => q9 (q11.run i) + q12 i) q16 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (NF.instOneElMat._proof_1 q7 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
                                                                                (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11)) (Rep.reidx (Rep.reidx q6 q8) q11)) :); have q23 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q22 _ 1 _ (fun i => 1) q20 q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (NF.instSMulElKMat._proof_1 q7 q4 q4 (x + y) 1) _ q23 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q7 q4 q4 x 1) _
                                                                                (@Transfer.Prog.models_push _ _ _ q22 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q16 (Rep.reidx q10 q11)) q21) :);
                                                                                have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q11.run i)))
                                                                                (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q11.run i))) q27 (Rep.reidx (Rep.reidx q3 q8) q11) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                StationField) (fixed StationField) _ q7 _ (fun i => q5 (q8.run (q11.run i))) q28 (Rep.reidx (Rep.reidx q6 q8) q11) :);
                                                                                have q30 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q22
                                                                                (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q7) (scalar z x) (fun i =>
                                                                                ⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run i))⟩, q2 (q8.run (q11.run i))⟩, q5 (q8.run (q11.run i))⟩) (fun i => q9 (q11.run i) • 1) q29 q26 :);
                                                                                have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q7) _ y _ q12 q16 q13 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q22 _ 1 _ (fun i => 1) q31 q21 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (NF.instSMulElKMat._proof_1 q7 q4 q4 y 1) _ q32 :); have q34 := (@Transfer.Prog.models_push q11.stage
                                                                                ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q22
                                                                                (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q22 (Transfer.Prog.push
                                                                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                                (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q7) (scalar z x)) (scalar z y)
                                                                                (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run i))⟩, q2 (q8.run (q11.run i))⟩, q5 (q8.run (q11.run i))⟩, q9 (q11.run i) • 1⟩) (fun i => q12 i • 1) q30 q33 :);
                                                                                have q35 := (Transfer.tr_eq _ _ (scalar z (x + y)) _ _ _ q24 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q34) :); have q38 := (fun (q36 : ShelfModel.Sample) => q0
                                                                                (q2 (q8.run (q11.run q36))) (q5 (q8.run (q11.run q36))) (q9 (q11.run q36)) (q12 q36) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q35 q38) :) :);
                                                                                (Transfer.discharge _ _ (NF.K q7) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _
                                                                                (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q5 q6 q8))) q40 :) :); (Transfer.discharge _ _ (NF.K q7) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                                (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                (@Transfer.tr_std q1 (Type 1) StationField) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
                                                                              exact Transfer.doneClose _ _ q48); clear x y; intro capture capture x y); rw [add_smul]
theorem scalar_neg (x) : z.scalar (-x) = -(z.scalar x) := by (suffices q0 : ∀ (capture : Type), ∀ (x4 : StationField), ∀ (x5 : x4.K), @Eq (Matrix capture capture x4.K) (-x5 • 1) (-(x5 • 1)) from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 let q4 := z.L
                                                                 let q7 := z.k
                                                                 let q18 := NF.mat q7 q4 q4
                                                                 have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q34 := (fun (q5 : ShelfModel.Sample → StationField)
                                                                   (q6 : Rep q1 q7 q5) => have q32 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → (q5 (q8.run i)).K) (q10 : Rep q8.stage x q9) =>
                                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => q5 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
                                                                   (Rep.reidx q6 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run i)) q11 (Rep.reidx q3 q8) :);
                                                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run i)) q12 (Rep.reidx q3 q8) :);
                                                                   have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (NF.K q7) _ x _ q9 q11 q10 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                   (NF.instNegElK._proof_1 q7 x) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q7) _ (-x) _ (fun i => -q9 i) q13 q15 :);
                                                                   have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q7 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q7 _ _ (@Transfer.Prog.models_push _
                                                                   (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8)) (Rep.reidx q6 q8)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                   Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q18 _ 1 _ (fun i => 1) q16 q17 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q7 q4 q4 (-x) 1) _ q19 :);
                                                                   have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q7) _ x _ q9 q13 q10 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                   Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q18 _ 1 _ (fun i => 1) q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q7 q4 q4 x 1) _ q22 :);
                                                                   have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
                                                                   (Rep.reidx q3 q8) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run i)) q24 (Rep.reidx q3 q8) :);
                                                                   have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => q5 (q8.run i)) q25 (Rep.reidx q6 q8) :);
                                                                   have q27 := (@Transfer.Prog.models_push q8.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q18 (Transfer.Prog.push
                                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q7) (scalar z x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run i)⟩, q2
                                                                   (q8.run i)⟩, q5 (q8.run i)⟩) (fun i => q9 i • 1) q26 q23 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElMat._proof_1 q7 q4 q4 (scalar z x)) _ q27 :);
                                                                   have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q2 (q8.run q29)) (q5 (q8.run q29)) (q9 q29) :); have q31 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (scalar z
                                                                   (-x)) _ _ _ q20 q28) q30 :); (Transfer.doneBase q8.stage _ q31 :) :); (Transfer.discharge _ _ (NF.K q7) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                   (Type 1) StationField) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
                                                                 exact Transfer.doneClose _ _ q38); clear x; intro capture capture x); rw [neg_smul]

theorem scalar_mul (x y) : z.scalar (x*y) = z.scalar x * z.scalar y := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ (x8 : x7.K), ∀ (x9 : x7.K), ∀ (x10 : Finite capture), @Eq (Matrix capture capture x7.K) ((x8 * x9) • 1) (@HMul.hMul (Matrix capture capture x7.K)
     (Matrix capture capture x7.K) (Matrix capture capture x7.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x7.K (@Fintype.ofFinite capture (NF.instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x7⟩, capture⟩, x10⟩, x8 • 1⟩, x9 • 1⟩)) _ _) (x8 • 1) (x9 • 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := z.k
      let q14 := NF.K q10
      let q31 := NF.mat q10 q4 q4
      have q34 := @NF.instHMulElMatOfHFinite._proof_2 q10 q4 _ q4 (Settings.finite z.toSettings) (scalar z x) (scalar z y)
      have q41 := Settings.finite z.toSettings
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q58 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q56 := (fun (q8 : ShelfModel.Sample → StationField)
        (q9 : Rep q6.stage q10 q8) => have q54 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → (q8 (q11.run i)).K) (q13 : Rep q11.stage x q12) => have q52 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → (q8
        (q11.run (q15.run i))).K) (q17 : Rep q15.stage y q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q18 :); have q50 := (fun (q20 : Reidx q15.stage) (q21 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run (q11.run
        (q15.run (q20.run i)))))) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => q8 (q11.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q15) q20) :); have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run
        (q11.run (q15.run (q20.run i))))) q22 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run i))))) q24 q23 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) q14 _ x _ (fun i => q12 (q15.run (q20.run i))) q22 (Rep.reidx (Rep.reidx q13 q15) q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K) q14 _ y _ (fun i => q16
        (q20.run i)) q26 (Rep.reidx q17 q20) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instMulElK._proof_1 q10 x y) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q14 _ (x * y) _ (fun i => q12 (q15.run
        (q20.run i)) * q16 (q20.run i)) q25 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q10 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q20.stage) q23) (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q15) q20)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q31 _ 1 _ (fun i => 1) q29 q30 :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q10 q4 q4 (x * y) 1) _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run
        (q15.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run i))))) q35 q23 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => q8 (q11.run (q15.run (q20.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q15) q20) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run i))))) q37 q23 :); have q39 := (@Transfer.Prog.models_assumeProof q20.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q10) q4) (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩, q8 (q11.run
        (q15.run (q20.run i)))⟩, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩) q21 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q10 q4 q4 x 1) _ (@Transfer.Prog.models_push _ _ _ q31 _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q14 _ x _ _ q25 (Rep.reidx (Rep.reidx q13 q15) q20)) q30) :); have q42 := (@Transfer.Prog.models_push q20.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q31 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q4) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q10) q4) q41) (scalar z x) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩, q8 (q11.run (q15.run
        (q20.run i)))⟩, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩, q21 i⟩) (fun i => q12 (q15.run (q20.run i)) • 1) q39 q40 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q10 q4 q4 y 1) _
        (@Transfer.Prog.models_push _ _ _ q31 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q14 _ y _ _ q25 (Rep.reidx q17 q20)) q30) :); have q44 := (@Transfer.Prog.models_push q20.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q31
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q31 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q4) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q10) q4) q41) (scalar z x)) (scalar z y) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run
        (q15.run (q20.run i))))⟩, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩, q8 (q11.run (q15.run (q20.run i)))⟩, q2 (q6.run (q11.run (q15.run (q20.run i))))⟩, q21 i⟩, q12 (q15.run (q20.run i)) • 1⟩) (fun i => q16
        (q20.run i) • 1) q42 q43 :); have q45 := (Transfer.tr_eq _ _ (scalar z (x * y)) _ _ _ q33 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q44) :); have q48 := (fun (q46 : ShelfModel.Sample) => q0 _ (q7 (q11.run (q15.run (q20.run q46)))) (q8
        (q11.run (q15.run (q20.run q46)))) (q12 (q15.run (q20.run q46))) (q16 (q20.run q46)) (q21 q46) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.dischargeProof _ _ _ (id
        (Settings.finite z.toSettings)) _ (Transfer.tr_fact (IsHFinite q4) _ q19) q50 :) :); (Transfer.discharge _ _ q14 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q10 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q8 q9 q11))) q52 :) :); (Transfer.discharge _ _ q14 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q10 _ q8
        (@Transfer.Prog.models_empty _) q9)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) StationField) q56 :) :); (Transfer.dischargeProof _ _ _ f _ q5 q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q59 :)
      exact Transfer.doneClose _ _ q61); clear x y f; intro capture f capture x y capture)
  let := @Fintype.ofFinite _ f
  rw [smul_mul_assoc, one_mul, smul_smul]

theorem scalar_mul_matrix (x A) : z.scalar x * A = x • A := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ (x8 : Finite capture), ∀ (x9 : x7.K), ∀ (x10 : Matrix capture capture x7.K), @Eq (Matrix capture capture x7.K) (@HMul.hMul (Matrix capture capture x7.K)
     (Matrix capture capture x7.K) (Matrix capture capture x7.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x7.K (@Fintype.ofFinite capture (NF.instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x7⟩, capture⟩, x8⟩, x9 • 1⟩, x10⟩)) _ _) (x9 • 1) x10) (x9 • x10) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := z.k
      have q24 := @NF.instHMulElMatOfHFinite._proof_2 q10 q4 _ q4 (Settings.finite z.toSettings) (scalar z x) A
      let q38 := NF.mat q10 q4 q4
      have q41 := Settings.finite z.toSettings
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q57 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q11 := (Transfer.tr_fact (IsHFinite q4) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q6))) :); have q55 := (fun (q8 : ShelfModel.Sample → StationField)
        (q9 : Rep q6.stage q10 q8) => have q53 := (fun (q12 : Reidx q6.stage) (q13 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run (q12.run i)))) => have q51 := (fun (q14 : Reidx q12.stage) (q15 : (i : ShelfModel.Sample) → (q8 (q12.run
        (q14.run i))).K) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q14.run i)))) q17 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q12) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => q8 (q12.run (q14.run i))) q18 (Rep.reidx (Rep.reidx q9 q12) q14) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q50 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q2 (q6.run (q12.run (q14.run (q21.run i))))) (q2 (q6.run
        (q12.run (q14.run (q21.run i))))) (q8 (q12.run (q14.run (q21.run i)))).K) (q23 : Rep q21.stage A q22) => have q26 := (fun (q25 : ShelfModel.Sample) => q13 (q14.run (q21.run q25)) :); have q27 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q12) q14) q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q14.run (q21.run i))))) q28 q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q10 _ (fun i => q8 (q12.run (q14.run (q21.run i)))) q29 (Rep.reidx (Rep.reidx (Rep.reidx q9 q12) q14) q21) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _
        (fun i => q2 (q6.run (q12.run (q14.run (q21.run i))))) q30 q27 :); have q32 := (@Transfer.Prog.models_assumeProof q21.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q10) q4) (Settings.finite z.toSettings)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q12.run (q14.run (q21.run i))))⟩, q2 (q6.run (q12.run (q14.run (q21.run i))))⟩, q8 (q12.run (q14.run (q21.run i)))⟩, q2 (q6.run (q12.run (q14.run (q21.run i))))⟩) q26 q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => q8 (q12.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q12) q14) q21) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q14.run (q21.run i))))) q33 q27 :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q14.run (q21.run i))))) q34 q27 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q10) _ x _ (fun i => q15 (q21.run i)) q35
        (Rep.reidx q16 q21) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q10 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _ q28 (Rep.reidx (Rep.reidx (Rep.reidx q9 q12) q14) q21)) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q38 _ 1 _ (fun i => 1) q36 q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q10 q4 q4 x 1) _ q39 :);
        have q42 := (@Transfer.Prog.models_push q21.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q38 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q4) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q10) q4) q41) (scalar z x) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q12.run (q14.run (q21.run i))))⟩, q2 (q6.run (q12.run (q14.run (q21.run i))))⟩, q8 (q12.run (q14.run
        (q21.run i)))⟩, q2 (q6.run (q12.run (q14.run (q21.run i))))⟩, q13 (q14.run (q21.run i))⟩) (fun i => q15 (q21.run i) • 1) q32 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q38 _ A _ q22 q42 q23 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q10 q4 q4 x A) _ (@Transfer.Prog.models_push _ _ _ q38 _ A _ q22 q36 q23) :);
        have q45 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q43) q44 :); have q48 := (fun (q46 : ShelfModel.Sample) => q0 _ (q7 (q12.run (q14.run (q21.run q46)))) (q8 (q12.run (q14.run (q21.run q46)))) (q13
        (q14.run (q21.run q46))) (q15 (q21.run q46)) (q22 q46) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (mat z) _ _ q20 q50 :) :); (Transfer.discharge _ _ (NF.K q10) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q10 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q8 q9 q12))) q51 :) :); (Transfer.dischargeProof _ _ _ (id
        (Settings.finite z.toSettings)) _ q11 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) StationField) q55 :) :); (Transfer.dischargeProof _ _ _ f _ q5 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q58 :)
      exact Transfer.doneClose _ _ q60); clear x A f; intro capture f capture capture x A)
  let := @Fintype.ofFinite _ f
  rw [smul_mul_assoc, one_mul]

theorem matrix_mul_scalar (A x) : A * z.scalar x = x • A := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ (x8 : Finite capture), ∀ (x9 : Matrix capture capture x7.K), ∀ (x10 : x7.K), @Eq (Matrix capture capture x7.K) (@HMul.hMul (Matrix capture capture x7.K)
     (Matrix capture capture x7.K) (Matrix capture capture x7.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x7.K (@Fintype.ofFinite capture (NF.instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x7⟩, capture⟩, x8⟩, x9⟩, x10 • 1⟩)) _ _) x9 (x10 • 1)) (x10 • x9) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := z.k
      have q25 := @NF.instHMulElMatOfHFinite._proof_2 q11 q5 _ q5 (Settings.finite z.toSettings) A (scalar z x)
      let q35 := NF.mat q11 q5 q5
      have q44 := Settings.finite z.toSettings
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q59 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q12 := (Transfer.tr_fact (IsHFinite q5) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q7))) :); have q57 := (fun (q9 : ShelfModel.Sample → StationField)
        (q10 : Rep q7.stage q11 q9) => have q55 := (fun (q13 : Reidx q7.stage) (q14 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q13.run i)))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run
        (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run i))) q15 (Rep.reidx
        (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q11 _ (fun i => q9 (q13.run i)) q16 (Rep.reidx q10 q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q54 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q13.run (q19.run i)))) (q2 (q7.run (q13.run (q19.run i)))) (q9 (q13.run (q19.run i))).K)
        (q21 : Rep q19.stage A q20) => have q52 := (fun (q22 : Reidx q19.stage) (q23 : (i : ShelfModel.Sample) → (q9 (q13.run (q19.run (q22.run i)))).K) (q24 : Rep q22.stage x q23) => have q27 := (fun (q26 : ShelfModel.Sample) => q14
        (q19.run (q22.run q26)) :); have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q19) q22 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q19.run (q22.run i)))))
        (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q19.run (q22.run i))))) q29 q28 :); have q31 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q13) q19) q22 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q11 _ (fun i => q9 (q13.run (q19.run (q22.run i)))) q30 q31 :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q19.run (q22.run i))))) q32 q28 :); have q34 := (@Transfer.Prog.models_assumeProof q22.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ =>
        Finite ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q5) q11) q5) (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run
        (q19.run (q22.run i))))⟩, q2 (q7.run (q13.run (q19.run (q22.run i))))⟩, q9 (q13.run (q19.run (q22.run i)))⟩, q2 (q7.run (q13.run (q19.run (q22.run i))))⟩) q27 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q35 _ A _ (fun i => q20 (q22.run i)) q34 (@Rep.reidx _ _ _ A q20 q21 q22) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q11 _ (fun i => q9
        (q13.run (q19.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q31 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q19.run (q22.run i))))) q37 q28 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q19.run (q22.run i))))) q38 q28 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q11) _ x _ q23 q39 q24 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q11 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q11 _ _ q29 q31) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q35 _ 1 _ (fun i => 1) q40 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q11 q5 q5 x 1) _ q42 :); have q45 := (@Transfer.Prog.models_push q22.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q35
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q35 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q5) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q5) q5) q11) q5) q44) A) (scalar z x) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run (q19.run (q22.run i))))⟩, q2 (q7.run (q13.run (q19.run
        (q22.run i))))⟩, q9 (q13.run (q19.run (q22.run i)))⟩, q2 (q7.run (q13.run (q19.run (q22.run i))))⟩, q14 (q19.run (q22.run i))⟩, q20 (q22.run i)⟩) (fun i => q23 i • 1) q36 q43 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q11 q5 q5 x A) _ (@Transfer.Prog.models_push _ _ _ q35 _ A _ _ q40 (@Rep.reidx _ _ _ A q20 q21 q22)) :); have q47 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q45) q46 :);
        have q50 := (fun (q48 : ShelfModel.Sample) => q0 _ (q8 (q13.run (q19.run (q22.run q48)))) (q9 (q13.run (q19.run (q22.run q48)))) (q14 (q19.run (q22.run q48))) (q20 (q22.run q48)) (q23 q48) :); (Transfer.doneBase q22.stage _
        (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (NF.K q11) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _
        (Rep.reidx q10 q13) q19))) q52 :) :); (Transfer.discharge _ _ (mat z) _ _ q18 q54 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q12 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage (Type 1) StationField) q57 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); clear A x f; intro capture f capture capture A x)
  let := @Fintype.ofFinite _ f
  rw [Matrix.mul_smul, mul_one]

theorem scalar_comm (x A) : z.scalar x * A = A * z.scalar x := by
  rw [scalar_mul_matrix, matrix_mul_scalar]

theorem full_scalar {x} (h : x ≠ 0) : z.Full (z.scalar x) := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ {x8 : x7.K}, (¬x8 = 0) → ∀ (x10 : Finite capture), @Function.Injective (capture → x7.K) (capture → x7.K) (@Matrix.mulVec capture capture x7.K _
     (@Fintype.ofFinite capture (NF.Full._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x7⟩, x10⟩, x8 • 1⟩)) (x8 • 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := z.k
      let q30 := NF.mat q10 q4 q4
      have q33 := Full._proof_1 z
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q47 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q45 := (fun (q8 : ShelfModel.Sample → StationField)
        (q9 : Rep q6.stage q10 q8) => have q43 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → (q8 (q11.run i)).K) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q10 _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElK._proof_1 q10) _ q14 :);
        have q16 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q15) :); have q42 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), ¬q12 (q17.run i) = 0) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q17) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q19 :); have q40 := (fun (q21 : Reidx q17.stage) (q22 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run (q11.run (q17.run (q21.run i)))))) => have q23 := (@Transfer.Prog.models_assumeProof q21.stage
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) q10) (Full._proof_1 z) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q17.run (q21.run i))))⟩, q8 (q11.run (q17.run (q21.run i)))⟩) q22 (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q17) q21)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q9 q11) q17) q21)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => q8 (q11.run (q17.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q9 q11) q17) q21) :); have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q17) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2
        (q6.run (q11.run (q17.run (q21.run i))))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run (q17.run (q21.run i))))) q26 q25 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q10) _ x _ (fun i => q12 (q17.run (q21.run i))) q27 (Rep.reidx (Rep.reidx q13 q17) q21) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instOneElMat._proof_1 q10 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q21.stage) q25) (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q11) q17) q21)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q30 _ 1 _ (fun i => 1) q28 q29 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q10 q4 q4 x 1) _ q31 :); have q34 := (@Transfer.Prog.models_push q21.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q30
        (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q10) q33) (scalar z x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q17.run (q21.run i))))⟩, q8 (q11.run (q17.run
        (q21.run i)))⟩, q22 i⟩) (fun i => q12 (q17.run (q21.run i)) • 1) q23 q32 :); have q35 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) => @Function.Injective (ρ.1.1.1.2 → ρ.1.1.2.K) (ρ.1.1.1.2 → ρ.1.1.2.K) (@Matrix.mulVec ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K _
        (@Fintype.ofFinite ρ.1.1.1.2 (NF.Full._proof_1 ρ)) ρ.2)) _ _ q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => q0 _ (q7 (q11.run (q17.run (q21.run q36)))) _ (q18 (q21.run q36)) (q22 q36) :); (Transfer.doneBase q21.stage _
        (Transfer.finish (Full z (scalar z x)) _ q35 q38) :) :); (Transfer.dischargeProof _ _ _ (id (Full._proof_1 z)) _ (Transfer.tr_fact (IsHFinite q4) _ q20) q40 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q42 :) :);
        (Transfer.discharge _ _ (NF.K q10) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q10 _ q8 (@Transfer.Prog.models_empty _) q9)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q6.stage (Type 1) StationField) q45 :) :); (Transfer.dischargeProof _ _ _ f _ q5 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :)
      exact Transfer.doneClose _ _ q50); clear x h f; intro capture f capture x h capture)
  let := @Fintype.ofFinite _ f
  intro a b hab
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hab
  exact smul_right_injective _ h hab

theorem vert_scalar_mul (x A) : z.vert (z.scalar x) * A = x • A := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ (x8 : Finite capture), ∀ (x9 : x7.K), ∀ (x10 : (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K), @Eq ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@HMul.hMul ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@instHMul ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@Pi.instMul (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) (fun a => Matrix capture capture x7.K) (fun (i : @AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x7.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
     (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ x7.K x7.K _ _ _
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)))) capture) x7) x8) (fun x => x9 • 1)) x10))) _ _))) (fun x => x9 • 1) x10) (x9 • x10) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q21 := NF.Gal q12
      have q32 := @NF.instMulElArrMatOfHFinite._proof_2 q12 q21 _ (Settings.finite z.toSettings) (vert z (scalar z x)) A
      let q46 := NF.mat q12 q5 q5
      let q53 := Arr q21 q46
      have q54 := Settings.finite z.toSettings
      have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q74 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q13 := (Transfer.tr_fact (IsHFinite q5) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q7))) :); have q72 := (fun (q9 : ShelfModel.Sample → StationField)
        (q10 : Rep q7.stage q12 q9) => have q70 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q14.run i)))) => have q68 := (fun (q16 : Reidx q14.stage) (q17 : (i : ShelfModel.Sample) → (q9 (q14.run
        (q16.run i))).K) (q18 : Rep q16.stage x q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q14.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
        (Rep.reidx q10 q14) q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Gal((q9 (q14.run (q16.run i))).K/ℚ))
        (@Transfer.Prog.models_empty q16.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q14.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q14) q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q14.run (q16.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q14.run (q16.run i))) q24 (Rep.reidx (Rep.reidx q10 q14) q16) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q7.run (q14.run (q16.run i)))) (q2 (q7.run (q14.run (q16.run i)))) (q9 (q14.run
        (q16.run i))).K) q22 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q67 := (fun (q29 : Reidx q16.stage) (q30 : (i : ShelfModel.Sample) → Gal((q9 (q14.run (q16.run
        (q29.run i)))).K/ℚ) → Matrix (q2 (q7.run (q14.run (q16.run (q29.run i))))) (q2 (q7.run (q14.run (q16.run (q29.run i))))) (q9 (q14.run (q16.run (q29.run i)))).K) (q31 : Rep q29.stage A q30) => have q34 := (fun
        (q33 : ShelfModel.Sample) => q15 (q16.run (q29.run q33)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Gal((q9 (q14.run (q16.run (q29.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q29.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ q12 _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q11 _ _ _ (Rep.reidx (Rep.reidx q10 q14) q16) q29))) :); have q36 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q16) q29 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q14.run (q16.run (q29.run i))))) q35 q36 :); have q38 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q14) q16) q29 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q14.run (q16.run (q29.run i)))) q37 q38 :); have q40 := (@Transfer.Prog.models_assumeProof q29.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q21) q5) q12) (Settings.finite z.toSettings) (fun i => ⟨⟨⟨PUnit.unit, Gal((q9 (q14.run (q16.run (q29.run i)))).K/ℚ)⟩, q2 (q7.run (q14.run (q16.run
        (q29.run i))))⟩, q9 (q14.run (q16.run (q29.run i)))⟩) q34 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q14.run (q16.run (q29.run i))))
        (@Transfer.Prog.models_empty q29.stage) q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q14.run (q16.run (q29.run i))))) q41 q36 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q14.run (q16.run (q29.run i))))) q42 q36 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q12) _ x _ (fun i => q17 (q29.run i)) q43 (Rep.reidx q18 q29) :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q12 q5) _ (@Transfer.Prog.models_push _ _ _ q11 _ q12 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q29.stage) q36) q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q46 _ 1 _ (fun i => 1) q44 q45 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q12 q5 q5 x 1) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q14.run (q16.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q38 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q14.run (q16.run (q29.run i))))) q49 q36 :); have q51 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × StationField) × Type)
        (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q11 Transfer.Prog.empty q12) q5) (scalar z x) (fun i =>
        ⟨⟨PUnit.unit, q9 (q14.run (q16.run (q29.run i)))⟩, q2 (q7.run (q14.run (q16.run (q29.run i))))⟩) (fun i => q17 (q29.run i) • 1) q50 q48 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (scalar z x)) _ q51 :);
        have q55 := (@Transfer.Prog.models_push q29.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q53 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q5) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q21) q5) q12) q54) (vert z (scalar z x)) (fun i => ⟨⟨⟨⟨PUnit.unit, Gal((q9 (q14.run (q16.run (q29.run i)))).K/ℚ)⟩, q2 (q7.run (q14.run (q16.run
        (q29.run i))))⟩, q9 (q14.run (q16.run (q29.run i)))⟩, q15 (q16.run (q29.run i))⟩) (fun i x => q17 (q29.run i) • 1) q40 q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q53 _ A _ q30 q55 q31 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Gal((q9 (q14.run (q16.run (q29.run i)))).K/ℚ)) q41
        (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q14.run (q16.run (q29.run i))))) q57 q36 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2.K) (NF.K q12) _ x _ (fun i => q17 (q29.run i)) q58 (Rep.reidx q18 q29) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) q53 _ A _ q30 q59 q31 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKArrMat._proof_1 q12 q21 q5 x A) _ q60 :); have q62 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q56) q61 :); have q65 := (fun
        (q63 : ShelfModel.Sample) => q0 _ (q8 (q14.run (q16.run (q29.run q63)))) (q9 (q14.run (q16.run (q29.run q63)))) (q15 (q16.run (q29.run q63))) (q17 (q29.run q63)) (q30 q63) :); (Transfer.doneBase q29.stage _
        (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ (branch z) _ _ q28 q67 :) :); (Transfer.discharge _ _ (NF.K q12) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ q12 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q11 _ _ q9 q10 q14))) q68 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q13 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
        (Type 1) StationField) q72 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :)
      exact Transfer.doneClose _ _ q77); clear x A f; intro capture f capture capture x A)
  let := @Fintype.ofFinite _ f
  funext σ
  simp

theorem scalar_commB (x A) : z.vert (z.scalar x) * A = A * z.vert (z.scalar x) := by
  rw [vert_scalar_mul]
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ (x8 : x7.K), ∀ (x9 : (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K), ∀ (x10 : Finite capture), @Eq ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (x8 • x9) (@HMul.hMul ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@instHMul ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@Pi.instMul (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)))
     (fun a => Matrix capture capture x7.K) (fun (i : @AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) =>
     @Matrix.instMulOfFintypeOfAddCommMonoid capture x7.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
     (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ x7.K x7.K _ _ _
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)))) capture) x7) x10) x9) (fun x => x8 • 1)))) _ _))) x9 (fun x => x8 • 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q16 := NF.Gal q12
      let q36 := NF.mat q12 q5 q5
      let q37 := Arr q16 q36
      have q40 := @NF.instMulElArrMatOfHFinite._proof_2 q12 q16 _ (Settings.finite z.toSettings) A (vert z (scalar z x))
      have q56 := Settings.finite z.toSettings
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q70 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q68 := (fun (q9 : ShelfModel.Sample → StationField)
        (q10 : Rep q7.stage q12 q9) => have q66 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → (q9 (q13.run i)).K) (q15 : Rep q13.stage x q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i =>
        Gal((q9 (q13.run i)).K/ℚ)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ q12 _ _ (@Transfer.Prog.models_empty q13.stage)
        (@Rep.reidx _ q11 _ _ q9 q10 q13))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run i))) q18 (Rep.reidx (Rep.reidx q3 q7) q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i =>
        q9 (q13.run i)) q19 (Rep.reidx q10 q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2
        (q7.run (q13.run i))) (q2 (q7.run (q13.run i))) (q9 (q13.run i)).K) q17 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q65 := (fun (q24 : Reidx q13.stage)
        (q25 : (i : ShelfModel.Sample) → Gal((q9 (q13.run (q24.run i))).K/ℚ) → Matrix (q2 (q7.run (q13.run (q24.run i)))) (q2 (q7.run (q13.run (q24.run i)))) (q9 (q13.run (q24.run i))).K) (q26 : Rep q24.stage A q25) =>
        have q27 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx q3 q7) q13) q24))) :); have q63 := (fun (q28 : Reidx q24.stage) (q29 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q13.run (q24.run (q28.run i)))))) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q13) q24) q28 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q13.run (q24.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q16 _ (fun i => Gal((q9 (q13.run (q24.run (q28.run i)))).K/ℚ)) q31 (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q24) q28 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q24.run (q28.run i))))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q12) _ x _ (fun i => q14
        (q24.run (q28.run i))) q34 (Rep.reidx (Rep.reidx q15 q24) q28) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) q37 _ A _ (fun i => q25 (q28.run i)) q35
        (@Rep.reidx _ _ _ A q25 q26 q28) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKArrMat._proof_1 q12 q16 q5 x A) _ q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Gal((q9
        (q13.run (q24.run (q28.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q24.run
        (q28.run i))))) q41 q33 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q13.run (q24.run (q28.run i)))) q42 q30 :); have q44 := (@Transfer.Prog.models_assumeProof q28.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q16) q5) q12) (Settings.finite z.toSettings) (fun i => ⟨⟨⟨PUnit.unit, Gal((q9 (q13.run (q24.run (q28.run i)))).K/ℚ)⟩, q2 (q7.run (q13.run (q24.run
        (q28.run i))))⟩, q9 (q13.run (q24.run (q28.run i)))⟩) q29 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q37 _ A _ (fun i => q25 (q28.run i)) q44
        (@Rep.reidx _ _ _ A q25 q26 q28) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q12 q5) _ (@Transfer.Prog.models_push _ _ _ q11 _ q12 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q28.stage) q33) q30) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q24.run (q28.run i))))) q31 q33 :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q13.run (q24.run (q28.run i))))) q47 q33 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q12) _ x _ (fun i => q14 (q24.run (q28.run i))) q48 (Rep.reidx
        (Rep.reidx q15 q24) q28) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q36 _ 1 _ (fun i => 1) q49 q46 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q12 q5 q5 x 1) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ z.k _ (fun i => q9 (q13.run (q24.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q30 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i => q2 (q7.run (q13.run (q24.run (q28.run i))))) q52 q33 :); have q54 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × StationField) × Type)
        (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q11 Transfer.Prog.empty q12) q5) (scalar z x) (fun i =>
        ⟨⟨PUnit.unit, q9 (q13.run (q24.run (q28.run i)))⟩, q2 (q7.run (q13.run (q24.run (q28.run i))))⟩) (fun i => q14 (q24.run (q28.run i)) • 1) q53 q51 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z
        (scalar z x)) _ q54 :); have q57 := (@Transfer.Prog.models_push q28.stage ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
        ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q37 (Transfer.Prog.push { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 } (fun
        (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q37 (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun
        (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Finite ρ.1.2) (HFinite q5) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) q11
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q16) q5) q12) q56) A) (vert z (scalar z x)) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, Gal((q9 (q13.run (q24.run (q28.run i)))).K/ℚ)⟩, q2 (q7.run (q13.run (q24.run (q28.run i))))⟩, q9 (q13.run (q24.run (q28.run i)))⟩, q29 i⟩, q25 (q28.run i)⟩) (fun i x => q14 (q24.run (q28.run i)) • 1) q45 q55 :);
        have q58 := (Transfer.tr_eq _ _ _ _ _ _ q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q57) :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 _ (q8 (q13.run (q24.run (q28.run q59)))) (q9 (q13.run (q24.run (q28.run q59)))) (q14
        (q24.run (q28.run q59))) (q25 (q28.run q59)) (q29 q59) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q58 q61) :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q27 q63 :) :);
        (Transfer.discharge _ _ (branch z) _ _ q23 q65 :) :); (Transfer.discharge _ _ (NF.K q12) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ q12 _ q9
        (@Transfer.Prog.models_empty _) q10)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q68 :) :); (Transfer.dischargeProof _ _ _ f _ q6 q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); clear x A f; intro capture f capture x A capture)
  let := @Fintype.ofFinite _ f
  funext σ
  simp

@[simp] theorem ok_scalar_iff (x) : z.OK (z.scalar x) ↔ NF.Whole x := by
  refine ⟨?_, z.ok_scalar⟩
  have i := z.nonempty
  (suffices q0 : ∀ (capture : Type), (Nonempty capture) → ∀ (x6 : StationField), ∀ (x7 : x6.K), (@Integral x6.K capture capture _ (x7 • 1)) → IsIntegral ℤ x7 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q9 := z.k
      let q17 := NF.mat q9 q4 q4
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q34 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) => have q32 := (fun
        (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage q9 q7) => have q30 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → (q7 (q10.run i)).K) (q12 : Rep q10.stage x q11) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q9 _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q8 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q5) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run
        (q10.run i))) q14 (Rep.reidx (Rep.reidx q3 q5) q10) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q9 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q9 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10)) (Rep.reidx q8 q10)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q9) _ x _ q11 q15 q12 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q17 _ 1 _ (fun i => 1) q18 q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q9 q4 q4 x 1) _ q19 :);
        have q21 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q9) q4) q4)
        (scalar z x) (fun i => ⟨⟨⟨PUnit.unit, q7 (q10.run i)⟩, q2 (q5.run (q10.run i))⟩, q2 (q5.run (q10.run i))⟩) (fun i => q11 i • 1) q15 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (NF.K q9) _ x _ q11 q13 q12 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q23 :); have q25 := (Transfer.tr_arrow (OK z (scalar z x))
        (NF.Whole x) _ _ q22 q24 :); have q28 := (fun (q26 : ShelfModel.Sample) => q0 _ (q6 (q10.run q26)) (q7 (q10.run q26)) (q11 q26) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q25 q28) :) :); (Transfer.discharge _ _
        (NF.K q9) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q9 _ q7 (@Transfer.Prog.models_empty _) q8)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
        (Type 1) StationField) q32 :) :); (Transfer.dischargeProof _ _ _ i _ (Transfer.tr_nonempty _ _ q3) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
      exact Transfer.doneClose _ _ q38); clear x i; intro capture i capture x)
  obtain ⟨j⟩ := i
  intro h; simpa using h j j

theorem ht_scalar_eq (x) : z.ht (z.scalar x) = NF.home x / z.n := by
  refine le_antisymm (z.ht_scalar x) ?_
  have i := z.nonempty; have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Nonempty capture) → (Finite capture) → ∀ (x8 : StationField), ∀ (x9 : x8.K), ∀ (x10 : ℕ), @LE.le ℝ Real.partialOrder.toLE (house x9 / Nat.cast x10) (@HDiv.hDiv ℝ ℝ ℝ _ (@rowHt x8.K capture capture _
     (x9 • 1)) (Nat.cast x10)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q12 := z.k
      let q18 : (Hy ℝ) := hnatCast z.n
      have q19 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.home x) q18
      let q28 := scalar z x
      have q29 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht q28) q18
      let q33 := NF.mat q12 q4 q4
      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q54 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
        have q7 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q5))) :); have q53 := (fun
        (q8 : Reidx q5.stage) (q9 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run (q8.run i)))) => have q51 := (fun (q10 : ShelfModel.Sample → StationField) (q11 : Rep q8.stage q12 q10) => have q49 := (fun (q13 : Reidx q8.stage)
        (q14 : (i : ShelfModel.Sample) → (q10 (q13.run i)).K) (q15 : Rep q13.stage x q14) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q12 _ (fun i => q10 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q11 q13) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (NF.K q12) _ x _ q14 q20 q15 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.home._proof_1 q12 x) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.home x) _ (fun i => house (q14 i)) (@Transfer.Prog.models_empty q13.stage) q22 :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q8.run (q13.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q13) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q8.run (q13.run i)))) q30 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q13) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q12 q4) _
        (@Transfer.Prog.models_push _ _ _ _ _ q12 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q13)) (Rep.reidx q11 q13)) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q12) _ x _ q14 q31 q15 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q33 _ 1 _ (fun i => 1) q34 q32 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q12 q4 q4 x 1) _ q35 :); have q37 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q12) q4) q4) q28 (fun i => ⟨⟨⟨PUnit.unit, q10 (q13.run i)⟩, q2 (q5.run (q8.run (q13.run i)))⟩, q2 (q5.run
        (q8.run (q13.run i)))⟩) (fun i => q14 i • 1) q31 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q12 q4 q4 q28) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht q28) _ (fun
        (x38 : ShelfModel.Sample) => @rowHt ((q10 (q13.run x38)).K) (q2 (q5.run (q8.run (q13.run x38)))) (q2 (q5.run (q8.run (q13.run x38)))) _ (q14 x38 • 1)) (@Transfer.Prog.models_empty q13.stage) q38 :); have q47 := (fun
        (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13.stage z.n q16) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i => Nat.cast (q16 i)) q23 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (NF.home x / q18) _ (fun i => house (q14 i) / Nat.cast (q16 i)) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q26) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _
        (fun i => Nat.cast (q16 i)) q39 q25 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ht z q28) _ (fun (x46 : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _ (@rowHt ((q10 (q13.run x46)).K) (q2 (q5.run (q8.run
        (q13.run x46)))) (q2 (q5.run (q8.run (q13.run x46)))) _ (q14 x46 • 1)) (Nat.cast (q16 x46))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q40) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :);
        have q45 := (fun (q43 : ShelfModel.Sample) => q0 _ (q6 (q8.run (q13.run q43))) (q9 (q13.run q43)) (q10 (q13.run q43)) (q14 q43) (q16 q43) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q42 q45) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q47 :) :); (Transfer.discharge _ _ (NF.K q12) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q12 _ q10
        (@Transfer.Prog.models_empty _) q11)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) StationField) q51 :) :); (Transfer.dischargeProof _ _ _ f _ q7 q53 :) :); (Transfer.dischargeProof _ _ _ i _
        (Transfer.tr_nonempty _ _ q3) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
      exact Transfer.doneClose _ _ q58); clear x i f; intro capture i f capture x capture)
  obtain ⟨j⟩ := i
  let := @Fintype.ofFinite _ f
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [house_le]
  refine ⟨rowHt_nonneg _, fun σ => ?_⟩
  apply le_trans _ (le_rowHt _ σ j)
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h; simp [Ne.symm h]
  · simp

theorem clearB (A) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ z.OkB (b • A) ∧
      NF.home b / z.n ≤ z.priceB A + 1/z.n ∧
      z.htB (b • A) ≤ z.priceB A + 1/z.n := by
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), Finite capture → ∀ (capture_1 : StationField) (A : Gal(capture_1.K/ℚ) → Matrix capture capture capture_1.K) (capture_2 : ℕ), ∃ (b : capture_1.K), ¬b = OfNat.ofNat
     (nat_lit 0) ∧ IsIntegral ℤ b ∧ (∀ (σ : Gal(capture_1.K/ℚ)), Integral ((b • A) σ)) ∧ house b / Nat.cast capture_2 ≤ commonPrice A / Nat.cast capture_2 + OfNat.ofNat (nat_lit 1) / Nat.cast capture_2 ∧ (⨆ (i : Gal(capture_1.K/ℚ)), rowHt
     ((b • A) i)) / Nat.cast capture_2 ≤ commonPrice A / Nat.cast capture_2 + OfNat.ofNat (nat_lit 1) / Nat.cast capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := fixed StationField
      let q11 := z.k
      let q12 := NF.Gal q11
      let q28 := NF.K q11
      let q53 := NF.mat q11 q4 q4
      let q54 := Arr q12 q53
      let q64 : (Hy ℝ) := hnatCast z.n
      let q68 := fixed ℝ
      let q74 := 1 / q64
      have q75 := @instAddHy._proof_1 ℝ Real.instAdd (priceB z A) q74
      have q76 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total A) q64
      have q85 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q64
      let q88 := priceB z A + q74
      have q108 := NF.instZeroElK._proof_1 q11
      have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q120 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2
        (q6.run i)) q16 (Rep.reidx q3 q6) :); have q118 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q6.stage q11 q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ q8
        (@Transfer.Prog.models_empty q6.stage) q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i =>
        Gal((q8 i).K/ℚ)) (@Transfer.Prog.models_empty q6.stage) q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ q8 q17 q9 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q2 (q6.run i)) (q2 (q6.run i)) (q8 i).K) q15 q19 :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q117 := (fun (q22 : Reidx q6.stage) (q23 : (i : ShelfModel.Sample) → Gal((q8 (q22.run i)).K/ℚ) → Matrix (q2 (q6.run (q22.run i))) (q2 (q6.run
        (q22.run i))) (q8 (q22.run i)).K) (q24 : Rep q22.stage A q23) => have q115 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q22.stage z.n q25) =>
        have q109 : (∀ (q27 : Obj.El q28) (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → (q8 (q22.run (q29.run i))).K), Rep q29.stage (α := fun (i : ShelfModel.Sample) => (q8 (q22.run
          (q29.run i))).K) q27 q30 → Transfer.Tr q29.stage (¬q27 = Transfer.Prog.read ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => StationField.K ρ.2) (fun (ρ : (_ : PUnit.{1}) × StationField) => OfNat.ofNat
          (nat_lit 0)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) q10 Transfer.Prog.empty q11) (NF.K q11) q108 ∧ NF.Whole q27 ∧ OkB z (q27 • A) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun
          (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q68
          (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q68 Transfer.Prog.empty (NF.home q27 / q64)) q88) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) =>
          ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q68 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q68 Transfer.Prog.empty (htB z
          (q27 • A))) q88)) fun (i : ShelfModel.Sample) => ¬q30 i = OfNat.ofNat (nat_lit 0) ∧ IsIntegral ℤ (A := StationField.K (Sigma.snd (β := fun (ρ : Unit) => StationField) (Sigma.fst (β := fun (ρ : (_ : Unit) × StationField) => ρ.snd
          (β := fun (ρ : Unit) => StationField).K) (Sigma.mk (β := fun (ρ : (_ : Unit) × StationField) => ρ.snd (β := fun (ρ : Unit) => StationField).K) (Sigma.mk (β := fun (ρ : Unit) => StationField) () (q8 (q22.run (q29.run i))))
          (q30 i))))) (Sigma.snd (β := fun (ρ : (_ : Unit) × StationField) => ρ.snd (β := fun (ρ : Unit) => StationField).K) (Sigma.mk (β := fun (ρ : (_ : Unit) × StationField) => ρ.snd (β := fun (ρ : Unit) => StationField).K) (Sigma.mk
          (β := fun (ρ : Unit) => StationField) () (q8 (q22.run (q29.run i)))) (q30 i)) : StationField.K (Sigma.snd (β := fun (ρ : Unit) => StationField) (Sigma.fst (β := fun (ρ : (_ : Unit) × StationField) => ρ.snd (β := fun (ρ : Unit) =>
          StationField).K) (Sigma.mk (β := fun (ρ : (_ : Unit) × StationField) => ρ.snd (β := fun (ρ : Unit) => StationField).K) (Sigma.mk (β := fun (ρ : Unit) => StationField) () (q8 (q22.run (q29.run i)))) (q30 i))))) ∧ (∀ (y : Gal((q8
          (q22.run (q29.run i))).K/ℚ)), Integral (HSMul.hSMul (β := Gal((q8 (q22.run (q29.run i))).K/ℚ) → Matrix (q2 (q6.run (q22.run (q29.run i)))) (q2 (q6.run (q22.run (q29.run i)))) (q8 (q22.run (q29.run i))).K) (q30 i) (q23
          (q29.run i)) y)) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (house
          (q30 i) / Nat.cast (q25 (q29.run i)))) (commonPrice (K := (q8 (q22.run (q29.run i))).K) (q23 (q29.run i)) / Nat.cast (q25 (q29.run i)) + OfNat.ofNat (nat_lit 1) / Nat.cast (q25 (q29.run i))))) : ℝ) (Sigma.snd (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (house (q30 i) / Nat.cast (q25 (q29.run i)))) (commonPrice (K := (q8 (q22.run (q29.run i))).K) (q23
          (q29.run i)) / Nat.cast (q25 (q29.run i)) + OfNat.ofNat (nat_lit 1) / Nat.cast (q25 (q29.run i)))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (HDiv.hDiv (α := ℝ) (⨆ (i_1 : Gal((q8 (q22.run (q29.run i))).K/ℚ)), rowHt (HSMul.hSMul (β := Gal((q8 (q22.run (q29.run i))).K/ℚ) → Matrix (q2 (q6.run (q22.run
          (q29.run i)))) (q2 (q6.run (q22.run (q29.run i)))) (q8 (q22.run (q29.run i))).K) (q30 i) (q23 (q29.run i)) i_1)) (Nat.cast (q25 (q29.run i))))) (commonPrice (K := (q8 (q22.run (q29.run i))).K) (q23 (q29.run i)) / Nat.cast (q25
          (q29.run i)) + OfNat.ofNat (nat_lit 1) / Nat.cast (q25 (q29.run i))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (HDiv.hDiv (α := ℝ)
          (⨆ (i_1 : Gal((q8 (q22.run (q29.run i))).K/ℚ)), rowHt (HSMul.hSMul (β := Gal((q8 (q22.run (q29.run i))).K/ℚ) → Matrix (q2 (q6.run (q22.run (q29.run i)))) (q2 (q6.run (q22.run (q29.run i)))) (q8 (q22.run (q29.run i))).K) (q30 i)
          (q23 (q29.run i)) i_1)) (Nat.cast (q25 (q29.run i))))) (commonPrice (K := (q8 (q22.run (q29.run i))).K) (q23 (q29.run i)) / Nat.cast (q25 (q29.run i)) + OfNat.ofNat (nat_lit 1) / Nat.cast (q25 (q29.run i)))) : ℝ)) := (fun
        (q27 : Obj.El q28) (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → (q8 (q22.run (q29.run i))).K) (q31 : Rep q29.stage q27 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q8
        (q22.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q9 q22) q29) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElK._proof_1 q11) _ q32 :); have q34 := (Transfer.tr_not _ _
        (Transfer.tr_eq _ _ _ _ _ _ q31 q33) :); let q43 := (q27 • A :); have q62 := (fun (q35 : Obj.El q12) (q36 : Reidx q29.stage) (q37 : (i : ShelfModel.Sample) → Gal((q8 (q22.run (q29.run (q36.run i)))).K/ℚ))
        (q38 : Rep q36.stage q35 q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q8 (q22.run (q29.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q22) q29) q36) :); have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q22) q29) q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run
        (q22.run (q29.run (q36.run i))))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q22.run (q29.run (q36.run i))))) q41 q40 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q22.run (q29.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q40 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q22.run (q29.run (q36.run i))))) q44 q40 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q10 _ q11 _ (fun i => q8 (q22.run (q29.run (q36.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q9 q22) q29) q36) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Gal((q8 (q22.run (q29.run (q36.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q36.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q2 (q6.run (q22.run (q29.run (q36.run i))))) (q2 (q6.run (q22.run
        (q29.run (q36.run i))))) (q8 (q22.run (q29.run (q36.run i)))).K) q48 q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Gal((q8 (q22.run (q29.run (q36.run i)))).K/ℚ)) q39
        (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q22.run (q29.run (q36.run i))))) q50 q40 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q28 _ q27 _ (fun i => q30 (q36.run i)) q51 (Rep.reidx q31 q36) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) q54 _ A _
        (fun i => q23 (q29.run (q36.run i))) q52 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q23 q24 q29) q36) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKArrMat._proof_1 q11 q12 q4 q27 A) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q12 (mat z)) _ q43 _ (fun i => q30 (q36.run i) • q23 (q29.run (q36.run i))) q49 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q12 _ q35 _ q37 q57 q38 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 (mat z) q43 q35) _ q58 :); have q60 := (@Transfer.Prog.models_push q36.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q10 Transfer.Prog.empty q11) q4) q4) (ieval q43 q35) (fun i => ⟨⟨⟨PUnit.unit, q8 (q22.run (q29.run
        (q36.run i)))⟩, q2 (q6.run (q22.run (q29.run (q36.run i))))⟩, q2 (q6.run (q22.run (q29.run (q36.run i))))⟩) (fun i => (q30 (q36.run i) • q23 (q29.run (q36.run i))) (q37 i)) q42 q59 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q60 :) :); have q63 := (@Transfer.tr_all q29.stage q12 (fun i => Gal((q8 (q22.run (q29.run i))).K/ℚ)) (fun σ => OK z (ieval q43 σ)) (fun i σ => Integral ((q30 i • q23 (q29.run i)) σ))
        (@Transfer.Prog.rep_readType _ _ _ _ _ q32) q62 :); have q65 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.home q27) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) q28 _ q27 _ q30 q32 q31 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.home._proof_1 q11 q27) _ q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (NF.home q27) _ (fun i => house (q30 i)) (@Transfer.Prog.models_empty q29.stage) q67 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q25 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q26 q29) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q64 _ (fun i => Nat.cast (q25 (q29.run i))) q69 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _
        (NF.home q27 / q64) _ (fun i => house (q30 i) / Nat.cast (q25 (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q12 _ (fun i => Gal((q8 (q22.run (q29.run i))).K/ℚ)) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i =>
        q2 (q6.run (q22.run (q29.run i)))) q77 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q22) q29) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q22.run (q29.run i)))) q78
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q22) q29) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q54 _ A _ (fun i => q23 (q29.run i)) q79 (@Rep.reidx _ _ _ A q23 q24 q29) :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q11 q4 q4 q12 A) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (NF.total A) _ (fun i => commonPrice (q23 (q29.run i)))
        (@Transfer.Prog.models_empty q29.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q64 _ (fun i => Nat.cast (q25 (q29.run i))) q82 q71 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _
        (priceB z A) _ (fun i => commonPrice (q23 (q29.run i)) / Nat.cast (q25 (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q83) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ q85 _
        (@Transfer.Prog.models_push _ _ _ q68 _ q64 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q68 _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std _ ℝ _)) q71) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q68 _ q74 _ (fun i => 1 / Nat.cast (q25 (q29.run i))) q84 q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q88 _ (fun i => commonPrice (q23 (q29.run i)) / Nat.cast (q25 (q29.run i)) + 1 / Nat.cast (q25
        (q29.run i))) q73 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q87) :); have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q89 :); have q91 := (htB._proof_1 z q43 :); let q92 := (Transfer.Prog.read
        ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q10 Transfer.Prog.empty q11) q4) q43) q68 q91 :); have q93 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q92 q64 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ z.k _ (fun i => q8
        (q22.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q9 q22) q29) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q6.run (q22.run
        (q29.run i)))) q94 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q22) q29) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q28 _ q27 _ q30 q78 q31 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) q54 _ A _ (fun i => q23 (q29.run i)) q96 (Rep.reidx q24 q29) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKArrMat._proof_1 q11 q12 q4 q27 A) _ q97 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) _ q43 _ (fun i => q30 i • q23 (q29.run i)) q95 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q92 _
        (fun i => ⨆ i_1, rowHt ((q30 i • q23 (q29.run i)) i_1)) (@Transfer.Prog.models_empty q29.stage) (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q99) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q64 _ (fun i => Nat.cast
        (q25 (q29.run i))) q100 q71 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (htB z q43) _ (fun i => (⨆ i_1, rowHt ((q30 i • q23 (q29.run i)) i_1)) / Nat.cast (q25 (q29.run i)))
        (@Transfer.Prog.models_empty q29.stage) (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q101) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q88 _ (fun i => commonPrice (q23 (q29.run i)) / Nat.cast (q25
        (q29.run i)) + 1 / Nat.cast (q25 (q29.run i))) q102 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q87) :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q103 :); have q105 := (Transfer.tr_and (OkB z q43) _ _ _ q63
        (Transfer.tr_and _ _ _ _ q90 q104) :); have q106 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q66 :); (Transfer.tr_and _ _ _ _ q34 (Transfer.tr_and (NF.Whole q27) _ _ _ q106 q105) :) :);
        have q110 := (@Transfer.tr_ex q22.stage q28 (fun i => (q8 (q22.run i)).K) (fun b => b ≠ 0 ∧ NF.Whole b ∧ OkB z (b • A) ∧ NF.home b / q64 ≤ q88 ∧ htB z (b • A) ≤ q88) (fun i b => ¬b = 0 ∧ IsIntegral ℤ b ∧ (∀ (σ : Gal((q8
        (q22.run i)).K/ℚ)), Integral ((b • q23 i) σ)) ∧ house b / Nat.cast (q25 i) ≤ commonPrice (q23 i) / Nat.cast (q25 i) + 1 / Nat.cast (q25 i) ∧ (⨆ i_1, rowHt ((b • q23 i) i_1)) / Nat.cast (q25 i) ≤ commonPrice (q23 i) / Nat.cast
        (q25 i) + 1 / Nat.cast (q25 i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ q11 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q10 _ _ q8 q9 q22))) q109 :); have q113 := (fun
        (q111 : ShelfModel.Sample) => q0 _ (q7 (q22.run q111)) (q8 (q22.run q111)) (q23 q111) (q25 q111) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q110 q113) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q22.stage Type ℕ) q115 :) :); (Transfer.discharge _ _ (branch z) _ _ q21 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) StationField) q118 :) :);
        (Transfer.dischargeProof _ _ _ f _ q5 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :)
      exact Transfer.doneClose _ _ q123); clear A f; intro capture f capture A capture)
  let := f
  obtain ⟨b, hb⟩ := commonPrice_exists (lt_add_one (commonPrice A))
  refine ⟨b,(hb 1).ne,(hb 1).whole,fun i => (hb i).integral,?_,?_⟩
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (hb 1).house (by positivity)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (ciSup_le (fun i => (hb i).row)) (by positivity)

theorem clear (A) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ z.OK (b • A) ∧
      NF.home b / z.n ≤ z.price A + 1/z.n ∧
      z.ht (b • A) ≤ z.price A + 1/z.n := by
  have hv (b : z.k.K) : b • z.vert A = z.vert (b • A) := by (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (b : capture.K) (A : Matrix capture_1 capture_1 capture.K), (b • fun (x : Gal(capture.K/ℚ)) => A) = fun
                                                               (x : Gal(capture.K/ℚ)) => b • A from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := z.k
                                                                let q7 := z.L
                                                                let q18 := NF.Gal q4
                                                                have q19 := NF.instSMulElKArrMat._proof_1 q4 q18 q7 b (vert z A)
                                                                let q25 := NF.mat q4 q7 q7
                                                                have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q44 := (fun (q5 : ShelfModel.Sample → Type)
                                                                  (q6 : Rep q1 q7 q5) => have q42 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → (q2 (q8.run i)).K) (q10 : Rep q8.stage b q9) =>
                                                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
                                                                  (Rep.reidx q6 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :);
                                                                  have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q8.run i)) q12 (Rep.reidx q3 q8) :);
                                                                  have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q13 :); have q41 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Matrix
                                                                  (q5 (q8.run (q15.run i))) (q5 (q8.run (q15.run i))) (q2 (q8.run (q15.run i))).K) (q17 : Rep q15.stage A q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  StationField) (fixed StationField) _ q4 _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
                                                                  have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q18 _ (fun i => Gal((q2 (q8.run (q15.run i))).K/ℚ)) q20
                                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q8.run
                                                                  (q15.run i))) q21 (Rep.reidx (Rep.reidx q6 q8) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q4) _ b _ (fun i => q9 (q15.run i)) q22
                                                                  (Rep.reidx q10 q15) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q16
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15))
                                                                  (Rep.reidx (Rep.reidx q6 q8) q15)) q17) :); have q26 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K)
                                                                  (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (Arr q18 q25) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K)
                                                                  (NF.K q4) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4) q18) q7) b) (vert z A) (fun i =>
                                                                  ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i))⟩, Gal((q2 (q8.run (q15.run i))).K/ℚ)⟩, q5 (q8.run (q15.run i))⟩, q9 (q15.run i)⟩) (fun i x => q16 i) q23 q24 :);
                                                                  have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q8.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q6 q8) q15) :);
                                                                  have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q8.run (q15.run i))) q27 (Rep.reidx (Rep.reidx q6 q8) q15) :);
                                                                  have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q4) _ b _ (fun i => q9 (q15.run i)) q28 (Rep.reidx q10 q15) :); have q30 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q25 _ A _ q16 q29 q17 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q4 q7 q7 b A) _ q30 :);
                                                                  have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage)
                                                                  (Rep.reidx (Rep.reidx q3 q8) q15) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q5 (q8.run (q15.run i))) q32
                                                                  (Rep.reidx (Rep.reidx q6 q8) q15) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ (b • A) _ (fun i => q9
                                                                  (q15.run i) • q16 i) q33 q31 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (b • A)) _ q34 :); have q36 := (Transfer.tr_eq _ _ _ (vert z (b • A)) _ _
                                                                  (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q26) q35 :); have q39 := (fun (q37 : ShelfModel.Sample) => q0 (q2 (q8.run (q15.run q37))) (q5 (q8.run (q15.run q37))) (q9
                                                                  (q15.run q37)) (q16 q37) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q36 q39) :) :); (Transfer.discharge _ _ (mat z) _ _ q14 q41 :) :); (Transfer.discharge _ _
                                                                  (NF.K q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) q42 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q46 :)
                                                                exact Transfer.doneClose _ _ q48); clear A b; intro capture capture b A); rfl
  simpa only [hv, priceB_vert, okB_vert, htB_vert] using z.clearB (z.vert A)

theorem clear_scalar (x) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ NF.Whole (b*x) ∧
      NF.home b / z.n ≤ z.price (z.scalar x) + 1/z.n ∧
      NF.home (b*x) / z.n ≤ z.price (z.scalar x) + 1/z.n := by
  have h (b) : b • z.scalar x = z.scalar (b*x) := by rw [scalar_mul, scalar_mul_matrix]
  simpa only [h, ok_scalar_iff, ht_scalar_eq] using z.clear (z.scalar x)

theorem home_nonneg {k : NF} (x : k.K) : 0 ≤ NF.home x := by
  (suffices q0 : ∀ {k : StationField} (x : k.K), 0 ≤ house x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).K) (q6 : Rep q4.stage x q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (NF.K k) _ x _ q5 q8 q6 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.home._proof_1 k x) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.home x) _ (fun i => house (q5 i)) q7 q10 :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => @q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :);
        (Transfer.discharge _ _ (NF.K k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q18 :)
      exact Transfer.doneClose _ _ q20); clear k x; intro k x); exact house_nonneg _

end Params
end OAI.NumberTheory.RankCircuits.Square
