-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
open Classical
variable (z : Params)

theorem ok_zero : z.OK 0 := by (suffices q0 : ∀ (capture : StationField), ∀ (x3 : Type), @Integral capture.K x3 x3 _ 0 from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q6 := z.L
                                   have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                     (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 q6 q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ q6 _ q4 q7 q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (NF.instZeroElMat._proof_1 z.k q6 q6) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 _ _ _ _ q6 _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q6 _ q4
                                     (@Transfer.Prog.models_empty q1) q5) q5) q3) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat z.k q6 q6) _ 0 _ (fun i => 0) q9 q10 :);
                                     have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 q13) (q4 q13) :); (Transfer.doneBase q1 _ (Transfer.finish
                                     (OK z 0) _ q12 q14) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q18 :)
                                   exact Transfer.doneClose _ _ q20); intro capture capture); exact integral_zero
theorem ok_one : z.OK 1 := by (suffices q0 : ∀ (capture : StationField), ∀ (x3 : Type), @Integral capture.K x3 x3 _ 1 from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q6 := z.L
                                  have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                    (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 q6 q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ q6 _ q4 q7 q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (NF.instOneElMat._proof_1 z.k q6) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q6 _ q4 (@Transfer.Prog.models_empty q1) q5) q3) :);
                                    have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat z.k q6 q6) _ 1 _ (fun i => 1) q9 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q11 :);
                                    have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 q13) (q4 q13) :); (Transfer.doneBase q1 _ (Transfer.finish (OK z 1) _ q12 q14) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                    (Type 1) Type) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q18 :)
                                  exact Transfer.doneClose _ _ q20); intro capture capture); exact integral_one

theorem OK.add {z} {A B} (h : OK z A) (j : z.OK B) : z.OK (A+B) := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) {A : Matrix capture_1 capture_1 capture.K}, Integral A → ∀ {B : Matrix capture_1 capture_1 capture.K}, Integral B → Integral (A + B) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q8 := GermKit.U.standard Type
      let q9 := z.L
      let q20 := NF.mat q5 q9 q9
      have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q60 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q10 q7 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q12 :); have q59 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Matrix (q6 (q14.run i))
        (q6 (q14.run i)) (q2 (q14.run i)).K) (q16 : Rep q14.stage A q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q17 (Rep.reidx q7 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q18
        (Rep.reidx q7 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q20 _ A _ q15 q19 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q21 :); have q58 := (fun
        (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Integral (q15 (q23.run i))) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
        (Rep.reidx (Rep.reidx q7 q14) q23) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run i))) q25 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q3 q14) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :); have q57 := (fun
        (q29 : Reidx q23.stage) (q30 : (i : ShelfModel.Sample) → Matrix (q6 (q14.run (q23.run (q29.run i)))) (q6 (q14.run (q23.run (q29.run i)))) (q2 (q14.run (q23.run (q29.run i)))).K) (q31 : Rep q29.stage B q30) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run (q23.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q23) q29) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run (q29.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q23) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run (q29.run i)))) q33 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q23) q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q20 _ B _ q30 q34 q31 :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q35 :); have q56 := (fun (q37 : Reidx q29.stage) (q38 : ∀ (i : ShelfModel.Sample), Integral (q30 (q37.run i))) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q14) q23) q29) q37 :); have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q23) q29) q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run (q23.run
        (q29.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run (q29.run (q37.run i))))) q41 q39 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run (q29.run (q37.run i))))) q42 q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run
        (q29.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q23.run (q29.run (q37.run i))))) q44 q39 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run (q23.run (q29.run (q37.run i))))) q45 q40 :); have q47 := (Rep.reidx (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q15 q16 q23) q29) q37 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q20 _ A _ (fun i => q15 (q23.run (q29.run (q37.run i)))) q46 q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q20 _ B _ (fun i => q30 (q37.run i)) q48 (@Rep.reidx _ _ _ B q30 q31 q37) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instAddElMat._proof_1 q5 q9 q9 A B) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q20 _ (A + B) _ (fun i => q15 (q23.run (q29.run (q37.run i))) + q30 (q37.run i)) q43 q50 :);
        have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q51 :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ _ (q24 (q29.run (q37.run q53))) (q38 q53) :); (Transfer.doneBase q37.stage _ (Transfer.finish (OK z
        (A + B)) _ q52 q54) :) :); (Transfer.dischargeProof _ _ _ j _ q36 q56 :) :); (Transfer.discharge _ _ (mat z) _ _ q28 q57 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q58 :) :); (Transfer.discharge _ _ (mat z) _ _ q13 q59 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q62 :)
      exact Transfer.doneClose _ _ q64); clear A B h j; intro capture capture A h B j); exact h.add j

theorem OK.neg {z} {A} (h : OK z A) : z.OK (-A) := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) {A : Matrix capture_1 capture_1 capture.K}, Integral A → Integral (-A) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q7 := z.L
      let q18 := NF.mat q4 q7 q7
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q38 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 q8 q6 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q37 := (fun (q12 : Reidx q1)
        (q13 : (i : ShelfModel.Sample) → Matrix (q5 (q12.run i)) (q5 (q12.run i)) (q2 (q12.run i)).K) (q14 : Rep q12.stage A q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2
        (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) q15 (Rep.reidx q6 q12) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q18 _ A _ q13 q17 q14 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q19 :); have q36 := (fun (q21 : Reidx q12.stage) (q22 : ∀ (i : ShelfModel.Sample), Integral (q13
        (q21.run i))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q12.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q12) q21) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run (q21.run i))) q23 (Rep.reidx (Rep.reidx q6 q12) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run (q21.run i))) q24 (Rep.reidx (Rep.reidx q6 q12) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run
        (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q6 q12) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run (q21.run i))) q26
        (Rep.reidx (Rep.reidx q6 q12) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q12.run (q21.run i))) q27 (Rep.reidx (Rep.reidx q3 q12) q21) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q18 _ A _ (fun i => q13 (q21.run i)) q28 (Rep.reidx q14 q21) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instNegElMat._proof_1 q4 q7 q7 A) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q18 _ (-A) _ (fun i => -q13 (q21.run i)) q25 q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 _ _ (q22 q33) :); (Transfer.doneBase q21.stage _ (Transfer.finish (OK z (-A)) _ q32 q34) :) :); (Transfer.dischargeProof _ _ _ h _ q20 q36 :) :);
        (Transfer.discharge _ _ (mat z) _ _ q11 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q40 :)
      exact Transfer.doneClose _ _ q42); clear A h; intro capture capture A h); exact h.neg

theorem OK.mul {z} {A B} (h : OK z A) (j : z.OK B) : z.OK (A*B) := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x9 : StationField), ∀ {x10 : Matrix capture capture x9.K}, (Integral x10) → ∀ {x12 : Matrix capture capture x9.K}, (Integral x12) → ∀ (x14 : Finite capture), @Integral x9.K capture capture _
     (@HMul.hMul (Matrix capture capture x9.K) (Matrix capture capture x9.K) (Matrix capture capture x9.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x9.K (@Fintype.ofFinite capture
     (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x9⟩, capture⟩, x14⟩, x10⟩, x12⟩)) _ _) x10 x12) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q23 := NF.mat q12 q5 q5
      have q50 := @NF.instHMulElMatOfHFinite._proof_2 q12 q5 _ q5 (Settings.finite z.toSettings) A B
      have q59 := Settings.finite z.toSettings
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q75 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run i)) q13 (Rep.reidx q3 q7) :); have q73 := (fun
        (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q12 q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 q14 q10 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q72 := (fun (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run i))) (q2 (q7.run (q17.run i))) (q9 (q17.run i)).K) (q19 : Rep q17.stage A q18) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q10 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q3 q7) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) q21 (Rep.reidx
        (Rep.reidx q3 q7) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q23 _ A _ q18 q22 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q24 :); have q71 := (fun
        (q26 : Reidx q17.stage) (q27 : ∀ (i : ShelfModel.Sample), Integral (q18 (q26.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run i))))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q26) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run i)))) q28 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q17) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q10 q17) q26) :); have q31 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q30 :); have q70 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run (q26.run (q32.run i))))) (q2 (q7.run (q17.run (q26.run (q32.run i))))) (q9
        (q17.run (q26.run (q32.run i)))).K) (q34 : Rep q32.stage B q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q26) q32 :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q26) q32 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q26.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run (q32.run i))))) q37 q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run (q32.run i))))) q38 q35 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q23 _ B _ q33 q39 q34 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q40 :); have q69 := (fun (q42 : Reidx q32.stage)
        (q43 : ∀ (i : ShelfModel.Sample), Integral (q33 (q42.run i))) => have q44 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q35 q42))) :); have q67 := (fun (q45 : Reidx q42.stage) (q46 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i)))))))) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q26.run (q32.run (q42.run (q45.run i)))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q11 _ _ _
        (@Rep.reidx _ q11 _ _ _ q36 q42) q45) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) q47 (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ q35 q42) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) q48 (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ q35 q42) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage)
        (Rep.reidx (@Rep.reidx _ q4 _ _ _ q35 q42) q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) q51 (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ q35 q42) q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q26.run (q32.run (q42.run (q45.run i)))))) q52 (Rep.reidx (Rep.reidx q36 q42) q45) :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) q53 (Rep.reidx (@Rep.reidx _ q4 _ _ _ q35 q42) q45) :);
        have q55 := (@Transfer.Prog.models_assumeProof q45.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q5) q12) q5) (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))⟩, q2 (q7.run (q17.run
        (q26.run (q32.run (q42.run (q45.run i))))))⟩, q9 (q17.run (q26.run (q32.run (q42.run (q45.run i)))))⟩, q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))⟩) q46 q54 :); have q56 := (Rep.reidx (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q18 q19 q26) q32) q42) q45 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q23 _ A _ (fun i => q18 (q26.run (q32.run (q42.run
        (q45.run i))))) q55 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q23 _ B _ (fun i => q33 (q42.run (q45.run i))) q57 (@Rep.reidx _ _ _ B _
        (@Rep.reidx _ _ _ B q33 q34 q42) q45) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q23 _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q7.run (q17.run (q26.run (q32.run
        (q42.run (q45.run i))))))) (q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) (q9 (q17.run (q26.run (q32.run (q42.run (q45.run i)))))).K) (Matrix (q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) (q2
        (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) (q9 (q17.run (q26.run (q32.run (q42.run (q45.run i)))))).K) (Matrix (q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) (q2 (q7.run (q17.run (q26.run
        (q32.run (q42.run (q45.run i))))))) (q9 (q17.run (q26.run (q32.run (q42.run (q45.run i)))))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) (q2 (q7.run (q17.run
        (q26.run (q32.run (q42.run (q45.run i))))))) (q2 (q7.run (q17.run (q26.run (q32.run (q42.run (q45.run i))))))) ((q9 (q17.run (q26.run (q32.run (q42.run (q45.run i)))))).K) (Fintype.ofFinite (q2 (q7.run (q17.run (q26.run (q32.run
        (q42.run (q45.run i)))))))) _ _) (q18 (q26.run (q32.run (q42.run (q45.run i))))) (q33 (q42.run (q45.run i)))) q49 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q58) :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q60 :); have q65 := (fun (q62 : ShelfModel.Sample) => have q63 := (q8 (q17.run (q26.run (q32.run (q42.run (q45.run q62))))) :); (q0 _ q63 _ (q27 (q32.run (q42.run (q45.run q62)))) (q43 (q45.run q62))
        (q46 q62) :) :); (Transfer.doneBase q45.stage _ (Transfer.finish (OK z (A * B)) _ q61 q65) :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q44 q67 :) :); (Transfer.dischargeProof _ _ _ j _ q41 q69 :) :);
        (Transfer.discharge _ _ (mat z) _ _ q31 q70 :) :); (Transfer.dischargeProof _ _ _ h _ q25 q71 :) :); (Transfer.discharge _ _ (mat z) _ _ q16 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
        (Type 1) StationField) q73 :) :); (Transfer.dischargeProof _ _ _ l _ q6 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :)
      exact Transfer.doneClose _ _ q78); clear A B h j l; intro capture l capture A h B j capture)
  let := @Fintype.ofFinite _ l
  exact h.mul j

theorem ht_add (A B) :
    z.ht (A+B) ≤ max (z.ht A) (z.ht B) + 1/(z.n:ℝˢ) := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), Finite capture → ∀ (capture_1 : StationField) (A B : Matrix capture capture capture_1.K) (capture_2 : ℕ), rowHt (A + B) / Nat.cast capture_2 ≤ max (rowHt A / Nat.cast capture_2)
     (rowHt B / Nat.cast capture_2) + 1 / Nat.cast capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q29 : (Hy ℝ) := hnatCast z.n
      have q30 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht (A + B)) q29
      let q37 := NF.mat q12 q5 q5
      let q43 := fixed ℝ
      let q49 := max (ht z A) (ht z B)
      let q50 := 1 / q29
      have q51 := @instMaxHy._proof_1 ℝ Real.instMax (ht z A) (ht z B)
      have q52 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht A) q29
      have q57 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht B) q29
      have q63 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q29
      have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q79 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run i)) q13 (Rep.reidx q3 q7) :); have q77 := (fun
        (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q12 q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 q14 q10 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q76 := (fun (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run i))) (q2 (q7.run (q17.run i))) (q9 (q17.run i)).K) (q19 : Rep q17.stage A q18) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q7) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q3 q7) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run i)) q21 (Rep.reidx q10 q17) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q22 :); have q75 := (fun (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q17.run (q24.run i)))) (q2 (q7.run (q17.run
        (q24.run i)))) (q9 (q17.run (q24.run i))).K) (q26 : Rep q24.stage B q25) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage)
        (Rep.reidx (Rep.reidx q10 q17) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q24.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q24) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q24.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q17.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q24) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i =>
        q2 (q7.run (q17.run (q24.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q24) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q17.run (q24.run i))) q35 (Rep.reidx
        (Rep.reidx q10 q17) q24) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q37 _ A _ (fun i => q18 (q24.run i)) q36 (Rep.reidx q19 q24) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q37 _ B _ q25 q38 q26 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElMat._proof_1 q12 q5 q5 A B) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q37 _ (A + B) _ (fun i => q18 (q24.run i) + q25 i) q33 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q12 q5 q5 (A + B)) _ q41 :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q43 _ (NF.ht (A + B)) _ (fun i => rowHt (q18 (q24.run i) + q25 i)) (@Transfer.Prog.models_empty q24.stage) q42 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q12 q5 q5 A) _
        (@Transfer.Prog.models_push _ _ _ q37 _ A _ _ q33 (Rep.reidx q19 q24)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (NF.ht A) _ (fun i => rowHt (q18 (q24.run i))) (@Transfer.Prog.models_empty q24.stage) q53 :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q12 q5 q5 B) _ (@Transfer.Prog.models_push _ _ _ q37 _ B _ q25 q33 q26) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (NF.ht B) _ (fun i => rowHt
        (q25 i)) (@Transfer.Prog.models_empty q24.stage) q58 :); have q73 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q24.stage z.n q27) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q27
        (@Transfer.Prog.models_empty q24.stage) q28 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ q29 _ (fun i => Nat.cast
        (q27 i)) q44 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (ht z (A + B)) _ (fun i => rowHt (q18 (q24.run i) + q25 i) / Nat.cast (q27 i)) (@Transfer.Prog.models_empty q24.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q47) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ q29 _ (fun i => Nat.cast (q27 i)) q54 q46 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (ht z A) _
        (fun i => rowHt (q18 (q24.run i)) / Nat.cast (q27 i)) (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q55) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ q29 _ (fun i => Nat.cast
        (q27 i)) q59 q46 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (ht z B) _ (fun i => rowHt (q25 i) / Nat.cast (q27 i)) q56 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q60) :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q43 _ q49 _ (fun i => max (rowHt (q18 (q24.run i)) / Nat.cast (q27 i)) (rowHt (q25 i) / Nat.cast (q27 i))) (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q61) :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ q63 _ (@Transfer.Prog.models_push _ _ _ q43 _ q29 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q43 _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std _ ℝ _)) q46) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ q50 _ (fun i => 1 / Nat.cast (q27 i)) q62 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q49 q50) _ q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q43 _ (q49 + q50) _ (fun i => max (rowHt (q18 (q24.run i)) / Nat.cast (q27 i)) (rowHt (q25 i) / Nat.cast (q27 i)) + 1 / Nat.cast (q27 i)) q48 q66 :);
        have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => q0 _ (q8 (q17.run (q24.run q69))) (q9 (q17.run (q24.run q69))) (q18 (q24.run q69)) (q25 q69) (q27 q69) :);
        (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q68 q71) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℕ) q73 :) :); (Transfer.discharge _ _ (mat z) _ _ q23 q75 :) :); (Transfer.discharge _ _
        (mat z) _ _ q16 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q77 :) :); (Transfer.dischargeProof _ _ _ l _ q6 q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :)
      exact Transfer.doneClose _ _ q82); clear A B l; intro capture l capture A B capture)
  rw [max_div_div_right (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right (rowHt_add ..) (by positivity)

theorem ht_mul (A B) :
    z.ht (A*B) ≤ z.ht A + z.ht B := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ (x8 : Finite capture), ∀ (x9 : Matrix capture capture x7.K), ∀ (x10 : Matrix capture capture x7.K), ∀ (x11 : ℕ), @LE.le ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _
     (@rowHt x7.K capture capture _ (@HMul.hMul (Matrix capture capture x7.K) (Matrix capture capture x7.K) (Matrix capture capture x7.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x7.K (@Fintype.ofFinite capture
     (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x7⟩, capture⟩, x8⟩, x9⟩, x10⟩)) _ _) x9 x10)) (Nat.cast x11)) (rowHt x9 / Nat.cast x11 + rowHt x10 / Nat.cast x11) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.toSettings
      let q6 := q5.L
      let q12 := fixed StationField
      let q13 := z.k
      let q33 := NF.mat q13 q6 q6
      have q34 := Settings.finite q5
      let q35 : (Hy ℝ) := hnatCast q5.n
      have q36 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht (A * B)) q35
      have q42 := @NF.instHMulElMatOfHFinite._proof_2 q13 q6 _ q6 q34 A B
      let q54 := fixed ℝ
      have q60 := @instAddHy._proof_1 ℝ Real.instAdd (ht z A) (ht z B)
      have q61 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht A) q35
      have q66 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht B) q35
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q6 q2) => have q7 := (Transfer.tr_fact (IsHFinite q6) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q6 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q85 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run i))) => have q14 := (Transfer.tr_fact (IsHFinite q6) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q8))) :); have q83 := (fun (q10 : ShelfModel.Sample → StationField)
        (q11 : Rep q8.stage q13 q10) => have q81 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q15.run i)))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run
        (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run i))) q17 (Rep.reidx
        (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ q13 _ (fun i => q10 (q15.run i)) q18 (Rep.reidx q11 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q80 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run (q21.run i)))) (q2 (q8.run (q15.run (q21.run i)))) (q10 (q15.run (q21.run i))).K)
        (q23 : Rep q21.stage A q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run (q21.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q21) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ q13 _ (fun i => q10 (q15.run (q21.run i))) q25 (Rep.reidx (Rep.reidx q11 q15) q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q26 :); have q79 := (fun (q28 : Reidx q21.stage) (q29 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run
        (q21.run (q28.run i)))).K) (q30 : Rep q28.stage B q29) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q21) q28 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q15) q21) q28 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ q13 _ (fun i => q10 (q15.run (q21.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run (q21.run (q28.run i))))) q39 q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run (q21.run (q28.run i))))) q40 q37 :);
        have q44 := (fun (q43 : ShelfModel.Sample) => q16 (q21.run (q28.run q43)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run (q21.run (q28.run i)))))
        (@Transfer.Prog.models_empty q28.stage) q37 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run (q21.run (q28.run i))))) q45 q37 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q12 _ q13 _ (fun i => q10 (q15.run (q21.run (q28.run i)))) q46 q38 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run (q21.run (q28.run i))))) q47 q37 :);
        have q49 := (@Transfer.Prog.models_assumeProof q28.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) q6) q13) q6) q34 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run (q21.run (q28.run i))))⟩, q2 (q8.run (q15.run (q21.run (q28.run i))))⟩, q10 (q15.run (q21.run
        (q28.run i)))⟩, q2 (q8.run (q15.run (q21.run (q28.run i))))⟩) q44 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q33 _ A _ (fun i => q22 (q28.run i)) q49
        (@Rep.reidx _ _ _ A q22 q23 q28) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q33 _ B _ q29 q50 q30 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q33 _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run (q21.run (q28.run i)))).K)
        (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run (q21.run (q28.run i)))).K) (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run
        (q28.run i))))) (q10 (q15.run (q21.run (q28.run i)))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run
        (q28.run i))))) ((q10 (q15.run (q21.run (q28.run i)))).K) (Fintype.ofFinite (q2 (q8.run (q15.run (q21.run (q28.run i)))))) _ _) (q22 (q28.run i)) (q29 i)) q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q51) :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q13 q6 q6 (A * B)) _ q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (NF.ht (A * B)) _ (fun (i : ShelfModel.Sample) => @rowHt ((q10 (q15.run (q21.run
        (q28.run i)))).K) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) _ (@HMul.hMul (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10
        (q15.run (q21.run (q28.run i)))).K) (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run (q21.run (q28.run i)))).K) (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i)))))
        (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run (q21.run (q28.run i)))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2
        (q8.run (q15.run (q21.run (q28.run i))))) ((q10 (q15.run (q21.run (q28.run i)))).K) (Fintype.ofFinite (q2 (q8.run (q15.run (q21.run (q28.run i)))))) _ _) (q22 (q28.run i)) (q29 i))) (@Transfer.Prog.models_empty q28.stage) q53 :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q13 q6 q6 A) _ (@Transfer.Prog.models_push _ _ _ q33 _ A _ _ q41 (@Rep.reidx _ _ _ A q22 q23 q28)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _
        (NF.ht A) _ (fun i => rowHt (q22 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q62 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q13 q6 q6 B) _
        (@Transfer.Prog.models_push _ _ _ q33 _ B _ q29 q41 q30) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (NF.ht B) _ (fun i => rowHt (q29 i)) (@Transfer.Prog.models_empty q28.stage) q67 :); have q77 := (fun
        (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28.stage q5.n q31) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5.n _ q31 (@Transfer.Prog.models_empty q28.stage) q32 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5.n) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q35 _ (fun i => Nat.cast (q31 i)) q55 q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (ht z (A * B)) _ (fun (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _ (@rowHt ((q10 (q15.run (q21.run (q28.run i)))).K) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2
        (q8.run (q15.run (q21.run (q28.run i))))) _ (@HMul.hMul (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run (q21.run (q28.run i)))).K) (Matrix (q2 (q8.run (q15.run
        (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run (q21.run (q28.run i)))).K) (Matrix (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q10 (q15.run
        (q21.run (q28.run i)))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) (q2 (q8.run (q15.run (q21.run (q28.run i))))) ((q10 (q15.run
        (q21.run (q28.run i)))).K) (Fintype.ofFinite (q2 (q8.run (q15.run (q21.run (q28.run i)))))) _ _) (q22 (q28.run i)) (q29 i))) (Nat.cast (q31 i))) (@Transfer.Prog.models_empty q28.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q35 _ (fun i => Nat.cast (q31 i)) q63 q57 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (ht z A) _
        (fun i => rowHt (q22 (q28.run i)) / Nat.cast (q31 i)) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q35 _ (fun i => Nat.cast
        (q31 i)) q68 q57 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (ht z B) _ (fun i => rowHt (q29 i) / Nat.cast (q31 i)) q65 (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q69) :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q54 _ (ht z A + ht z B) _ (fun i => rowHt (q22 (q28.run i)) / Nat.cast (q31 i) + rowHt (q29 i) / Nat.cast (q31 i)) q59 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q70) :); have q72 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => q0 _ (q9 (q15.run (q21.run (q28.run q73)))) (q10 (q15.run (q21.run (q28.run q73)))) (q16 (q21.run (q28.run q73))) (q22 (q28.run q73)) (q29 q73) (q31 q73) :);
        (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℕ) q77 :) :); (Transfer.discharge _ _ (mat z) _ _ q27 q79 :) :); (Transfer.discharge _ _
        (mat z) _ _ q20 q80 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite q5)) _ q14 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) StationField) q83 :) :);
        (Transfer.dischargeProof _ _ _ l _ q7 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
      exact Transfer.doneClose _ _ q88); clear A B l; intro capture l capture capture A B capture)
  rw [← add_div]
  let := @Fintype.ofFinite _ l
  exact div_le_div_of_nonneg_right (rowHt_mul ..) (by positivity)

@[simp] theorem ht_neg (A) : z.ht (-A) = z.ht A := by
  have l := z.finite; (suffices q0 : ∀ (capture : Type), Finite capture → ∀ (capture_1 : StationField) (A : Matrix capture capture capture_1.K) (capture_2 : ℕ), rowHt (-A) / Nat.cast capture_2 = rowHt A / Nat.cast capture_2 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q4 := z.L
                          let q10 := z.k
                          let q20 : (Hy ℝ) := hnatCast z.n
                          have q21 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht (-A)) q20
                          let q25 := NF.mat q10 q4 q4
                          have q37 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht A) q20
                          have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q51 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) =>
                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                            have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) q11 (Rep.reidx q3 q6) :); have q49 := (fun (q8 : ShelfModel.Sample → StationField)
                            (q9 : Rep q6.stage q10 q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q13 :); have q48 := (fun (q15 : Reidx q6.stage) (q16 : (i : ShelfModel.Sample) → Matrix (q2 (q6.run (q15.run i))) (q2 (q6.run (q15.run i))) (q8 (q15.run i)).K)
                            (q17 : Rep q15.stage A q16) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => q8 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                            (Rep.reidx q9 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q15.run i))) q22 (Rep.reidx (Rep.reidx q3 q6) q15) :);
                            have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q15.run i))) q23 (Rep.reidx (Rep.reidx q3 q6) q15) :); have q26 := (Transfer.Prog.models_push _
                            (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q6) q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                            Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q15.run i))) q26 (Rep.reidx (Rep.reidx q3 q6) q15) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _
                            (fun i => q8 (q15.run i)) q27 (Rep.reidx q9 q15) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q25 _ A _ q16 q28 q17 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                            (NF.instNegElMat._proof_1 q10 q4 q4 A) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q25 _ (-A) _ (fun i => -q16 i) q24 q30 :);
                            have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q10 q4 q4 (-A)) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht (-A)) _ (fun i => rowHt (-q16 i))
                            (@Transfer.Prog.models_empty q15.stage) q32 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q10 q4 q4 A) _ (@Transfer.Prog.models_push _ _ _ q25 _ A _ q16 q24 q17) :);
                            have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht A) _ (fun i => rowHt (q16 i)) (@Transfer.Prog.models_empty q15.stage) q38 :); have q46 := (fun (q18 : ShelfModel.Sample → ℕ)
                            (q19 : Rep q15.stage z.n q18) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q18 (@Transfer.Prog.models_empty q15.stage) q19 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ (fun i => Nat.cast (q18 i)) q33 q35 :); have q40 := (Transfer.Prog.models_push _
                            (fun ρ => ℝ) (fixed ℝ) _ q20 _ (fun i => Nat.cast (q18 i)) q39 q35 :); have q41 := (Transfer.tr_eq _ _ (ht z (-A)) (ht z A) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q36)
                            (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q40) :); have q44 := (fun (q42 : ShelfModel.Sample) => q0 _ (q7 (q15.run q42)) (q8 (q15.run q42)) (q16 q42) (q18 q42) :); (Transfer.doneBase q15.stage _
                            (Transfer.finish _ _ q41 q44) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q46 :) :); (Transfer.discharge _ _ (mat z) _ _ q14 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
                            (@Transfer.tr_std q6.stage (Type 1) StationField) q49 :) :); (Transfer.dischargeProof _ _ _ l _ q5 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
                          exact Transfer.doneClose _ _ q54); clear A l; intro capture l capture A capture); rw [rowHt_neg]

theorem priceB_add (A B : z.branch) :
    z.priceB (A+B) ≤ z.priceB A + z.priceB B + 1/(z.n:ℝˢ) := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), Finite capture → ∀ (capture_1 : StationField) (A B : Gal(capture_1.K/ℚ) → Matrix capture capture capture_1.K) (capture_2 : ℕ), commonPrice
     (A + B) / Nat.cast capture_2 ≤ commonPrice A / Nat.cast capture_2 + commonPrice B / Nat.cast capture_2 + 1 / Nat.cast capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q13 := NF.Gal q12
      let q38 : (Hy ℝ) := hnatCast z.n
      have q39 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total (A + B)) q38
      let q47 := Arr q13 (NF.mat q12 q5 q5)
      let q53 := fixed ℝ
      let q59 := priceB z A + priceB z B
      let q60 := 1 / q38
      have q61 := @instAddHy._proof_1 ℝ Real.instAdd (priceB z A) (priceB z B)
      have q62 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total A) q38
      have q67 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total B) q38
      have q73 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q38
      have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q89 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run i)) q17 (Rep.reidx q3 q7) :); have q87 := (fun
        (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q12 q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q9 i).K/ℚ)) (@Transfer.Prog.models_empty q7.stage) q15 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 q18 q10 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q7.run i)) (q2 (q7.run i)) (q9 i).K) q16 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q86 := (fun (q23 : Reidx q7.stage)
        (q24 : (i : ShelfModel.Sample) → Gal((q9 (q23.run i)).K/ℚ) → Matrix (q2 (q7.run (q23.run i))) (q2 (q7.run (q23.run i))) (q9 (q23.run i)).K) (q25 : Rep q23.stage A q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q13 _ (fun i => Gal((q9 (q23.run i)).K/ℚ)) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ q12 _ _ (@Transfer.Prog.models_empty q23.stage)
        (@Rep.reidx _ q11 _ _ q9 q10 q23))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q7) q23) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q3 q7) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i =>
        q9 (q23.run i)) q28 (Rep.reidx q10 q23) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2
        (q7.run (q23.run i))) (q2 (q7.run (q23.run i))) (q9 (q23.run i)).K) q26 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q85 := (fun (q33 : Reidx q23.stage)
        (q34 : (i : ShelfModel.Sample) → Gal((q9 (q23.run (q33.run i))).K/ℚ) → Matrix (q2 (q7.run (q23.run (q33.run i)))) (q2 (q7.run (q23.run (q33.run i)))) (q9 (q23.run (q33.run i))).K) (q35 : Rep q33.stage B q34) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q23.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q10 q23) q33) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q9 (q23.run (q33.run i))).K/ℚ)) q40 (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run (q33.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q23) q33) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run
        (q33.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q23) q33) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Gal((q9 (q23.run (q33.run i))).K/ℚ)) (@Transfer.Prog.models_empty q33.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run (q33.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q23) q33) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q23.run (q33.run i))) q45 (Rep.reidx (Rep.reidx q10 q23) q33) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q47 _ A _ (fun i => q24 (q33.run i)) q46 (@Rep.reidx _ _ _ A q24 q25 q33) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q47 _ B _ q34 q48 q35 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElArrMat._proof_1 q12 q13 q5 A B) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q47 _ (A + B) _ (fun i => q24 (q33.run i) + q34 i) q43 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q12 q5 q5 q13 (A + B)) _ q51 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ (NF.total (A + B)) _ (fun i => commonPrice (q24 (q33.run i) + q34 i)) (@Transfer.Prog.models_empty q33.stage) q52 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.total._proof_1 q12 q5 q5 q13 A) _ (@Transfer.Prog.models_push _ _ _ q47 _ A _ _ q43 (@Rep.reidx _ _ _ A q24 q25 q33)) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ (NF.total A) _ (fun i => commonPrice (q24
        (q33.run i))) (@Transfer.Prog.models_empty q33.stage) q63 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q12 q5 q5 q13 B) _ (@Transfer.Prog.models_push _ _ _ q47 _ B _ q34 q43 q35) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ (NF.total B) _ (fun i => commonPrice (q34 i)) (@Transfer.Prog.models_empty q33.stage) q68 :); have q83 := (fun (q36 : ShelfModel.Sample → ℕ)
        (q37 : Rep q33.stage z.n q36) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q36 (@Transfer.Prog.models_empty q33.stage) q37 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ q38 _ (fun i => Nat.cast (q36 i)) q54 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ (priceB z
        (A + B)) _ (fun i => commonPrice (q24 (q33.run i) + q34 i) / Nat.cast (q36 i)) (@Transfer.Prog.models_empty q33.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q53 _ q38 _ (fun i => Nat.cast (q36 i)) q64 q56 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ (priceB z A) _ (fun i => commonPrice (q24 (q33.run i)) / Nat.cast (q36 i)) (@Transfer.Prog.models_empty q33.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ q38 _ (fun i => Nat.cast (q36 i)) q69 q56 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ (priceB z B) _
        (fun i => commonPrice (q34 i) / Nat.cast (q36 i)) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q70) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _ q59 _ (fun i => commonPrice (q24 (q33.run i)) / Nat.cast
        (q36 i) + commonPrice (q34 i) / Nat.cast (q36 i)) (@Transfer.Prog.models_empty q33.stage) (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q71) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ q73 _
        (@Transfer.Prog.models_push _ _ _ q53 _ q38 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q53 _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std _ ℝ _)) q56) :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q53 _ q60 _ (fun i => 1 / Nat.cast (q36 i)) q72 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q59 q60) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q53 _
        (q59 + q60) _ (fun i => commonPrice (q24 (q33.run i)) / Nat.cast (q36 i) + commonPrice (q34 i) / Nat.cast (q36 i) + 1 / Nat.cast (q36 i)) q58 q76 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q77 :);
        have q81 := (fun (q79 : ShelfModel.Sample) => q0 _ (q8 (q23.run (q33.run q79))) (q9 (q23.run (q33.run q79))) (q24 (q33.run q79)) (q34 q79) (q36 q79) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q78 q81) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33.stage Type ℕ) q83 :) :); (Transfer.discharge _ _ (branch z) _ _ q32 q85 :) :); (Transfer.discharge _ _ (branch z) _ _ q22 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage (Type 1) StationField) q87 :) :); (Transfer.dischargeProof _ _ _ l _ q6 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q90 :)
      exact Transfer.doneClose _ _ q92); clear A B l; intro capture l capture A B capture)
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (commonPrice_add A B) (by positivity)

theorem priceB_mul (A B : z.branch) :
    z.priceB (A*B) ≤ z.priceB A + z.priceB B := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x7 : StationField), ∀ (x8 : Finite capture), ∀ (x9 : (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K), ∀ (x10 : (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K), ∀ (x11 : ℕ), @LE.le ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@commonPrice x7.K (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _
     (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) capture capture _ (@HMul.hMul ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1
     ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@instHMul ((@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) → Matrix capture capture x7.K) (@Pi.instMul (@AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) (fun a => Matrix capture capture x7.K) (fun (i : @AlgEquiv ℚ x7.K x7.K _ _ _ (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid capture x7.K (@Fintype.ofFinite capture (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
     (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ x7.K x7.K _ _ _
     (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)) (@DivisionRing.toRatAlgebra x7.K _ (NF.Gal._proof_1 ⟨PUnit.unit, x7⟩)))) capture) x7) x8) x9) x10))) _ _))) x9 x10)) (Nat.cast x11))
     (commonPrice x9 / Nat.cast x11 + commonPrice x10 / Nat.cast x11) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.toSettings
      let q6 := q5.L
      let q12 := fixed StationField
      let q13 := z.k
      let q17 := NF.Gal q13
      let q18 := fun (ρ : PUnit.{1}) => StationField
      let q22 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField
      have q40 := Settings.finite q5
      let q41 : (Hy ℝ) := hnatCast q5.n
      have q42 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total (A * B)) q41
      have q50 := @NF.instMulElArrMatOfHFinite._proof_2 q13 q17 _ q40 A B
      let q55 := fun (ρ : { ρ : Sigma q22 // Finite ρ.1.2 }) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K
      let q56 := Arr q17 (NF.mat q13 q6 q6)
      let q68 := fixed ℝ
      have q74 := @instAddHy._proof_1 ℝ Real.instAdd (priceB z A) (priceB z B)
      have q75 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total A) q41
      have q80 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total B) q41
      have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q6 q2) => have q7 := (Transfer.tr_fact (IsHFinite q6) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q6 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q103 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run i))) => have q14 := (Transfer.tr_fact (IsHFinite q6) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q8))) :); have q101 := (fun (q10 : ShelfModel.Sample → StationField)
        (q11 : Rep q8.stage q13 q10) => have q99 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q15.run i)))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gal((q10
        (q15.run i)).K/ℚ)) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ q13 _ _ (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx _ q12 _ _ q10 q11 q15))) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q8.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q3 q8) q15) :); have q23 := (Transfer.Prog.models_push _ q22 q12 _ q13 _ (fun i => q10 (q15.run i)) q21
        (Rep.reidx q11 q15) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q8.run (q15.run i)))
        (q2 (q8.run (q15.run i))) (q10 (q15.run i)).K) q19 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q98 := (fun (q27 : Reidx q15.stage) (q28 : (i : ShelfModel.Sample) → Gal((q10 (q15.run
        (q27.run i))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run i)))) (q2 (q8.run (q15.run (q27.run i)))) (q10 (q15.run (q27.run i))).K) (q29 : Rep q27.stage A q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _
        (fun i => Gal((q10 (q15.run (q27.run i))).K/ℚ)) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q18 q12 _ q13 _ _ (@Transfer.Prog.models_empty q27.stage)
        (@Rep.reidx _ q12 _ _ _ (Rep.reidx q11 q15) q27))) :); have q31 := (Transfer.Prog.models_push _ q22 q12 _ q13 _ (fun i => q10 (q15.run (q27.run i))) (@Transfer.Prog.models_push _ _ _ q4 _ q6 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q8) q15) q27)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q8) q15) q27)) (Rep.reidx (Rep.reidx q11 q15) q27) :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q8.run (q15.run (q27.run i)))) (q2 (q8.run
        (q15.run (q27.run i)))) (q10 (q15.run (q27.run i))).K) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q96 := (fun (q93 : Reidx q27.stage) (q94 : ShelfModel.Sample) =>
        have q95 := (StationField.nf (q10 (q15.run (q27.run (q93.run q94)))) :); (@NumberField.to_charZero _ _ q95 :) :);
        have q97 : (∀ (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run
          (q27.run (q35.run i)))).K), Rep q35.stage B q36 → Transfer.Need q35.stage (Transfer.charge ShelfModel.Stage.first (std ℕ) q5.n) (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push
          ((_ : Unit) × ℝ) (fun ρ => ℝ) q68 (Transfer.Prog.push Unit (fun ρ => ℝ) q68 Transfer.Prog.empty (priceB z (A * B))) (priceB z A + priceB z B)))) := (fun (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → Gal((q10 (q15.run
        (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (q37 : Rep q35.stage B q36) => have q43 := (Rep.reidx
        (Rep.reidx (Rep.reidx q11 q15) q27) q35 :); have q44 := (Transfer.Prog.models_push _ q18 q12 _ q13 _ (fun i => q10 (q15.run (q27.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ)) q44 (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q27) q35 :); let q47 := (fun i => q2 (q8.run (q15.run (q27.run (q35.run i)))) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ q47 q45 q46 :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q6 _ q47 q48 q46 :); have q52 := (fun (q51 : ShelfModel.Sample) => q16 (q27.run (q35.run q51)) :); have q53 := (Transfer.Prog.models_push _ q22 q12 _ q13 _ (fun i => q10 (q15.run (q27.run (q35.run i))))
        (@Transfer.Prog.models_push _ _ _ q4 _ q6 _ q47 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q17 _ _ (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q44)) q46) q43 :);
        have q54 := (@Transfer.Prog.models_assumeProof q35.stage (Sigma q22) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q22 q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) q6) q13) q40 (fun i => ⟨⟨⟨PUnit.unit, Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ)⟩, q2 (q8.run (q15.run (q27.run (q35.run i))))⟩, q10 (q15.run (q27.run
        (q35.run i)))⟩) q52 q53 :); have q57 := (Transfer.Prog.models_push _ q55 q56 _ A _ (fun i => q28 (q35.run i)) q54 (@Rep.reidx _ _ _ A q28 q29 q35) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q56 _ B _ q36 q57 q37 :); have q61 := (fun (q59 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, q10 (q15.run (q27.run (q35.run q59)))⟩) :); have q65 := (fun
        (q62 : ShelfModel.Sample) => have q63 := (NF.Gal._proof_1 (⟨PUnit.unit, q10 (q15.run (q27.run (q35.run q62)))⟩) :); (NF.instMulElArrMatOfHFinite._proof_1 (⟨⟨⟨⟨⟨⟨PUnit.unit, Gal((q10 (q15.run (q27.run (q35.run q62)))).K/ℚ)⟩, q2
        (q8.run (q15.run (q27.run (q35.run q62))))⟩, q10 (q15.run (q27.run (q35.run q62)))⟩, q16 (q27.run (q35.run q62))⟩, q28 (q35.run q62)⟩, q36 q62⟩) :) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q56 _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run
        (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run
        (q35.run i)))).K) (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (@instHMul (Gal((q10
        (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (@Pi.instMul (Gal((q10 (q15.run (q27.run
        (q35.run i)))).K/ℚ)) (fun a => Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (fun (x64 : Gal((q10 (q15.run (q27.run
        (q35.run i)))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q8.run (q15.run (q27.run (q35.run i))))) ((q10 (q15.run (q27.run (q35.run i)))).K) (Fintype.ofFinite (q2 (q8.run (q15.run (q27.run (q35.run i)))))) _ _))) (q28
        (q35.run i)) (q36 i)) q49 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q58) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q13 q6 q6 q17 (A * B)) _ q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q68 _ (NF.total (A * B)) _ (fun (i : ShelfModel.Sample) => @commonPrice ((q10 (q15.run (q27.run (q35.run i)))).K) (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ)) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run
        (q27.run (q35.run i))))) _ (@HMul.hMul (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K)
        (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (Gal((q10 (q15.run (q27.run
        (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (@instHMul (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix
        (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (@Pi.instMul (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ)) (fun a => Matrix (q2 (q8.run (q15.run
        (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (fun (x67 : Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q8.run
        (q15.run (q27.run (q35.run i))))) ((q10 (q15.run (q27.run (q35.run i)))).K) (Fintype.ofFinite (q2 (q8.run (q15.run (q27.run (q35.run i)))))) _ _))) (q28 (q35.run i)) (q36 i))) (@Transfer.Prog.models_empty q35.stage) q67 :);
        have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q13 q6 q6 q17 A) _ (@Transfer.Prog.models_push _ _ _ q56 _ A _ _ q49 (@Rep.reidx _ _ _ A q28 q29 q35)) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _
        (NF.total A) _ (fun i => commonPrice (q28 (q35.run i))) (@Transfer.Prog.models_empty q35.stage) q76 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q13 q6 q6 q17 B) _
        (@Transfer.Prog.models_push _ _ _ q56 _ B _ q36 q49 q37) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (NF.total B) _ (fun i => commonPrice (q36 i)) (@Transfer.Prog.models_empty q35.stage) q81 :); have q91 := (fun
        (q38 : ShelfModel.Sample → ℕ) (q39 : Rep q35.stage q5.n q38) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5.n _ q38 (@Transfer.Prog.models_empty q35.stage) q39 :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5.n) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q41 _ (fun i => Nat.cast (q38 i)) q69 q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (priceB z (A * B)) _ (fun (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _ (@commonPrice ((q10 (q15.run (q27.run (q35.run i)))).K) (Gal((q10 (q15.run (q27.run
        (q35.run i)))).K/ℚ)) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) _ (@HMul.hMul (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i)))))
        (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run
        (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run
        (q35.run i)))).K) (@instHMul (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ) → Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (@Pi.instMul
        (Gal((q10 (q15.run (q27.run (q35.run i)))).K/ℚ)) (fun a => Matrix (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q2 (q8.run (q15.run (q27.run (q35.run i))))) (q10 (q15.run (q27.run (q35.run i)))).K) (fun (x73 : Gal((q10 (q15.run
        (q27.run (q35.run i)))).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q8.run (q15.run (q27.run (q35.run i))))) ((q10 (q15.run (q27.run (q35.run i)))).K) (Fintype.ofFinite (q2 (q8.run (q15.run (q27.run (q35.run i)))))) _ _)))
        (q28 (q35.run i)) (q36 i))) (Nat.cast (q38 i))) (@Transfer.Prog.models_empty q35.stage) (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q72) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q41 _ (fun i => Nat.cast
        (q38 i)) q77 q71 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (priceB z A) _ (fun i => commonPrice (q28 (q35.run i)) / Nat.cast (q38 i)) (@Transfer.Prog.models_empty q35.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q78) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ q41 _ (fun i => Nat.cast (q38 i)) q82 q71 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (priceB z B) _
        (fun i => commonPrice (q36 i) / Nat.cast (q38 i)) q79 (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q83) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q68 _ (priceB z A + priceB z B) _ (fun i => commonPrice (q28
        (q35.run i)) / Nat.cast (q38 i) + commonPrice (q36 i) / Nat.cast (q38 i)) q73 (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q84) :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q85 :); have q89 := (fun
        (q87 : ShelfModel.Sample) => q0 _ (q9 (q15.run (q27.run (q35.run q87)))) (q10 (q15.run (q27.run (q35.run q87)))) (q16 (q27.run (q35.run q87))) (q28 (q35.run q87)) (q36 q87) (q38 q87) :); (Transfer.doneBase q35.stage _
        (Transfer.finish _ _ q86 q89) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage Type ℕ) q91 :) :); (Transfer.discharge _ _ (branch z) _ _ q34 q97 :) :); (Transfer.discharge _ _ (branch z) _ _ q26 q98 :) :);
        (Transfer.dischargeProof _ _ _ (id (Settings.finite q5)) _ q14 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) StationField) q101 :) :); (Transfer.dischargeProof _ _ _ l _ q7 q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q104 :)
      exact Transfer.doneClose _ _ q106); clear A B l; intro capture l capture capture A B capture)
  rw [← add_div]
  let := @Fintype.ofFinite _ l
  exact div_le_div_of_nonneg_right (commonPrice_mul A B) (by positivity)

@[simp] theorem priceB_neg (A : z.branch) :
    z.priceB (-A) = z.priceB A := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), Finite capture → ∀ (capture_1 : StationField) (A : Gal(capture_1.K/ℚ) → Matrix capture capture capture_1.K) (capture_2 : ℕ), commonPrice
     (-A) / Nat.cast capture_2 = commonPrice A / Nat.cast capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := z.L
      let q11 := fixed StationField
      let q12 := z.k
      let q15 := NF.Gal q12
      let q28 : (Hy ℝ) := hnatCast z.n
      have q29 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total (-A)) q28
      let q37 := Arr q15 (NF.mat q12 q5 q5)
      have q46 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total A) q28
      have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q60 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run i)) q17 (Rep.reidx q3 q7) :); have q58 := (fun
        (q9 : ShelfModel.Sample → StationField) (q10 : Rep q7.stage q12 q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Gal((q9 i).K/ℚ)) (@Transfer.Prog.models_empty q7.stage) q14 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ q9 q18 q10 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (mat z) _ (fun i => Matrix (q2 (q7.run i)) (q2 (q7.run i)) (q9 i).K) q16 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q57 := (fun (q23 : Reidx q7.stage)
        (q24 : (i : ShelfModel.Sample) → Gal((q9 (q23.run i)).K/ℚ) → Matrix (q2 (q7.run (q23.run i))) (q2 (q7.run (q23.run i))) (q9 (q23.run i)).K) (q25 : Rep q23.stage A q24) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q11 _ q12 _ (fun i => q9 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q10 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Gal((q9 (q23.run i)).K/ℚ)) q30
        (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run i))) q31 (Rep.reidx (Rep.reidx q3 q7) q23) :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run i))) q32 (Rep.reidx (Rep.reidx q3 q7) q23) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Gal((q9 (q23.run i)).K/ℚ))
        (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q7.run (q23.run i))) q34 (Rep.reidx (Rep.reidx q3 q7) q23) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q11 _ q12 _ (fun i => q9 (q23.run i)) q35 (Rep.reidx q10 q23) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q37 _ A _ q24 q36 q25 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElArrMat._proof_1 q12 q15 q5 A) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q37 _ (-A) _ (fun i => -q24 i) q33 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q12 q5 q5 q15 (-A)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (NF.total (-A)) _ (fun i => commonPrice (-q24 i)) (@Transfer.Prog.models_empty q23.stage) q41 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q12 q5 q5 q15 A) _
        (@Transfer.Prog.models_push _ _ _ q37 _ A _ q24 q33 q25) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.total A) _ (fun i => commonPrice (q24 i)) (@Transfer.Prog.models_empty q23.stage) q47 :);
        have q55 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q23.stage z.n q26) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q26 (@Transfer.Prog.models_empty q23.stage) q27 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun i => Nat.cast (q26 i)) q42 q44 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun i => Nat.cast (q26 i)) q48 q44 :); have q50 := (Transfer.tr_eq _ _ (priceB z (-A)) (priceB z A) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q45)
        (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q49) :); have q53 := (fun (q51 : ShelfModel.Sample) => q0 _ (q8 (q23.run q51)) (q9 (q23.run q51)) (q24 q51) (q26 q51) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q50 q53) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℕ) q55 :) :); (Transfer.discharge _ _ (branch z) _ _ q22 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q58 :) :);
        (Transfer.dischargeProof _ _ _ l _ q6 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q61 :)
      exact Transfer.doneClose _ _ q63); clear A l; intro capture l capture A capture)
  rw [← commonPrice_neg A]; rfl

theorem vert_add (A B : z.mat) : z.vert (A+B) = (z.vert A+z.vert B) := by (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A B : Matrix capture_1 capture_1 capture.K), (fun (x : Gal(capture.K/ℚ)) => A + B) = (fun
                                                                             (x : Gal(capture.K/ℚ)) => A) + fun (x : Gal(capture.K/ℚ)) => B from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              let q4 := fixed StationField
                                                                              let q5 := z.k
                                                                              let q8 := GermKit.U.standard Type
                                                                              let q9 := z.L
                                                                              let q27 := NF.mat q5 q9 q9
                                                                              let q35 := NF.Gal q5
                                                                              have q36 := NF.instAddElArrMat._proof_1 q5 q35 q9 (vert z A) (vert z B)
                                                                              let q41 := Arr q35 q27
                                                                              let q42 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q35) q9) q5
                                                                              have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q53 := (fun
                                                                                (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6
                                                                                (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q10 q7 :);
                                                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q12 :); have q52 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Matrix (q6 (q14.run i)) (q6 (q14.run i)) (q2
                                                                                (q14.run i)).K) (q16 : Rep q14.stage A q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i))
                                                                                (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q7 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q17
                                                                                (Rep.reidx q7 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run i)) q18 (Rep.reidx q3 q14) :);
                                                                                have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q51 := (fun (q21 : Reidx q14.stage)
                                                                                (q22 : (i : ShelfModel.Sample) → Matrix (q6 (q14.run (q21.run i))) (q6 (q14.run (q21.run i))) (q2 (q14.run (q21.run i))).K) (q23 : Rep q21.stage B q22) =>
                                                                                have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
                                                                                (Rep.reidx q7 q14) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q21.run i))) q24 (Rep.reidx
                                                                                (Rep.reidx q7 q14) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run (q21.run i))) q25 (Rep.reidx
                                                                                (Rep.reidx q3 q14) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q27 _ A _ (fun i => q15 (q21.run i)) q26
                                                                                (@Rep.reidx _ _ _ A q15 q16 q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q27 _ B _ q22 q28 q23 :);
                                                                                have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElMat._proof_1 q5 q9 q9 A B) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                StationField) q4 _ z.k _ (fun i => q2 (q14.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q14) q21) :);
                                                                                have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q14.run (q21.run i))) q31 (Rep.reidx (Rep.reidx q7 q14) q21) :);
                                                                                have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ (A + B) _ (fun i => q15 (q21.run i) + q22 i) q32 q30 :);
                                                                                have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (A + B)) _ q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q35 _ (fun i =>
                                                                                Gal((q2 (q14.run (q21.run i))).K/ℚ)) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q14) q21))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q8 _ q9 _ (fun i => q6 (q14.run (q21.run i))) q37 (Rep.reidx (Rep.reidx q7 q14) q21) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                StationField) q4 _ q5 _ (fun i => q2 (q14.run (q21.run i))) q38 (Rep.reidx (Rep.reidx q3 q14) q21) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q32 (@Rep.reidx _ _ _ A q15 q16 q21)) :); have q43 := (@Transfer.Prog.models_push q21.stage
                                                                                ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q41 q42 (vert z A) (fun i => ⟨⟨⟨PUnit.unit, Gal((q2
                                                                                (q14.run (q21.run i))).K/ℚ)⟩, q6 (q14.run (q21.run i))⟩, q2 (q14.run (q21.run i))⟩) (fun i x => q15 (q21.run i)) q39 q40 :);
                                                                                have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q22 q32 q23) :);
                                                                                have q45 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K))
                                                                                (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q41 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ =>
                                                                                ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q41 q42 (vert z A)) (vert z B) (fun i => ⟨⟨⟨⟨PUnit.unit, Gal((q2 (q14.run (q21.run i))).K/ℚ)⟩, q6 (q14.run (q21.run i))⟩, q2
                                                                                (q14.run (q21.run i))⟩, fun x => q15 (q21.run i)⟩) (fun i x => q22 i) q43 q44 :); have q46 := (Transfer.tr_eq _ _ (vert z (A + B)) _ _ _ q34
                                                                                (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q45) :); have q49 := (fun (q47 : ShelfModel.Sample) => q0 (q2 (q14.run (q21.run q47))) (q6 (q14.run (q21.run q47))) (q15
                                                                                (q21.run q47)) (q22 q47) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q46 q49) :) :); (Transfer.discharge _ _ (mat z) _ _ q20 q51 :) :);
                                                                                (Transfer.discharge _ _ (mat z) _ _ q13 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :) :);
                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q55 :)
                                                                              exact Transfer.doneClose _ _ q57); clear A B; intro capture capture A B); rfl

theorem vert_mul (A B : z.mat) : z.vert (A*B) = (z.vert A*z.vert B) := by (suffices q0 : ∀ (capture : StationField), ∀ (x5 : Type), ∀ (x6 : Finite x5), ∀ (x7 : Matrix x5 x5 capture.K), ∀ (x8 : Matrix x5 x5 capture.K), @Eq
                                                                             ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                             (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) (fun (x9 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                             (@vert._proof_2 (@Sigma.mk ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (⟨⟨PUnit.unit, capture⟩, x5⟩) (@HMul.hMul
                                                                             (Matrix x5 x5 capture.K) (Matrix x5 x5 capture.K) (Matrix x5 x5 capture.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x5 x5 x5 capture.K (@Fintype.ofFinite x5
                                                                             (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x5⟩, x5⟩, capture⟩, x5⟩, x6⟩, x7⟩, x8⟩)) _ _) x7 x8)))) (@DivisionRing.toRatAlgebra capture.K _
                                                                             (@vert._proof_2 (@Sigma.mk ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (⟨⟨PUnit.unit, capture⟩, x5⟩) (@HMul.hMul
                                                                             (Matrix x5 x5 capture.K) (Matrix x5 x5 capture.K) (Matrix x5 x5 capture.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x5 x5 x5 capture.K (@Fintype.ofFinite x5
                                                                             (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x5⟩, x5⟩, capture⟩, x5⟩, x6⟩, x7⟩, x8⟩)) _ _) x7 x8))))) => @HMul.hMul (Matrix x5 x5 capture.K)
                                                                             (Matrix x5 x5 capture.K) (Matrix x5 x5 capture.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x5 x5 x5 capture.K (@Fintype.ofFinite x5
                                                                             (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x5⟩, x5⟩, capture⟩, x5⟩, x6⟩, x7⟩, x8⟩)) _ _) x7 x8) (@HMul.hMul ((@AlgEquiv ℚ capture.K capture.K _ _ _
                                                                             (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                             ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                             ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K)
                                                                             ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                             (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) (@instHMul ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                             (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x5 x5 capture.K) (@Pi.instMul
                                                                             (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                             (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a => Matrix x5 x5 capture.K) (fun (i : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                             (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) =>
                                                                             @Matrix.instMulOfFintypeOfAddCommMonoid x5 capture.K (@Fintype.ofFinite x5 (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
                                                                             ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                                                             ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                                                                             ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                                                                             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit
                                                                             (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                             (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)))) x5) capture) x6) (fun x => x7)) (fun x => x8)))) _ _))) (fun x => x7) (fun x => x8)) from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              let q4 := fixed StationField
                                                                              let q5 := z.k
                                                                              let q8 := GermKit.U.standard Type
                                                                              let q9 := z.L
                                                                              let q13 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField
                                                                              let q26 := NF.mat q5 q9 q9
                                                                              have q27 := Settings.finite z.toSettings
                                                                              have q28 := @NF.instHMulElMatOfHFinite._proof_2 q5 q9 _ q9 q27 A B
                                                                              let q34 := fun (ρ : { ρ : (_ : Sigma q13) × Type // Finite ρ.1.1.2 }) => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K
                                                                              let q44 := NF.Gal q5
                                                                              have q45 := @NF.instMulElArrMatOfHFinite._proof_2 q5 q44 _ q27 (vert z A) (vert z B)
                                                                              let q51 := fun (ρ : { ρ : Sigma q13 // Finite ρ.1.2 }) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K
                                                                              let q52 := Arr q44 q26
                                                                              have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q71 := (fun
                                                                                (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) => have q10 := (Transfer.tr_fact (IsHFinite q9) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                                                                                (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7)) :); have q69 := (fun (q11 : Reidx q1)
                                                                                (q12 : ∀ (i : ShelfModel.Sample), Finite (q6 (q11.run i))) => have q14 := (Transfer.Prog.models_push _ q13 q4 _ q5 _ (fun i => q2 (q11.run i))
                                                                                (@Transfer.Prog.models_push _ _ _ q8 _ q9 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ q9 _ _ (@Transfer.Prog.models_empty _)
                                                                                (@Rep.reidx q1 q8 _ _ q6 q7 q11)) (@Rep.reidx q1 q8 _ _ q6 q7 q11)) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q68 := (fun (q16 : Reidx q11.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q6 (q11.run (q16.run i))) (q6 (q11.run
                                                                                (q16.run i))) (q2 (q11.run (q16.run i))).K) (q18 : Rep q16.stage A q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6
                                                                                (q11.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q7 q11) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q8 _ q9 _ (fun i => q6 (q11.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q7 q11) q16) :); have q21 := (Transfer.Prog.models_push _ q13 q4 _ q5 _ (fun i =>
                                                                                q2 (q11.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q3 q11) q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q21 :);
                                                                                have q67 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q6 (q11.run (q16.run (q23.run i)))) (q6 (q11.run (q16.run (q23.run i)))) (q2
                                                                                (q11.run (q16.run (q23.run i)))).K) (q25 : Rep q23.stage B q24) => have q30 := (fun (q29 : ShelfModel.Sample) => q12 (q16.run (q23.run q29)) :);
                                                                                have q31 := (Transfer.Prog.models_push _ q13 q4 _ q5 _ (fun i => q2 (q11.run (q16.run (q23.run i)))) (@Transfer.Prog.models_push _ _ _ q8 _ q9 _ _
                                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ q9 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q8 _ _ _ (Rep.reidx (Rep.reidx q7 q11) q16) q23))
                                                                                (@Rep.reidx _ q8 _ _ _ (Rep.reidx (Rep.reidx q7 q11) q16) q23)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q16) q23) :); have q32 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q11.run (q16.run (q23.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q16) q23) :);
                                                                                have q33 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : Sigma q13) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push (Sigma q13) (fun ρ => Type) q8
                                                                                (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q13 q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q9) q9) q5) q9) q27 (fun i => ⟨⟨⟨⟨PUnit.unit, q6 (q11.run (q16.run (q23.run i)))⟩, q6
                                                                                (q11.run (q16.run (q23.run i)))⟩, q2 (q11.run (q16.run (q23.run i)))⟩, q6 (q11.run (q16.run (q23.run i)))⟩) q30 q32 :);
                                                                                have q35 := (Transfer.Prog.models_push _ q34 q26 _ A _ (fun i => q17 (q23.run i)) q33 (@Rep.reidx _ _ _ A q17 q18 q23) :);
                                                                                have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q26 _ B _ q24 q35 q25 :); have q39 := (fun
                                                                                (q37 : ShelfModel.Sample) => NF.instHMulElMatOfHFinite._proof_3 (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q6 (q11.run (q16.run (q23.run q37)))⟩, q6 (q11.run (q16.run
                                                                                (q23.run q37)))⟩, q2 (q11.run (q16.run (q23.run q37)))⟩, q6 (q11.run (q16.run (q23.run q37)))⟩, q12 (q16.run (q23.run q37))⟩, q17 (q23.run q37)⟩, q24 q37⟩) :);
                                                                                have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q11.run (q16.run (q23.run i))))
                                                                                (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q16) q23) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q8 _ z.L _ (fun i => q6 (q11.run (q16.run (q23.run i)))) q40 (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q16) q23) :);
                                                                                have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ (A * B) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q6 (q11.run
                                                                                (q16.run (q23.run i)))) (q6 (q11.run (q16.run (q23.run i)))) (q2 (q11.run (q16.run (q23.run i)))).K) (Matrix (q6 (q11.run (q16.run (q23.run i)))) (q6 (q11.run
                                                                                (q16.run (q23.run i)))) (q2 (q11.run (q16.run (q23.run i)))).K) (Matrix (q6 (q11.run (q16.run (q23.run i)))) (q6 (q11.run (q16.run (q23.run i)))) (q2 (q11.run
                                                                                (q16.run (q23.run i)))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q6 (q11.run (q16.run (q23.run i)))) (q6 (q11.run (q16.run (q23.run i)))) (q6 (q11.run
                                                                                (q16.run (q23.run i)))) ((q2 (q11.run (q16.run (q23.run i)))).K) (Fintype.ofFinite (q6 (q11.run (q16.run (q23.run i))))) _ _) (q17 (q23.run i)) (q24 i)) q41
                                                                                (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q36) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (A * B)) _ q42 :);
                                                                                have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q44 _ (fun i => Gal((q2 (q11.run (q16.run (q23.run i)))).K/ℚ))
                                                                                (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
                                                                                (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q16) q23))) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q8 _ q9 _ (fun i => q6 (q11.run (q16.run (q23.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q16) q23) :);
                                                                                have q48 := (Transfer.Prog.models_push _ q13 q4 _ q5 _ (fun i => q2 (q11.run (q16.run (q23.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q16) q23) :);
                                                                                have q49 := (@Transfer.Prog.models_assumeProof q23.stage (Sigma q13) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q13 q4
                                                                                (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q44) q9) q5) q27 (fun i =>
                                                                                ⟨⟨⟨PUnit.unit, Gal((q2 (q11.run (q16.run (q23.run i)))).K/ℚ)⟩, q6 (q11.run (q16.run (q23.run i)))⟩, q2 (q11.run (q16.run (q23.run i)))⟩) q30 q48 :);
                                                                                have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q41 (@Rep.reidx _ _ _ A q17 q18 q23)) :);
                                                                                have q53 := (@Transfer.Prog.models_push q23.stage ({ ρ : Sigma q13 // Finite ρ.1.2 }) q51 q52 (Transfer.Prog.assumeProof (Sigma q13) (fun ρ => Finite ρ.1.2)
                                                                                (HFinite q9) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q13 q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q44) q9) q5) q27) (vert z A) (fun i => ⟨⟨⟨⟨PUnit.unit, Gal((q2 (q11.run (q16.run
                                                                                (q23.run i)))).K/ℚ)⟩, q6 (q11.run (q16.run (q23.run i)))⟩, q2 (q11.run (q16.run (q23.run i)))⟩, q12 (q16.run (q23.run i))⟩) (fun i x => q17
                                                                                (q23.run i)) q49 q50 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q24 q41 q25) :);
                                                                                have q57 := (fun (q55 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, q2 (q11.run (q16.run (q23.run q55)))⟩) :); have q60 := (fun
                                                                                (q58 : ShelfModel.Sample) => vert._proof_2 (⟨⟨⟨PUnit.unit, q2 (q11.run (q16.run (q23.run q58)))⟩, q6 (q11.run (q16.run (q23.run q58)))⟩, q17 (q23.run q58)⟩) :);
                                                                                have q61 := (@Transfer.Prog.models_push q23.stage (Sigma q51) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q52
                                                                                (Transfer.Prog.push { ρ : Sigma q13 // Finite ρ.1.2 } q51 q52 (Transfer.Prog.assumeProof (Sigma q13) (fun (ρ : Sigma q13) => Finite ρ.1.2) (HFinite q9)
                                                                                (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q13 q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q8
                                                                                (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q8 Transfer.Prog.empty q44) q9) q5) q27) (vert z A)) (vert z B) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Gal((q2
                                                                                (q11.run (q16.run (q23.run i)))).K/ℚ)⟩, q6 (q11.run (q16.run (q23.run i)))⟩, q2 (q11.run (q16.run (q23.run i)))⟩, q12 (q16.run (q23.run i))⟩, fun x => q17
                                                                                (q23.run i)⟩) (fun i x => q24 i) q53 q54 :); have q62 := (Transfer.tr_eq _ _ (vert z (A * B)) _ _ _ q43 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q61) :);
                                                                                have q65 := (fun (q63 : ShelfModel.Sample) => q0 (q2 (q11.run (q16.run (q23.run q63)))) _ (q12 (q16.run (q23.run q63))) (q17 (q23.run q63)) (q24 q63) :);
                                                                                (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ (mat z) _ _ q22 q67 :) :); (Transfer.discharge _ _
                                                                                (mat z) _ _ q15 q68 :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q10 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                (@Transfer.tr_std q1 (Type 1) Type) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q73 :)
                                                                              exact Transfer.doneClose _ _ q75); clear A B; intro capture capture capture A B); rfl

theorem vert_neg (A : z.mat) : z.vert (-A) = (-z.vert A) := by (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Matrix capture_1 capture_1 capture.K), (fun (x : Gal(capture.K/ℚ)) => -A) = -fun (x : Gal(capture.K/ℚ)) =>
                                                                  A from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   let q4 := z.k
                                                                   let q7 := z.L
                                                                   let q18 := NF.mat q4 q7 q7
                                                                   let q25 := NF.Gal q4
                                                                   have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q37 := (fun (q5 : ShelfModel.Sample → Type)
                                                                     (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                                     have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 q8 q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                                     (fixed StationField) _ q4 _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q36 := (fun (q12 : Reidx q1)
                                                                     (q13 : (i : ShelfModel.Sample) → Matrix (q5 (q12.run i)) (q5 (q12.run i)) (q2 (q12.run i)).K) (q14 : Rep q12.stage A q13) => have q15 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q6 q12) :);
                                                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) q15 (Rep.reidx q6 q12) :);
                                                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q12.run i)) q16 (Rep.reidx q3 q12) :);
                                                                     have q19 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q18 _ A _ q13 q17 q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (NF.instNegElMat._proof_1 q4 q7 q7 A) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i))
                                                                     (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q5
                                                                     (q12.run i)) q21 (Rep.reidx q6 q12) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ (-A) _ (fun i => -q13 i) q22 q20 :);
                                                                     have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z (-A)) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q25 _
                                                                     (fun i => Gal((q2 (q12.run i)).K/ℚ)) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
                                                                     (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5
                                                                     (q12.run i)) q26 (Rep.reidx q6 q12) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q12.run i)) q27
                                                                     (Rep.reidx q3 q12) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q13 q22 q14) :);
                                                                     have q30 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (Arr q25 q18)
                                                                     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                     (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q25) q7) q4) (vert z A) (fun i =>
                                                                     ⟨⟨⟨PUnit.unit, Gal((q2 (q12.run i)).K/ℚ)⟩, q5 (q12.run i)⟩, q2 (q12.run i)⟩) (fun i x => q13 i) q28 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (NF.instNegElArrMat._proof_1 q4 q25 q7 (vert z A)) _ q30 :); have q34 := (fun (q32 : ShelfModel.Sample) => q0 (q2 (q12.run q32)) (q5 (q12.run q32)) (q13 q32) :);
                                                                     have q35 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (vert z (-A)) _ _ _ q24 q31) q34 :); (Transfer.doneBase q12.stage _ q35 :) :); (Transfer.discharge _ _
                                                                     (mat z) _ _ q11 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q39 :)
                                                                   exact Transfer.doneClose _ _ q41); clear A; intro capture capture A); rfl

theorem vert_one : z.vert 1 = 1 := by (suffices q0 : ∀ (capture : StationField) (capture_1 : Type), @Eq (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                         (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                         (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))
                                         (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                         StationField) PUnit.unit capture))) → Matrix capture_1 capture_1 capture.K) (fun (x : @AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K
                                         (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                         (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (vert._proof_2 (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
                                         (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix ρ.2 ρ.2 ρ.1.2.K) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun
                                         (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture) capture_1) (@OfNat.ofNat (Matrix capture_1 capture_1 capture.K) (nat_lit 1)
                                         (@One.toOfNat1 (Matrix capture_1 capture_1 capture.K) (@Matrix.one capture_1 capture.K (fun (a b : capture_1) => propDecidable (@Eq capture_1 a b)) (@MulZeroClass.toZero capture.K
                                         (@instMulZeroClassOfSemiring capture.K (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))))
                                         (@AddMonoidWithOne.toOne capture.K (@AddGroupWithOne.toAddMonoidWithOne capture.K (@Ring.toAddGroupWithOne capture.K (@DivisionRing.toRing capture.K
                                         (@Field.toDivisionRing capture.K capture.field))))))))))) (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (vert._proof_2 (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
                                         (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix ρ.2 ρ.2 ρ.1.2.K) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun
                                         (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture) capture_1) (@OfNat.ofNat (Matrix capture_1 capture_1 capture.K) (nat_lit 1)
                                         (@One.toOfNat1 (Matrix capture_1 capture_1 capture.K) (@Matrix.one capture_1 capture.K (fun (a b : capture_1) => propDecidable (@Eq capture_1 a b)) (@MulZeroClass.toZero capture.K
                                         (@instMulZeroClassOfSemiring capture.K (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))))
                                         (@AddMonoidWithOne.toOne capture.K (@AddGroupWithOne.toAddMonoidWithOne capture.K (@Ring.toAddGroupWithOne capture.K (@DivisionRing.toRing capture.K
                                         (@Field.toDivisionRing capture.K capture.field)))))))))))) => @OfNat.ofNat (Matrix capture_1 capture_1 capture.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture_1 capture_1 capture.K)
                                         (@Matrix.one capture_1 capture.K (fun (a b : capture_1) => propDecidable (@Eq capture_1 a b)) (@MulZeroClass.toZero capture.K (@instMulZeroClassOfSemiring capture.K
                                         (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))))) (@AddMonoidWithOne.toOne capture.K
                                         (@AddGroupWithOne.toAddMonoidWithOne capture.K (@Ring.toAddGroupWithOne capture.K (@DivisionRing.toRing capture.K (@Field.toDivisionRing capture.K capture.field)))))))) (@OfNat.ofNat
                                         (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                         (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture))) → Matrix capture_1 capture_1 capture.K) (nat_lit 1)
                                         (@One.toOfNat1 (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                         (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture))) → Matrix capture_1 capture_1 capture.K) (@Pi.instOne
                                         (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                         (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))) (fun
                                         (a : @AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                         (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))) => Matrix capture_1 capture_1 capture.K) fun
                                         (i : @AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                         (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture))) (@DivisionRing.toRatAlgebra capture.K
                                         (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))) => @Matrix.one capture_1 capture.K (fun
                                         (a b : capture_1) => propDecidable (@Eq capture_1 a b)) (@MulZeroClass.toZero capture.K (@instMulZeroClassOfSemiring capture.K (@DivisionSemiring.toSemiring capture.K
                                         (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))))) (@AddMonoidWithOne.toOne capture.K (@AddGroupWithOne.toAddMonoidWithOne capture.K
                                         (@Ring.toAddGroupWithOne capture.K (@DivisionRing.toRing capture.K (@Field.toDivisionRing capture.K capture.field)))))))) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q4 := z.k
                                          have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                            (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                            (GermKit.U.standard Type) _ (NF.Gal q4) _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q13 :); have q21 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 z.L q5) =>
                                            have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q4 z.L) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q5
                                            (@Transfer.Prog.models_empty q1) q6) q3) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q5 q8 q6 :); have q10 := (Transfer.Prog.models_push _
                                            (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ 1 _ (fun i => 1) q9 q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z 1) _ q10 :); have q15 := (Transfer.Prog.models_push _
                                            (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q5 q14 q6 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q15 q3 :);
                                            have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat._proof_1 q4 (NF.Gal q4) z.L) _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q5 q18) :);
                                            have q20 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (vert z 1) _ _ _ q11 q17) q19 :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                            (Type 1) Type) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q23 :)
                                          exact Transfer.doneClose _ _ q25); intro capture capture); rfl

theorem vert_zero : z.vert 0 = 0 := by (suffices q0 : ∀ (capture : StationField) (capture_1 : Type), @Eq (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                          StationField) PUnit.unit capture))) → Matrix capture_1 capture_1 capture.K) (fun (x : @AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K
                                          (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (vert._proof_2 (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
                                          (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun
                                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix ρ.2 ρ.2 ρ.1.2.K) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun
                                          (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture) capture_1) (@OfNat.ofNat (Matrix capture_1 capture_1 capture.K) (nat_lit 0)
                                          (@Zero.toOfNat0 (Matrix capture_1 capture_1 capture.K) (@Matrix.zero capture_1 capture_1 capture.K (@MulZeroClass.toZero capture.K (@instMulZeroClassOfSemiring capture.K
                                          (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))))))))))) (@DivisionRing.toRatAlgebra capture.K
                                          (@Field.toDivisionRing capture.K capture.field) (vert._proof_2 (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                          StationField) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) => Matrix ρ.2 ρ.2 ρ.1.2.K)
                                          (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                          StationField) PUnit.unit capture) capture_1) (@OfNat.ofNat (Matrix capture_1 capture_1 capture.K) (nat_lit 0) (@Zero.toOfNat0 (Matrix capture_1 capture_1 capture.K)
                                          (@Matrix.zero capture_1 capture_1 capture.K (@MulZeroClass.toZero capture.K (@instMulZeroClassOfSemiring capture.K (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field)))))))))))) => @OfNat.ofNat (Matrix capture_1 capture_1 capture.K) (nat_lit 0) (@Zero.toOfNat0 (Matrix capture_1 capture_1 capture.K)
                                          (@Matrix.zero capture_1 capture_1 capture.K (@MulZeroClass.toZero capture.K (@instMulZeroClassOfSemiring capture.K (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field)))))))) (@OfNat.ofNat (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                          StationField) PUnit.unit capture))) → Matrix capture_1 capture_1 capture.K) (nat_lit 0) (@Zero.toOfNat0 (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K
                                          (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                          StationField) PUnit.unit capture))) (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                          StationField) PUnit.unit capture))) → Matrix capture_1 capture_1 capture.K) (@Pi.instZero (@AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K
                                          (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field))) (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                          StationField) PUnit.unit capture))) (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                          StationField) PUnit.unit capture)))) (fun (a : @AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))) =>
                                          Matrix capture_1 capture_1 capture.K) fun (i : @AlgEquiv Rat capture.K capture.K Rat.commSemiring (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field))) (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K (@Field.toSemifield capture.K capture.field)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))
                                          (@DivisionRing.toRatAlgebra capture.K (@Field.toDivisionRing capture.K capture.field) (NF.Gal._proof_1 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit capture)))) =>
                                          @Matrix.zero capture_1 capture_1 capture.K (@MulZeroClass.toZero capture.K (@instMulZeroClassOfSemiring capture.K (@DivisionSemiring.toSemiring capture.K (@Semifield.toDivisionSemiring capture.K
                                          (@Field.toSemifield capture.K capture.field)))))))) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q4 := z.k
                                           let q7 := z.L
                                           have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                             (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ (NF.Gal q4) _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q17 :); have q25 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) =>
                                             have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ q7 _ q5 q8 q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q9 q3 :);
                                             have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElMat._proof_1 q4 q7 q7) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ z.L _ q5 q12 q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ 0 _ (fun i => 0) q13 q11 :);
                                             have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (vert._proof_1 z 0) _ q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 q18 q6 :);
                                             have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q19 q3 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q4
                                             (NF.Gal q4) q7) _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q5 q22) :); have q24 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (vert z 0) _ _ _ q15 q21) q23 :);
                                             (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q27 :)
                                           exact Transfer.doneClose _ _ q29); intro capture capture); rfl

theorem price_add (A B) :
    z.price (A+B) ≤ z.price A + z.price B + 1/(z.n:ℝˢ) := by
  simpa only [← vert_add, priceB_vert] using z.priceB_add (z.vert A) (z.vert B)

theorem price_mul (A B) :
    z.price (A*B) ≤ z.price A + z.price B := by
  simpa only [← vert_mul, priceB_vert] using z.priceB_mul (z.vert A) (z.vert B)

@[simp] theorem price_neg (A) : z.price (-A) = z.price A := by
  simpa only [← vert_neg, priceB_vert] using z.priceB_neg (z.vert A)

@[simp] theorem ht_zero : z.ht 0 = 0 := by
  have l := z.finite; (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x5 : StationField), ∀ (x6 : ℕ), @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@rowHt x5.K capture capture _ 0) (Nat.cast x6)) 0 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q4 := z.L
                          let q10 := z.k
                          let q13 := z.n
                          have q14 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (@NF.ht q10 q4 q4 0) (hnatCast q13)
                          have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q36 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) =>
                            have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                            have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) q15 (Rep.reidx q3 q6) :); have q34 := (fun (q8 : ShelfModel.Sample → StationField)
                            (q9 : Rep q6.stage q10 q8) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ q8 q16 q9 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                            (NF.instZeroElMat._proof_1 q10 q4 q4) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ q8 (@Transfer.Prog.models_empty q6.stage) q9 :);
                            have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) q19 (Rep.reidx q3 q6) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                            (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) q20 (Rep.reidx q3 q6) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q10 q4 q4) _ 0 _ (fun i => 0) q21 q18 :);
                            have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q10 q4 q4 0) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (@NF.ht q10 q4 q4 0) _ (fun (i : ShelfModel.Sample) =>
                            @rowHt ((q8 i).K) (q2 (q6.run i)) (q2 (q6.run i)) _ 0) (@Transfer.Prog.models_empty q6.stage) q23 :); have q32 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q6.stage q13 q11) =>
                            have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 (@Transfer.Prog.models_empty q6.stage) q12 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@hnatCast._proof_1 ℝ Real.instNatCast q13) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q13) _ (fun i => Nat.cast (q11 i)) q24 q26 :); have q28 := (Transfer.tr_eq _ _
                            (ht z 0) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q27) (@Transfer.tr_std q6.stage ℝ 0) :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 _ (q7 q29) (q8 q29) (q11 q29) :); (Transfer.doneBase q6.stage _
                            (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage
                            (Type 1) StationField) q34 :) :); (Transfer.dischargeProof _ _ _ l _ q5 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
                          exact Transfer.doneClose _ _ q39); clear l; intro capture l capture capture); rw [rowHt_zero, zero_div]

@[simp] theorem price_zero : z.price 0 = 0 :=
  le_antisymm ((z.price_le z.ok_zero).trans_eq z.ht_zero) (z.price_nonneg _)

@[simp] theorem priceB_zero : z.priceB 0 = 0 := by
  rw [← z.vert_zero, priceB_vert, price_zero]

@[simp] theorem htB_zero : z.htB 0 = 0 := by
  rw [← z.vert_zero, htB_vert, ht_zero]

@[simp] theorem ht_one : z.ht 1 = 0 := by
  have l := z.finite; (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x5 : StationField), ∀ (x6 : ℕ), @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@rowHt x5.K capture capture _ 1) (Nat.cast x6)) 0 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q4 := z.L
                          let q12 := z.n
                          have q13 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (@NF.ht z.k q4 q4 1) (hnatCast q12)
                          have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q32 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q30 := (fun
                            (q8 : ShelfModel.Sample → StationField) (q9 : Rep q6.stage z.k q8) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 z.k q4) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q8
                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q2 q3 q6)) q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                            (fixed StationField) _ z.k _ q8 (@Transfer.Prog.models_empty q6.stage) q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) q15
                            (Rep.reidx q3 q6) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) q16 (Rep.reidx q3 q6) :); have q18 := (Transfer.Prog.models_push _
                            (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat z.k q4 q4) _ 1 _ (fun i => 1) q17 q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 z.k q4 q4 1) _ q18 :);
                            have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (@NF.ht z.k q4 q4 1) _ (fun (i : ShelfModel.Sample) => @rowHt ((q8 i).K) (q2 (q6.run i)) (q2 (q6.run i)) _ 1)
                            (@Transfer.Prog.models_empty q6.stage) q19 :); have q28 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q6.stage q12 q10) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ q10
                            (@Transfer.Prog.models_empty q6.stage) q11 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q12) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                            (hnatCast q12) _ (fun i => Nat.cast (q10 i)) q20 q22 :); have q24 := (Transfer.tr_eq _ _ (ht z 1) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q23) (@Transfer.tr_std q6.stage ℝ 0) :); have q26 := (fun
                            (q25 : ShelfModel.Sample) => q0 _ (q7 q25) (q8 q25) (q10 q25) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.dischargeFixed _ _ _ _ _
                            (@Transfer.tr_std q6.stage Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) StationField) q30 :) :); (Transfer.dischargeProof _ _ _ l _ q5 q32 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :)
                          exact Transfer.doneClose _ _ q35); clear l; intro capture l capture capture); rw [rowHt_one, zero_div]

@[simp] theorem price_one : z.price 1 = 0 :=
  le_antisymm ((z.price_le z.ok_one).trans_eq z.ht_one) (z.price_nonneg _)

@[simp] theorem priceB_one : z.priceB 1 = 0 := by
  rw [← z.vert_one, priceB_vert, price_one]

@[simp] theorem htB_one : z.htB 1 = 0 := by
  rw [← z.vert_one, htB_vert, ht_one]

variable {z} in
theorem Cheap.add {A B} (h : z.Cheap A) (j : z.Cheap B) : z.Cheap (A+B) := by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                               let q5 : (Hy ℝ) := hnatCast z.T
                                                                               let q6 := q5 ^ 4
                                                                               let q7 := Scale.v z.sharp
                                                                               let q8 := Tropic.Step.one q4
                                                                               have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q5 q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
                                                                               have q11 := fun (q2 : Tropic.Good q4 false false q6) => have q10 := (@Iff.mp (Tropic.Good q4 false false q6) (Tropic.Good q4 false false q5)
                                                                                 (Tropic.Step.pow_zero_link q4 q5 q6 3 rfl) q2 :); (Tropic.Step.cmp_z _ _ _ _ q9 q10 :)
                                                                               let q12 : (Hy ℝ) := hnatCast z.n
                                                                               let q13 := price z (A + B)
                                                                               let q14 := Tropic.Op.inv q4 q12
                                                                               let q15 := Tropic.Op.sub q4 q13 (price z A + price z B + 1 / q12)
                                                                               let q16 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q12) fun h =>
                                                                                                                  q8)) (Tropic.fork q4 3 (fun h => q13) (Tropic.fork q4 4 (fun h => q14) fun h => q5))) (Tropic.fork q4 8 (Tropic.fork q4 6
                                                                                 (fun h => price z A) (Tropic.fork q4 7 (fun h => price z B) fun h => price z A + price z B)) (Tropic.fork q4 9 (fun h => 1 / q12) (Tropic.fork q4 10 (fun h =>
                                                                                 price z A + price z B + 1 / q12) fun h => q15))) }
                                                                               have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl)
                                                                               have q18 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q17) 5
                                                                               let q19 := Tropic.Step.two q4
                                                                               have q20 := @Iff.mp _ (¬Tropic.Cmp q4 q19 (Scale.v z.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                               have q21 := Tropic.Step.cmp_link q4 q7 (Scale.v z.G) q8 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                               have q23 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q12 q6) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                                                               have q24 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q16 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) (@Eq.refl (Obj.El
                                                                                 (fixed ℝ)) q14) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                               have q25 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                                               have q27 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q16 5 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q6 27 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q6)
                                                                                 (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                               have q28 := Tropic.Mag.negUnit q4 q16 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 27 0)))) q27
                                                                               have q30 := Tropic.spot_intro q4 q16 6 (price z A) 27 rfl rfl
                                                                               have q31 := Tropic.spot_intro q4 q16 7 (price z B) 27 rfl rfl
                                                                               have q32 := Tropic.spot_intro q4 q16 8 (price z A + price z B) 27 rfl rfl
                                                                               have q33 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 q16 _ _ (@Tropic.spot_intro q4 q16 9 _ 27 rfl rfl) q14 _
                                                                                 (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) 1 1 (@Tropic.Op.scaleMul q4 q8 q14 _ 1 1 (@Tropic.Op.divRow q4 q8 q12) (@Tropic.Op.oneRow q4)))
                                                                               have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 rfl) _ q33
                                                                               have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ q32 _ _ (@Tropic.spot_intro q4 q16 9 _ 27 rfl rfl) _ _
                                                                                 (@Tropic.spot_intro q4 q16 10 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 11 q15 27 rfl rfl) _ _
                                                                                 (@Tropic.spot_intro q4 q16 10 _ 27 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) (@Tropic.Op.subRow q4 q13 _)))
                                                                               have q49 := @Iff.mp _ (Tropic.Good q4 true true q15) (@Tropic.Op.leSub q4 q13 _) (price_add z A B)
                                                                               have q50 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q16 11 q15 27 rfl rfl) q49
                                                                               have q61 := Tropic.Mag.ofUnit q4 q16 q7 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 27 0))))) q28
                                                                               have q63 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                 (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot
                                                                                 (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 27 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))))) 27 rfl rfl
                                                                               have q65 := fun (q1 : ¬Cheap z (A + B)) => have q22 := (Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) q1 q21 :); have q26 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q22 _ q25) :); have q41 := (fun
                                                                                 (q36 : Tropic.Cmp q4 q19 q13 (price z A)) => have q37 := (Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1) :);
                                                                                 have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) h q37 (Tropic.Mag.rootMark q4 (Scale.v (d z))) :);
                                                                                 have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) _ _ q30 q36 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1)
                                                                                 (Tropic.Mag.twoMark q4 (Scale.v (d z))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) q1 q21 _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) (@Tropic.checked q4 q16 _ 27 rfl rfl) :);
                                                                                 (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofSmall q4 q16 true q13 true (price z A) (Tropic.Pack.spot (Nat.pow 27 6)) q30 q41 :);
                                                                                 have q43 := (Tropic.Lin.plus q4 q16 true q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
                                                                                 (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                 (Tropic.Pack.spot (Nat.pow 27 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))
                                                                                 (Tropic.Lin.ofZero _ _ true q13 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q42 :); have q46 := (fun (q44 : Tropic.Cmp q4 q19 q13
                                                                                 (price z B)) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) q1 q21 _ (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.weak q4 q16 _ _ _ _ q31 q8 _
                                                                                 (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) j (@Tropic.Step.cmp_link q4 q19 q13 _ q44 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1)) (Tropic.Mag.rootMark q4
                                                                                 (Scale.v (d z)))) _ (@Tropic.Mag.weak q4 q16 _ q19 q13 _ (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) _ _ q31 q44 (Tropic.Step.cmp_z q4 (Scale.v
                                                                                 (d z)) q13 q8 q1) (Tropic.Mag.twoMark q4 (Scale.v (d z))))) (@Tropic.checked q4 q16 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :);
                                                                                 have q47 := (Tropic.Lin.ofSmall q4 q16 true q13 true (price z B) (Tropic.Pack.spot (Nat.pow 27 7)) q31 q46 :); have q56 := (fun
                                                                                 (q53 : Tropic.Good q4 true true q13) => have q54 := (Tropic.Step.sign_zero q4 q13 (price_nonneg z (A + B)) q53 :); (Tropic.Step.cmp_z q4 (Scale.v
                                                                                 (d z)) q13 q8 q1 q54 :) :); have q58 := (fun (q29 : ¬Tropic.Cmp q4 q19 q13 q14) => have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                 (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) q29 :); have q51 := (Tropic.Lin.plus q4 q16 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q48
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 27 7))) q47 _ q51 :); (Tropic.Lin.finish q4 q16 true q13 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl)
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                                                 (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                 (Nat.pow 27 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q52) 0
                                                                                 (@Tropic.checked q4 q16 _ 27 rfl rfl) q56 :) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) (byContradiction q58) (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1) (Tropic.Mag.twoMark q4 q7) :);
                                                                                 have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q16 q7 _ (@Tropic.Mag.strong q4 q16 q7 q7 q8 _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) q5 _
                                                                                 (Tropic.spot_intro q4 q16 5 q5 27 rfl rfl) q9 q21) 4) _ q59 :); have q62 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q61 _ q60) :);
                                                                                 have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q6 27 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q12 27 rfl rfl) q23 q11 _ q62 q63 :);
                                                                                 (Tropic.Mag.finish _ _ q64 :)
                                                                               exact byContradiction q65)

variable {z} in
theorem Cheap.mul {A B} (h : z.Cheap A) (j : z.Cheap B) : z.Cheap (A*B) := by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := Settings.finite z.toSettings
                                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                               let q5 := Tropic.Step.two q4
                                                                               let q6 := Tropic.Step.one q4
                                                                               have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                               have q8 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                               let q10 := price z (A * B)
                                                                               let q11 := price z A + price z B
                                                                               let q12 := Tropic.Op.sub q4 q10 q11
                                                                               let q13 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q10) fun h => price z B))
                                                                                                                  (Tropic.fork q4 3 (fun h => price z A) (Tropic.fork q4 4 (fun h => q11) fun h => q12)) }
                                                                               have q14 := Tropic.spot_intro q4 q13 3 (price z A) 11 rfl rfl
                                                                               have q15 := Tropic.spot_intro q4 q13 2 (price z B) 11 rfl rfl
                                                                               have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q4 q13 4 q11 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
                                                                               have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q11 11 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) (Tropic.Op.subRow q4 q10 q11)
                                                                               have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                               have q26 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 q10 q11) (price_mul z A B)
                                                                               have q27 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) q26
                                                                               have q38 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                 (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                               have q40 := fun (q1 : ¬Cheap z (A * B)) => have q24 := (fun (q19 : Tropic.Cmp q4 q5 q10 (price z A)) => have q20 := (Tropic.Step.cmp_link _ _ _ _ q19
                                                                                 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q10 q6 q1) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) h q20
                                                                                 (Tropic.Mag.rootMark q4 (Scale.v (d z))) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) _ _ q14 q19
                                                                                 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q10 q6 q1) (Tropic.Mag.twoMark q4 (Scale.v (d z))) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                 (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q21 _ q22)
                                                                                 (@Tropic.checked q4 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.plus q4 q13 true q10 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) q18
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q24) :); have q32 := (fun
                                                                                 (q29 : Tropic.Good q4 true true q10) => have q30 := (Tropic.Step.sign_zero q4 q10 (price_nonneg z (A * B)) q29 :); (Tropic.Step.cmp_z q4 (Scale.v
                                                                                 (d z)) q10 q6 q1 q30 :) :); have q34 := (fun (q9 : ¬Tropic.Cmp q4 q5 q10 (price z B)) => have q28 := (Tropic.Lin.plus q4 q13 true q10 (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q27 :);
                                                                                 (Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) q32 :) :);
                                                                                 have q35 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q34) (Tropic.Step.cmp_z q4 (Scale.v (d z)) q10 q6 q1) :);
                                                                                 have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) j q35 (Tropic.Mag.rootMark q4 (Scale.v (d z))) :);
                                                                                 have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) _ _ q15 (byContradiction q34) (Tropic.Step.cmp_z q4 (Scale.v
                                                                                 (d z)) q10 q6 q1) (Tropic.Mag.twoMark q4 (Scale.v (d z))) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                                               exact byContradiction q40)

variable {z} in
theorem Cheap.neg {A} (h : z.Cheap A) : z.Cheap (-A) := by (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                            let q4 := Tropic.Step.two q3
                                                            let q5 := Tropic.Step.one q3
                                                            have q6 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                            have q7 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                            let q9 := price z (-A)
                                                            let q10 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q9) (Tropic.fork q3 2 (fun h => price z A) fun h => Tropic.Op.sub q3 q9
                                                              (price z A)) }
                                                            have q11 := Tropic.spot_intro q3 q10 3 (Tropic.Op.sub q3 q9 (price z A)) 7 rfl rfl
                                                            have q12 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q9 _) (@price_neg z A))
                                                            have q25 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                            have q27 := fun (q1 : ¬Cheap z (-A)) => have q19 := (fun (q16 : Tropic.Good q3 true true q9) => have q17 := (Tropic.Step.sign_zero q3 q9 (price_nonneg z (-A)) q16 :);
                                                              (Tropic.Step.cmp_z q3 (Scale.v (d z)) q9 q5 q1 q17 :) :); have q21 := (fun (q8 : ¬Tropic.Cmp q3 q4 q9 (price z A)) => have q13 := (Tropic.Lin.ofSmall q3 q10 true q9 true
                                                              (price z A) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q3 q10 2 (price z A) 7 rfl rfl) q8 :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 7 2))) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q11 q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _
                                                              (@Tropic.Lin.ofZero q3 _ _ q9 _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) q9 _
                                                              (@Tropic.spot_intro q3 _ 1 q9 7 rfl rfl) (@Tropic.Op.subRow q3 q9 _))) _ q14 :); (Tropic.Lin.finish q3 q10 true q9 true (Tropic.Pack.spot (Nat.pow 7 1))
                                                              (@Tropic.spot_intro q3 _ 1 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 7 3))))) q15 0 (@Tropic.checked q3 q10 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q21) (Tropic.Step.cmp_z q3 (Scale.v
                                                              (d z)) q9 q5 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q10 2 (price z A) 7 rfl rfl) _ _ (Tropic.spot_intro q3 q10 0 q5 7 rfl rfl) h q22
                                                              (Tropic.Mag.rootMark q3 (Scale.v (d z))) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q10 1 q9 7 rfl rfl) _ _ (Tropic.spot_intro q3 q10 2
                                                              (price z A) 7 rfl rfl) (byContradiction q21) (Tropic.Step.cmp_z q3 (Scale.v (d z)) q9 q5 q1) (Tropic.Mag.twoMark q3 (Scale.v (d z))) :);
                                                              have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q9 7 rfl rfl) q1 q7 _
                                                              (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                            exact byContradiction q27)

variable {z} in
theorem CheapB.add {A B} (h : z.CheapB A) (j : z.CheapB B) : z.CheapB (A+B) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                   let q5 : (Hy ℝ) := hnatCast z.T
                                                                                   let q6 := q5 ^ 4
                                                                                   let q7 := Scale.v z.sharp
                                                                                   let q8 := Tropic.Step.one q4
                                                                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q5 q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
                                                                                   have q11 := fun (q2 : Tropic.Good q4 false false q6) => have q10 := (@Iff.mp (Tropic.Good q4 false false q6) (Tropic.Good q4 false false q5)
                                                                                     (Tropic.Step.pow_zero_link q4 q5 q6 3 rfl) q2 :); (Tropic.Step.cmp_z _ _ _ _ q9 q10 :)
                                                                                   let q12 : (Hy ℝ) := hnatCast z.n
                                                                                   let q13 := priceB z (A + B)
                                                                                   let q14 := Tropic.Op.inv q4 q12
                                                                                   let q15 := Tropic.Op.sub q4 q13 (priceB z A + priceB z B + 1 / q12)
                                                                                   let q16 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q12)
                                                                                                                      fun h => q8)) (Tropic.fork q4 3 (fun h => q13) (Tropic.fork q4 4 (fun h => q14) fun h => q5))) (Tropic.fork q4 8
                                                                                     (Tropic.fork q4 6 (fun h => priceB z A) (Tropic.fork q4 7 (fun h => priceB z B) fun h => priceB z A + priceB z B)) (Tropic.fork q4 9 (fun h => 1 / q12)
                                                                                     (Tropic.fork q4 10 (fun h => priceB z A + priceB z B + 1 / q12) fun h => q15))) }
                                                                                   have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl)
                                                                                   have q18 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q17) 5
                                                                                   let q19 := Tropic.Step.two q4
                                                                                   have q20 := @Iff.mp _ (¬Tropic.Cmp q4 q19 (Scale.v z.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                   have q21 := Tropic.Step.cmp_link q4 q7 (Scale.v z.G) q8 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q12 q6) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                                                                   have q24 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q16 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) (@Eq.refl (Obj.El
                                                                                     (fixed ℝ)) q14) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                                   have q25 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                                                   have q27 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q16 5 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q6 27 rfl rfl) _ (@Eq.refl (Obj.El
                                                                                     (fixed ℝ)) q6) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                   have q28 := Tropic.Mag.negUnit q4 q16 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 27 0)))) q27
                                                                                   have q30 := Tropic.spot_intro q4 q16 6 (priceB z A) 27 rfl rfl
                                                                                   have q31 := Tropic.spot_intro q4 q16 7 (priceB z B) 27 rfl rfl
                                                                                   have q32 := Tropic.spot_intro q4 q16 8 (priceB z A + priceB z B) 27 rfl rfl
                                                                                   have q33 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 q16 _ _ (@Tropic.spot_intro q4 q16 9 _ 27 rfl rfl) q14 _
                                                                                     (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) 1 1 (@Tropic.Op.scaleMul q4 q8 q14 _ 1 1 (@Tropic.Op.divRow q4 q8 q12) (@Tropic.Op.oneRow q4)))
                                                                                   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 rfl) _ q33
                                                                                   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ q32 _ _ (@Tropic.spot_intro q4 q16 9 _ 27 rfl rfl) _ _
                                                                                     (@Tropic.spot_intro q4 q16 10 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 11 q15 27 rfl rfl) _ _
                                                                                     (@Tropic.spot_intro q4 q16 10 _ 27 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) (@Tropic.Op.subRow q4 q13 _)))
                                                                                   have q49 := @Iff.mp _ (Tropic.Good q4 true true q15) (@Tropic.Op.leSub q4 q13 _) (priceB_add z A B)
                                                                                   have q50 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q16 11 q15 27 rfl rfl) q49
                                                                                   have q61 := Tropic.Mag.ofUnit q4 q16 q7 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 27 0))))) q28
                                                                                   have q63 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                     (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1))
                                                                                     (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4)
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 27 3)))))))) 27 rfl rfl
                                                                                   have q65 := fun (q1 : ¬CheapB z (A + B)) => have q22 := (Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) q1 q21 :); have q26 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q22 _ q25) :); have q41 := (fun
                                                                                     (q36 : Tropic.Cmp q4 q19 q13 (priceB z A)) => have q37 := (Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1) :);
                                                                                     have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) h q37 (Tropic.Mag.rootMark q4 (Scale.v (d z))) :);
                                                                                     have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) _ _ q30 q36 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1)
                                                                                     (Tropic.Mag.twoMark q4 (Scale.v (d z))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) q1 q21 _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) (@Tropic.checked q4 q16 _ 27 rfl rfl) :);
                                                                                     (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofSmall q4 q16 true q13 true (priceB z A) (Tropic.Pack.spot (Nat.pow 27 6)) q30 q41 :);
                                                                                     have q43 := (Tropic.Lin.plus q4 q16 true q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
                                                                                     (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                     (Tropic.Pack.spot (Nat.pow 27 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 27 3)))))) (Tropic.Lin.ofZero _ _ true q13 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q42 :); have q46 := (fun
                                                                                     (q44 : Tropic.Cmp q4 q19 q13 (priceB z B)) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) q1 q21 _ (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.weak q4 q16 _ _ _ _ q31 q8 _
                                                                                     (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) j (@Tropic.Step.cmp_link q4 q19 q13 _ q44 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1))
                                                                                     (Tropic.Mag.rootMark q4 (Scale.v (d z)))) _ (@Tropic.Mag.weak q4 q16 _ q19 q13 _ (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) _ _ q31 q44
                                                                                     (Tropic.Step.cmp_z q4 (Scale.v (d z)) q13 q8 q1) (Tropic.Mag.twoMark q4 (Scale.v (d z))))) (@Tropic.checked q4 q16 _ 27 rfl rfl) :);
                                                                                     (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofSmall q4 q16 true q13 true (priceB z B) (Tropic.Pack.spot (Nat.pow 27 7)) q31 q46 :);
                                                                                     have q56 := (fun (q53 : Tropic.Good q4 true true q13) => have q54 := (Tropic.Step.sign_zero q4 q13 (priceB_nonneg z (A + B)) q53 :); (Tropic.Step.cmp_z q4
                                                                                     (Scale.v (d z)) q13 q8 q1 q54 :) :); have q58 := (fun (q29 : ¬Tropic.Cmp q4 q19 q13 q14) => have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                     (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) q29 :); have q51 := (Tropic.Lin.plus q4 q16 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q48
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 27 7))) q47 _ q51 :); (Tropic.Lin.finish q4 q16 true q13 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl)
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
                                                                                     (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                     (Tropic.Pack.spot (Nat.pow 27 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 27 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
                                                                                     (Tropic.Lin.plus _ _ _ _ _ q43 _ q52) 0 (@Tropic.checked q4 q16 _ 27 rfl rfl) q56 :) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                     (Tropic.spot_intro q4 q16 3 q13 27 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q14 27 rfl rfl) (byContradiction q58) (Tropic.Step.cmp_z q4 (Scale.v
                                                                                     (d z)) q13 q8 q1) (Tropic.Mag.twoMark q4 q7) :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q16 q7 _ (@Tropic.Mag.strong q4 q16 q7 q7 q8 _
                                                                                     (Tropic.spot_intro q4 q16 2 q8 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q16 5 q5 27 rfl rfl) q9 q21) 4) _ q59 :); have q62 := (Tropic.Mag.plus _ _ _ _ q26 _
                                                                                     (Tropic.Mag.plus _ _ _ _ q61 _ q60) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q6 27 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q4 q16 1 q12 27 rfl rfl) q23 q11 _ q62 q63 :); (Tropic.Mag.finish _ _ q64 :)
                                                                                   exact byContradiction q65)

variable {z} in
theorem CheapB.mul {A B} (h : z.CheapB A) (j : z.CheapB B) : z.CheapB (A*B) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := Settings.finite z.toSettings
                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                   let q5 := Tropic.Step.two q4
                                                                                   let q6 := Tropic.Step.one q4
                                                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                   have q8 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                   let q10 := priceB z (A * B)
                                                                                   let q11 := priceB z A + priceB z B
                                                                                   let q12 := Tropic.Op.sub q4 q10 q11
                                                                                   let q13 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q10) fun h => priceB z B))
                                                                                                                      (Tropic.fork q4 3 (fun h => priceB z A) (Tropic.fork q4 4 (fun h => q11) fun h => q12)) }
                                                                                   have q14 := Tropic.spot_intro q4 q13 3 (priceB z A) 11 rfl rfl
                                                                                   have q15 := Tropic.spot_intro q4 q13 2 (priceB z B) 11 rfl rfl
                                                                                   have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q4 q13 4 q11 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
                                                                                   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q11 11 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) (Tropic.Op.subRow q4 q10 q11)
                                                                                   have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                                   have q26 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 q10 q11) (priceB_mul z A B)
                                                                                   have q27 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q13 5 q12 11 rfl rfl) q26
                                                                                   have q38 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                                   have q40 := fun (q1 : ¬CheapB z (A * B)) => have q24 := (fun (q19 : Tropic.Cmp q4 q5 q10 (priceB z A)) => have q20 := (Tropic.Step.cmp_link _ _ _ _ q19
                                                                                     (Tropic.Step.cmp_z q4 (Scale.v (d z)) q10 q6 q1) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) h q20
                                                                                     (Tropic.Mag.rootMark q4 (Scale.v (d z))) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) _ _ q14 q19
                                                                                     (Tropic.Step.cmp_z q4 (Scale.v (d z)) q10 q6 q1) (Tropic.Mag.twoMark q4 (Scale.v (d z))) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                     (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q21 _ q22)
                                                                                     (@Tropic.checked q4 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.plus q4 q13 true q10 (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 11 1))))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q24) :);
                                                                                     have q32 := (fun (q29 : Tropic.Good q4 true true q10) => have q30 := (Tropic.Step.sign_zero q4 q10 (priceB_nonneg z (A * B)) q29 :); (Tropic.Step.cmp_z q4
                                                                                     (Scale.v (d z)) q10 q6 q1 q30 :) :); have q34 := (fun (q9 : ¬Tropic.Cmp q4 q5 q10 (priceB z B)) => have q28 := (Tropic.Lin.plus q4 q13 true q10
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q9) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 11 5))) q27 :); (Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl)
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                     (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                                                     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                                     (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q34)
                                                                                     (Tropic.Step.cmp_z q4 (Scale.v (d z)) q10 q6 q1) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) j q35
                                                                                     (Tropic.Mag.rootMark q4 (Scale.v (d z))) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) _ _ q15
                                                                                     (byContradiction q34) (Tropic.Step.cmp_z q4 (Scale.v (d z)) q10 q6 q1) (Tropic.Mag.twoMark q4 (Scale.v (d z))) :);
                                                                                     have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q10 11 rfl rfl) q1 q8 _
                                                                                     (Tropic.Mag.plus _ _ _ _ q36 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                                                   exact byContradiction q40)

variable {z} in
theorem CheapB.neg {A} (h : z.CheapB A) : z.CheapB (-A) := by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                               let q4 := Tropic.Step.two q3
                                                               let q5 := Tropic.Step.one q3
                                                               have q6 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                               have q7 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                               let q9 := priceB z (-A)
                                                               let q10 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q9) (Tropic.fork q3 2 (fun h => priceB z A) fun h =>
                                                                 Tropic.Op.sub q3 q9 (priceB z A)) }
                                                               have q11 := Tropic.spot_intro q3 q10 3 (Tropic.Op.sub q3 q9 (priceB z A)) 7 rfl rfl
                                                               have q12 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q9 _) (@priceB_neg z A))
                                                               have q13 := Tropic.spot_intro q3 q10 2 (priceB z A) 7 rfl rfl
                                                               have q26 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                               have q28 := fun (q1 : ¬CheapB z (-A)) => have q20 := (fun (q17 : Tropic.Good q3 true true q9) => have q18 := (Tropic.Step.sign_zero q3 q9 (priceB_nonneg z (-A)) q17 :);
                                                                 (Tropic.Step.cmp_z q3 (Scale.v (d z)) q9 q5 q1 q18 :) :); have q22 := (fun (q8 : ¬Tropic.Cmp q3 q4 q9 (priceB z A)) => have q14 := (Tropic.Lin.ofSmall q3 q10 true q9 true
                                                                 (priceB z A) (Tropic.Pack.spot (Nat.pow 7 2)) q13 q8 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q14 (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q11 q12) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 _ _ q9 _
                                                                 (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) q9 _ (@Tropic.spot_intro q3 _ 1 q9 7 rfl rfl)
                                                                 (@Tropic.Op.subRow q3 q9 _))) _ q15 :); (Tropic.Lin.finish q3 q10 true q9 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q3 _ 1 q9 7 rfl rfl) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q3 q10 _ 7 rfl rfl) q20 :) :);
                                                                 have q23 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q22) (Tropic.Step.cmp_z q3 (Scale.v (d z)) q9 q5 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _
                                                                 (Tropic.spot_intro q3 q10 0 q5 7 rfl rfl) h q23 (Tropic.Mag.rootMark q3 (Scale.v (d z))) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro q3 q10 1 q9 7 rfl rfl) _ _ q13 (byContradiction q22) (Tropic.Step.cmp_z q3 (Scale.v (d z)) q9 q5 q1) (Tropic.Mag.twoMark q3 (Scale.v (d z))) :);
                                                                 have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q9 7 rfl rfl) q1 q7 _
                                                                 (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :); (Tropic.Mag.finish _ _ q27 :)
                                                               exact byContradiction q28)

variable {z}

theorem Pass.neg {x y A} (h : z.Pass x y A) : z.Pass x y (-A) :=
  ⟨h.left, h.right, h.ok.neg, by rw [ht_neg]; exact h.covers⟩

theorem Pass.add {x y A B} (h : z.Pass x y A) (j : z.Pass x y B) : z.Pass x y (A+B) :=
  ⟨h.left, h.right, h.ok.add j.ok, by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toSettings
                                       let q3 := Scale.v q2.sharp
                                       let q4 := x + ht z (A + B)
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := q4 - y
                                       let q8 := max q7 0
                                       let q9 := Tropic.Step.zero q6
                                       let q10 := Tropic.Op.sub q6 q8 q9
                                       let q11 := ht z B
                                       let q12 := x + q11 - y
                                       let q13 := ht z A
                                       let q14 : (Hy ℝ) := hnatCast q2.n
                                       let q15 := Tropic.Op.sub q6 (ht z (A + B)) (max q13 q11 + 1 / q14)
                                       let q16 := Tropic.Step.one q6
                                       let q17 := x + q13 - y
                                       let q18 : (Hy ℝ) := hnatCast q2.T
                                       let q19 := q18 ^ 4
                                       let q20 : (Tropic.Basis q6) := { base := 41, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => x) (Tropic.fork q6 1 (fun h => ht z (A + B)) fun h => q4))
                                                                          (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q7) fun h => y) (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q8 q7) fun h => q8))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                                                          (Tropic.fork q6 7 (fun h => q10) fun h => q9) (Tropic.fork q6 9 (fun h => q11) fun h => x + q11)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q12) fun h =>
                                                                          Tropic.Op.sub q6 (max q12 0) q12) (Tropic.fork q6 13 (fun h => max q12 0) fun h => Tropic.Op.sub q6 (max q13 q11) q11)))) (Tropic.fork q6 21 (Tropic.fork q6 17
                                         (Tropic.fork q6 15 (fun h => max q13 q11) (Tropic.fork q6 16 (fun h => 1 / q14) fun h => Tropic.Op.inv q6 q14)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => max q13 q11 + 1 / q14) fun h => q15)
                                         (Tropic.fork q6 20 (fun h => q16) fun h => q13))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => x + q13) fun h => q17) (Tropic.fork q6 24 (fun h => Tropic.Op.sub q6
                                         (max q17 0) q17) fun h => max q17 0)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => Tropic.Op.sub q6 (max q13 q11) q13) fun h => q19) (Tropic.fork q6 28 (fun h => q14) fun h => q18)))) }
                                       have q21 := Tropic.spot_intro q6 q20 1 (ht z (A + B)) 41 rfl rfl
                                       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 0 x 41 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro q6 q20 2 q4 41 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q4)
                                       have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 3 q7 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 y 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q4 41 rfl rfl) (Tropic.Op.subRow q6 q4 y)
                                       have q24 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q23)
                                       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q10 _ (@Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) q9 _ (@Tropic.spot_intro q6 q20 8 q9 41 rfl rfl) q8 _
                                         (@Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 x _ (Tropic.spot_intro q6 q20 0 x 41 rfl rfl) q11 _
                                         (@Tropic.spot_intro q6 q20 9 q11 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 10 _ 41 rfl rfl) rfl))
                                       have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 5 _ 41 rfl rfl) q7 _ (Tropic.spot_intro q6 q20 3 q7 41 rfl rfl) q8 _
                                         (@Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)) _ q25
                                       have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 11 q12 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 y 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 (x + q11) 41 rfl rfl)
                                         (Tropic.Op.subRow q6 (x + q11) y)
                                       have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 12 _ 41 rfl rfl) q12 _ (Tropic.spot_intro q6 q20 11 q12 41 rfl rfl) _ _
                                         (@Tropic.spot_intro q6 q20 13 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ q12))) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 14 _ 41 rfl rfl) q11 _
                                         (@Tropic.spot_intro q6 q20 9 q11 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 15 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ q11))
                                       have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 q20 _ _ (@Tropic.spot_intro q6 q20 16 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 17 _ 41 rfl rfl) 1 1 (@Tropic.Op.scaleMul q6 q16 _ _ 1 1
                                         (@Tropic.Op.divRow q6 q16 q14) (@Tropic.Op.oneRow q6)))
                                       have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 15 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 16 _ 41 rfl rfl) _ _
                                         (@Tropic.spot_intro q6 q20 18 _ 41 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q20 q15 _ (@Tropic.spot_intro q6 q20 19 q15 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 18 _ 41 rfl rfl) _ _ q21
                                         (@Tropic.Op.subRow q6 _ _)))
                                       have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28) _ q30
                                       have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26) _ q31
                                       have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                       have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q20 8 q9 41 rfl rfl) q33
                                       have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q32) (Tropic.Pack.spot (Nat.pow 41 8)) q34
                                       have q37 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q10 _ (@Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 8 q9 41 rfl rfl) q8 _
                                         (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
                                       have q38 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q20 8 q9 41 rfl rfl) rfl
                                       have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q16) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                       have q44 := Tropic.Step.cmp_link q6 q3 (Scale.v q2.G) q16 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q43)
                                       let q54 := Tropic.Step.two q6
                                       have q58 := Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q6 q20 8 q9 41 rfl rfl) rfl
                                       have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q10 _ (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 8 q9 41 rfl rfl) q8 _
                                         (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 x _ (Tropic.spot_intro q6 q20 0 x 41 rfl rfl) q13 _
                                         (@Tropic.spot_intro q6 q20 21 q13 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 22 _ 41 rfl rfl) rfl))
                                       have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 5 _ 41 rfl rfl) q7 _ (Tropic.spot_intro q6 q20 3 q7 41 rfl rfl) q8 _
                                         (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)) _ q71
                                       have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 23 q17 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 y 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 22 (x + q13) 41 rfl rfl)
                                         (Tropic.Op.subRow q6 (x + q13) y)
                                       have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 24 _ 41 rfl rfl) q17 _ (Tropic.spot_intro q6 q20 23 q17 41 rfl rfl) _ _
                                         (@Tropic.spot_intro q6 q20 25 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ q17))) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 26 _ 41 rfl rfl) q13 _
                                         (@Tropic.spot_intro q6 q20 21 q13 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 15 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ q13))
                                       have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q73 _ q74) _ q30
                                       have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q72) _ q75
                                       have q77 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q76) (Tropic.Pack.spot (Nat.pow 41 8)) q34
                                       have q84 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q20 24 _ 41 rfl rfl) (Tropic.Op.maxX q6 q17 q9)
                                       have q89 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q18 q16) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                                       have q91 := fun (q88 : Tropic.Good q6 false false q19) => have q90 := (@Iff.mp (Tropic.Good q6 false false q19) (Tropic.Good q6 false false q18) (Tropic.Step.pow_zero_link q6 q18 q19 3 rfl) q88 :);
                                         (Tropic.Step.cmp_z _ _ _ _ q89 q90 :)
                                       have q92 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 20 q16 41 rfl rfl)
                                       have q93 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q92) 5
                                       have q94 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q14 q19) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                       have q95 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q20 28 q14 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 17 _ 41 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q94)
                                       have q96 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q95)
                                       have q98 := Tropic.Mag.ofUnit _ _ q3 _ (@Tropic.Mag.negUnit q6 q20 _ (@Tropic.Mag.ofPow q6 q20 q18 _ (@Tropic.spot_intro q6 q20 29 q18 41 rfl rfl) q19 _
                                         (Tropic.spot_intro q6 q20 27 q19 41 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q6 q3 q18 q16 q89)))
                                       have q99 := Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.times q6 q20 q3 _ (@Tropic.Mag.strong q6 q20 q3 q3 q16 _ (Tropic.spot_intro q6 q20 20 q16 41 rfl rfl) q18 _
                                         (@Tropic.spot_intro q6 q20 29 q18 41 rfl rfl) q89 q44) 4)
                                       have q104 := @Iff.mp _ (Tropic.Good q6 true true q15) (@Tropic.Op.leSub q6 _ _) (ht_add z A B)
                                       have q105 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q20 19 q15 41 rfl rfl) q104
                                       have q119 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q20 12 _ 41 rfl rfl) (Tropic.Op.maxX q6 q12 q9)
                                       have q123 := fun (q1 : ¬AlmostLE q3 q4 y) => have q42 := (fun (q41 : ¬Tropic.Cmp q6 q3 q16 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q45 := (Tropic.Step.cmp_link _ _ _ _
                                         (byContradiction q42) q44 :); have q47 := (fun (q36 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => have q39 := (Tropic.Lin.ofGood _ _ false q8 false _ _
                                         (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) (Tropic.Op.maxComp q6 q7 q9 q36) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 8)) q38 (Tropic.Pack.spot (Nat.pow 41 7)) q39 :);
                                         (Tropic.Lin.finish q6 q20 false q8 false (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot
                                         (Nat.pow 41 7)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q6 q20 _ 41 rfl rfl) q45 :) :); have q48 := (Tropic.Step.of_zero _ _ true (byContradiction q47) :);
                                         have q49 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q20 5 _ 41 rfl rfl) q48 :); have q53 := (fun (q51 : Tropic.Good q6 false false q10) => Tropic.Lin.finish q6 q20 false q8 false
                                         (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7))
                                         (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 7))))
                                         (@Tropic.Lin.plus q6 q20 _ q8 _ q37 _ (@Tropic.Lin.plus q6 q20 _ q8 _ q38 _ (@Tropic.Lin.ofGood q6 q20 _ q8 _ q10 _ (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) q51))) 0
                                         (@Tropic.checked q6 q20 _ 41 rfl rfl) q45 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 20 q16 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl)
                                         (byContradiction q42) q44 (Tropic.Mag.rootMark q6 q3) :); have q63 := (fun (q57 : ¬Tropic.Cmp q6 q54 q8 q10) => have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                         (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) q57 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) q58 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 41 7))) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q8 _ (@Tropic.Lin.radd q6 q20 q10 _ (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) q9 _
                                         (Tropic.spot_intro q6 q20 8 q9 41 rfl rfl) q8 _ (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _ q60 :); (Tropic.Lin.finish q6 q20 false q8 true (Tropic.Pack.spot
                                         (Nat.pow 41 6)) (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))) q61 0
                                         (@Tropic.checked q6 q20 _ 41 rfl rfl) q45 :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl)
                                         (byContradiction q63) q45 (Tropic.Mag.twoMark q6 q3) :); have q67 := (fun (q50 : Tropic.Promo q6 true q10 (max q12 0)) => have q55 := (Tropic.Step.cmp_link _ q54 _ _
                                         (@Tropic.Step.promo_cmp q6 q10 _ _ q50) q53 :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.weak q6 q20 q3 q54 q10 _ (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) _ _
                                         (@Tropic.spot_intro q6 q20 13 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q6 q10 _ _ q50) q53 (Tropic.Mag.twoMark q6 q3)) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (@Tropic.spot_intro q6 q20 13 _ 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 20 q16 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@covers z x y B j)) q55 _ (Tropic.Mag.plus _ _ _ _ q56 _ q65)
                                         (@Tropic.checked q6 q20 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 41 rfl rfl) q67 :);
                                         have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))) q68 :); have q81 := (fun
                                         (q78 : Tropic.Promo q6 true q10 (max q17 0)) => have q79 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q6 q20 q3 _ (@Tropic.Mag.weak q6 q20 q3 q54 q10 _
                                         (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 25 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q6 q10 _ _ q78) q53 (Tropic.Mag.twoMark q6 q3)) _ q64) :);
                                         have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q20 25 _ 41 rfl rfl) _ _ (Tropic.spot_intro q6 q20 20 q16 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@covers z x y A h))
                                         (@Tropic.Step.cmp_link q6 q54 q10 _ (@Tropic.Step.promo_cmp q6 q10 _ _ q78) q53) _ q79 (@Tropic.checked q6 q20 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :);
                                         have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q20 25 _ 41 rfl rfl) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) q49
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 25))) q82 :); have q97 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q56 _ q96) :); have q102 := (fun (q87 : Tropic.Cmp q6 q54 q10
                                         (Tropic.Op.inv q6 q14)) => have q100 := (Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.plus q6 q20 q3 _ (@Tropic.Mag.weak q6 q20 q3 q54 q10 _ (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) _ _
                                         (@Tropic.spot_intro q6 q20 17 _ 41 rfl rfl) q87 q53 (Tropic.Mag.twoMark q6 q3)) _ q64) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 27 q19 41 rfl rfl) _ _
                                         (Tropic.spot_intro q6 q20 28 q14 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q91 _ (Tropic.Mag.plus _ _ _ _ q97 _ q100) (@Tropic.checked q6 q20 _ 41 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q20 17 _ 41 rfl rfl) q102 :); have q106 := (Tropic.Lin.plus q6 q20 true q10
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))) q105 :); have q113 := (fun (q108 : Tropic.Good q6 true true q10) =>
                                         have q109 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q108 :); have q110 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) q109 :);
                                         have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 8)) q38 (Tropic.Pack.spot (Nat.pow 41 7)) q110 :); (Tropic.Lin.finish q6 q20 false q8 false (Tropic.Pack.spot (Nat.pow 41 6))
                                         (Tropic.spot_intro q6 q20 6 q8 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q111) 0
                                         (@Tropic.checked q6 q20 _ 41 rfl rfl) q45 :) :); have q115 := (fun (q70 : ¬Tropic.Cmp q6 q54 q10 (Tropic.Op.sub q6 (max q13 q11) q13)) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                         (@Tropic.spot_intro q6 q20 26 _ 41 rfl rfl) q70 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 24)) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 26))) q85 :);
                                         have q107 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q77 _ q83) _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q106) :); (Tropic.Lin.finish q6 q20 true q10 true (Tropic.Pack.spot (Nat.pow 41 7))
                                         (Tropic.spot_intro q6 q20 7 q10 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5))
                                         (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7))
                                         (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot
                                         (Nat.pow 41 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 23))
                                         (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 24))
                                         (Tropic.Pack.spot (Nat.pow 41 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 26)) (Tropic.Pack.spot (Nat.pow 41 21)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 16)) 1) (Tropic.Pack.swap
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 17)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 16)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 41 1)))))))) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 25)))))
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))))) q107 0 (@Tropic.checked q6 q20 _ 41 rfl rfl) q113 :) :); have q116 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q115) q53 :);
                                         have q117 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q6 q13 q11 q116) :); have q118 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q20 14 _ 41 rfl rfl) q117 :);
                                         have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 12)) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))) q118 :); have q121 := (Tropic.Lin.plus _ _ _ _ _
                                         (Tropic.Lin.plus _ _ _ _ _ q35 _ q69) _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q106) :);
                                         (Tropic.Lin.finish q6 q20 true q10 true (Tropic.Pack.spot (Nat.pow 41 7)) (@Tropic.spot_intro _ _ 7 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 17)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))))))) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))))) q121 0
                                            (@Tropic.checked q6 q20 _ 41 rfl rfl) q113 :)
                                       exact byContradiction q123)⟩

theorem Pass.mul {x y w A B} (h : z.Pass y w A) (j : z.Pass x y B) : z.Pass x w (A*B) :=
  ⟨j.left, h.right, h.ok.mul j.ok, by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := Scale.v z.sharp
                                       have q3 := Settings.finite z.toSettings
                                       let q4 := x + ht z (A * B)
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 := q4 - w
                                       let q9 := max q8 0
                                       let q10 := Tropic.Step.zero q7
                                       let q11 := Tropic.Op.sub q7 q9 q10
                                       let q12 := x + ht z B - y
                                       let q13 := max q12 0
                                       let q14 := Tropic.Step.one q7
                                       let q15 := y + ht z A - w
                                       let q16 := Tropic.Op.sub q7 (ht z (A * B)) (ht z A + ht z B)
                                       let q17 : (Tropic.Basis q7) := { base := 45, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q14) (Tropic.fork q7 2 (fun h => q9)
                                                                          (Tropic.fork q7 3 (fun h => q11) fun h => x))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => ht z (A * B)) (Tropic.fork q7 6 (fun h => q4) fun h => q8))
                                                                          (Tropic.fork q7 8 (fun h => w) (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 q9 q8) fun h => q10)))) (Tropic.fork q7 16 (Tropic.fork q7 13 (Tropic.fork q7 11 (fun h =>
                                         y) (Tropic.fork q7 12 (fun h => ht z A) fun h => y + ht z A)) (Tropic.fork q7 14 (fun h => q15) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (max q15 0) q15) fun h => max q15 0))) (Tropic.fork q7 19
                                         (Tropic.fork q7 17 (fun h => ht z B) (Tropic.fork q7 18 (fun h => x + ht z B) fun h => q12)) (Tropic.fork q7 20 (fun h => Tropic.Op.sub q7 q13 q12) (Tropic.fork q7 21 (fun h => ht z A + ht z B)
                                         fun h => q16)))) }
                                       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 7 q8 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 8 w 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 6 q4 45 rfl rfl) (Tropic.Op.subRow q7 q4 w)
                                       have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q17 9 _ 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 7 q8 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
                                       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ x _ (@Tropic.spot_intro q7 _ 4 x 45 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 45 rfl rfl) q4 _
                                         (@Tropic.spot_intro q7 _ 6 q4 45 rfl rfl) rfl) _ q20
                                       have q22 := Tropic.spot_intro q7 q17 13 (y + ht z A) 45 rfl rfl
                                       have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 14 q15 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 8 w 45 rfl rfl) _ _ q22 (Tropic.Op.subRow q7 (y + ht z A) w)
                                       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 y _ (@Tropic.spot_intro q7 q17 11 y 45 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 12 _ 45 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q17 13 _ 45 rfl rfl) rfl)) _ q23
                                       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q11 _ (@Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) q10 _ (@Tropic.spot_intro q7 q17 10 q10 45 rfl rfl) q9 _
                                         (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ q24
                                       have q26 := Tropic.spot_intro q7 q17 18 (x + ht z B) 45 rfl rfl
                                       have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 19 q12 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 11 y 45 rfl rfl) _ _ q26 (Tropic.Op.subRow q7 (x + ht z B) y)
                                       have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 x _ (@Tropic.spot_intro q7 q17 4 x 45 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 17 _ 45 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q17 18 _ 45 rfl rfl) rfl)) _ q27
                                       have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 15 _ 45 rfl rfl) q15 _ (Tropic.spot_intro q7 q17 14 q15 45 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q17 16 _ 45 rfl rfl) (@Tropic.Op.subRow q7 _ q15))) _ q28
                                       have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 20 _ 45 rfl rfl) q12 _ (Tropic.spot_intro q7 q17 19 q12 45 rfl rfl) q13 _
                                         (@Tropic.spot_intro q7 q17 0 q13 45 rfl rfl) (@Tropic.Op.subRow q7 q13 q12))) _ (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 12 _ 45 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q17 17 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 21 _ 45 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q17 q16 _ (@Tropic.spot_intro q7 q17 22 q16 45 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q17 21 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 45 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                                       have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
                                       have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q10)
                                       have q33 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q17 10 q10 45 rfl rfl) q32
                                       have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q31) (Tropic.Pack.spot (Nat.pow 45 10)) q33
                                       have q36 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q11 _ (@Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) q10 _
                                         (Tropic.spot_intro q7 q17 10 q10 45 rfl rfl) q9 _ (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                                       have q37 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q17 10 q10 45 rfl rfl) rfl
                                       have q42 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v z.h) (Scale.v z.G) q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                       have q43 := Tropic.Step.cmp_link q7 q2 (Scale.v z.G) q14 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q42)
                                       let q53 := Tropic.Step.two q7
                                       have q59 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 10)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 45 2)) 1))) 45 rfl rfl
                                       have q69 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q17 15 _ 45 rfl rfl) (Tropic.Op.maxX q7 q15 q10)
                                       have q71 := Tropic.Op.leSub q7 (ht z (A * B)) (ht z A + ht z B)
                                       have q72 := @Iff.mp _ (Tropic.Good q7 true true q16) q71 (ht_mul z A B)
                                       have q73 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q17 22 q16 45 rfl rfl) q72
                                       have q74 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q17 20 _ 45 rfl rfl) (Tropic.Op.maxX q7 q12 q10)
                                       have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 20)) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q73
                                       have q86 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q14 q13) (@Iff.refl _) (covers j)
                                       have q88 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))))) 45 rfl rfl
                                       have q90 := fun (q1 : ¬AlmostLE q2 q4 w) => have q41 := (fun (q40 : ¬Tropic.Cmp q7 q2 q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
                                         (byContradiction q41) q43 :); have q46 := (fun (q35 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => have q38 := (Tropic.Lin.ofGood _ _ false q9 false _ _
                                         (Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) (Tropic.Op.maxComp q7 q8 q10 q35) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q37 (Tropic.Pack.spot (Nat.pow 45 3)) q38 :);
                                         (Tropic.Lin.finish q7 q17 false q9 false (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot
                                         (Nat.pow 45 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q7 q17 _ 45 rfl rfl) q44 :) :); have q47 := (Tropic.Step.of_zero _ _ true (byContradiction q46) :);
                                         have q48 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q7 q17 9 _ 45 rfl rfl) q47 :); have q52 := (fun (q50 : Tropic.Good q7 false false q11) => Tropic.Lin.finish q7 q17 false q9 false
                                         (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3))
                                         (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 3))))
                                         (@Tropic.Lin.plus q7 q17 _ q9 _ q36 _ (@Tropic.Lin.plus q7 q17 _ q9 _ q37 _ (@Tropic.Lin.ofGood q7 q17 _ q9 _ q11 _ (Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) q50))) 0
                                         (@Tropic.checked q7 q17 _ 45 rfl rfl) q44 :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q14 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl)
                                         (byContradiction q41) q43 (Tropic.Mag.rootMark q7 q2) :); have q61 := (fun (q56 : ¬Tropic.Cmp q7 q53 q9 q11) => have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                         (Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q37 (Tropic.Pack.spot (Nat.pow 45 3)) q57 :);
                                         (Tropic.Lin.finish q7 q17 false q9 false (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot
                                         (Nat.pow 45 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q58) 0 q59 q44 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) (byContradiction q61) q44 (Tropic.Mag.twoMark q7 q2) :); have q65 := (fun (q49 : Tropic.Promo q7 true q11 (max q15 0)) =>
                                         have q54 := (Tropic.Step.cmp_link _ q53 _ _ (@Tropic.Step.promo_cmp q7 q11 _ _ q49) q52 :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q17 q2 q53 q11 _
                                         (Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 16 _ 45 rfl rfl) (@Tropic.Step.promo_cmp q7 q11 _ _ q49) q52 (@Tropic.Mag.twoMark q7 q2)) _ q62 :);
                                         have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q17 16 _ 45 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q14 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@covers z y w A h)) q54 _
                                         (Tropic.Mag.plus _ _ _ _ q55 _ q63) (@Tropic.checked q7 q17 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (@Tropic.spot_intro q7 q17 16 _ 45 rfl rfl) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) q48 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 45 16))) q66 :); have q82 := (fun (q77 : Tropic.Good q7 true true q11) => have q78 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7 q8 q10) q77 :);
                                         have q79 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q37 (Tropic.Pack.spot
                                         (Nat.pow 45 3)) q79 :); (Tropic.Lin.finish q7 q17 false q9 false (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q7 q17 2 q9 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10))
                                         (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q80) 0 q59 q44 :) :); have q84 := (fun (q5 : ¬Tropic.Promo q7 true q11 q13) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q17 0 q13 45 rfl rfl) q5 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q68 :);
                                         have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q67) _ (Tropic.Lin.plus _ _ _ _ _ q70 _ q75) :); (Tropic.Lin.finish q7 q17 true q11 true (Tropic.Pack.spot (Nat.pow 45 3))
                                         (@Tropic.spot_intro q7 _ 3 q11 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9))
                                         (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3))
                                         (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11))
                                         (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 8)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
                                         (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4))
                                         (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 19)) (Tropic.Pack.spot (Nat.pow 45 11)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 45 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 45 5)))))))) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))))
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 45 22)))))) q76 0 (@Tropic.checked q7 q17 _ 45 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q84) :);
                                         have q87 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q7 q17 q2 _ (@Tropic.Mag.weak q7 q17 q2 q53 q11 _ (Tropic.spot_intro q7 q17 3 q11 45 rfl rfl) q13 _
                                         (Tropic.spot_intro q7 q17 0 q13 45 rfl rfl) q85 q52 (Tropic.Mag.twoMark q7 q2)) _ q62) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q13 45 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q17 1 q14 45 rfl rfl) q86 (Tropic.Step.cmp_link _ q53 _ _ q85 q52) _ q87 q88 :); (Tropic.Mag.finish _ _ q89 :)
                                       exact byContradiction q90)⟩

theorem Width.pass {x y} (h : z.Width x) (j : z.Width y) (he : x ≤ₐ[z.sharp.v] y) :
    z.Pass x y 1 :=
  ⟨h, j, z.ok_one, by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := z.toSettings
                       let q3 := x + ht z 1 - y
                       let q4 := max q3 0
                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                       let q7 := Tropic.Step.zero q6
                       let q8 := Tropic.Op.sub q6 q4 q7
                       let q9 := Tropic.Step.one q6
                       let q10 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q4)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4
                                                          (fun h => ht z 1) fun h => x + ht z 1))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => y) fun h => Tropic.Op.sub q6 q4 q3)) (Tropic.fork q6 10
                         (Tropic.fork q6 9 (fun h => x - y) fun h => Tropic.Op.sub q6 (max (x - y) 0) (x - y)) (Tropic.fork q6 11 (fun h => max (x - y) 0) fun h => q9))) }
                       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 25 rfl rfl) (Tropic.Op.subRow q6 q4 q7)
                       have q12 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q11)
                       have q13 := Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q10 1 q7 25 rfl rfl) rfl
                       let q15 := Tropic.Step.two q6
                       have q16 := Tropic.spot_intro q6 q10 11 (max (x - y) 0) 25 rfl rfl
                       have q18 := Tropic.spot_intro q6 q10 5 (x + ht z 1) 25 rfl rfl
                       have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 3 x 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 (ht z 1) 25 rfl rfl) _ _ q18 rfl
                       have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q3 _ (@Tropic.spot_intro q6 q10 6 q3 25 rfl rfl) y _ (@Tropic.spot_intro q6 q10 7 y 25 rfl rfl) _ _ q18
                         (@Tropic.Op.subRow q6 _ y))) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 8 _ 25 rfl rfl) q3 _ (@Tropic.spot_intro q6 q10 6 q3 25 rfl rfl) q4 _ (Tropic.spot_intro q6 q10 2 q4 25 rfl rfl)
                         (@Tropic.Op.subRow q6 q4 q3))
                       have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 9 (x - y) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 y 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 x 25 rfl rfl) (Tropic.Op.subRow q6 x y)
                       have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 9 (x - y) 25 rfl rfl) _ _ q16
                         (@Tropic.Op.subRow q6 _ _)))
                       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q22
                       have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q23
                       have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
                       have q26 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q10 1 q7 25 rfl rfl) q25
                       have q27 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q10 4 (ht z 1) 25 rfl rfl) (Tropic.Step.of_zero q6 (ht z 1) true (ht_one z))
                       have q28 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q27
                       have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q24) _ q28
                       have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                       have q34 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q33)
                       have q40 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q10 10 _ 25 rfl rfl) (Tropic.Op.maxX q6 (x - y) q7)
                       have q57 := fun (q1 : ¬AlmostLE (Scale.v q2.sharp) (x + ht z 1) y) => have q32 := (fun (q31 : ¬Tropic.Cmp q6 (Scale.v q2.sharp) q9 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
                         have q35 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q32) q34 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 12 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 25 rfl rfl)
                         (byContradiction q32) q34 (Tropic.Mag.rootMark q6 (Scale.v q2.sharp)) :); have q53 := (fun (q14 : Tropic.Cmp q6 q15 q4 q8) => have q37 := (fun (q30 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 q3)) =>
                         Tropic.Step.cmp_link _ _ _ _ q14 q35 (Tropic.Op.maxComp q6 q3 q7 q30) :); have q38 := (Tropic.Step.of_zero _ _ true (byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                         (@Tropic.spot_intro q6 q10 8 _ 25 rfl rfl) q38 :); have q45 := (fun (q43 : Tropic.Good q6 true true q8) => have q44 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q6 q3 q7) q43 :);
                         (Tropic.Step.cmp_link _ _ _ _ q14 q35 q44 :) :); have q47 := (fun (q17 : ¬Tropic.Promo q6 true q8 (max (x - y) 0)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q17) (Tropic.Pack.spot (Nat.pow 25 10)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q39 _ q41 :);
                         (Tropic.Lin.finish q6 q10 true q8 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q6 q10 0 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                         (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1)))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))))
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q42) 0 (@Tropic.checked q6 q10 _ 25 rfl rfl) q45 :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _
                         (byContradiction q47) :); have q49 := (Tropic.Step.cmp_link _ q15 _ _ q48 (Tropic.Step.cmp_link _ _ _ _ q14 q35) :); have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q6 q10 _ _
                         (@Tropic.Mag.weak q6 q10 _ q15 q4 _ (Tropic.spot_intro q6 q10 2 q4 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q10 0 q8 25 rfl rfl) q14 q35 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q15 q8 _
                         (Tropic.spot_intro q6 q10 0 q8 25 rfl rfl) _ _ q16 q48 (Tropic.Step.cmp_link _ _ _ _ q14 q35) (@Tropic.Mag.twoMark q6 _))) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
                         (Tropic.spot_intro q6 q10 12 q9 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) he) q49 _ q51 (@Tropic.checked q6 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                         (Tropic.spot_intro q6 q10 0 q8 25 rfl rfl) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) q13 (Tropic.Pack.spot (Nat.pow 25 0)) q54 :);
                         (Tropic.Lin.finish q6 q10 false q4 false (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 0))))
                            (Tropic.Lin.plus _ _ _ _ _ q12 _ q55) 0 (@Tropic.checked q6 q10 _ 25 rfl rfl) q35 :)
                       exact byContradiction q57)⟩

theorem Width.diag {x} (h : z.Width x) : z.Pass x x 1 :=
  h.pass h (by (set_option backward.isDefEq.respectTransparency false in
                let q2 := z.toSettings
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := x - x
                let q6 := max q5 0
                let q7 := Tropic.Op.sub q4 q6 q5
                let q8 := Tropic.Step.zero q4
                let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x) fun h => q7)) (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h =>
                  Tropic.Op.sub q4 q6 q8) fun h => q8)) }
                have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q9 4 _ 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) (Tropic.Op.subRow q4 q6 q8)
                have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 x 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 x 13 rfl rfl) (Tropic.Op.subRow q4 x x)
                have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q12)
                have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q8)
                have q16 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) q15
                let q21 := Tropic.Step.one q4
                have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q21) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                have q24 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar q21 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q23)
                have q37 := fun (q1 : ¬AlmostLE (Scale.v q2.sharp) x x) => have q22 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v q2.sharp) q21 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                  (byContradiction q22) q24 :); have q27 := (fun (q17 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q7) => have q18 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q9 2 q7 13 rfl rfl) q17 :);
                  have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q6 _ (@Tropic.Lin.rzPlus q4 q9 _ (@Tropic.Lin.rzNeg q4 q9 _ q13) _ q10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q18 :);
                  (Tropic.Lin.finish q4 q9 false q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q19 0 (@Tropic.checked q4 q9 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
                  (byContradiction q27) q25 :); have q29 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q6 q8) true (Tropic.Op.maxComp q4 q5 q8 q28) :); have q30 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                  (@Tropic.spot_intro q4 q9 4 _ 13 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q30 :); have q35 := (fun
                  (q32 : Tropic.Good q4 true true q7) => have q33 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q4 q5 q8) q32 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q27) q25 q33 :) :);
                  (Tropic.Lin.finish q4 q9 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                     (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                     (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q31) 0
                     (@Tropic.checked q4 q9 _ 13 rfl rfl) q35 :)
                exact byContradiction q37))

variable (z)

theorem ok_scalar {x} (hx : NF.Whole x) : z.OK (z.scalar x) := by
  (suffices q0 : ∀ (capture : StationField), ∀ {x5 : capture.K}, (IsIntegral ℤ x5) → ∀ (x7 : Type), @Integral capture.K x7 x7 _ (x5 • 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q15 := z.L
      let q20 := NF.mat q4 q15 q15
      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q32 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).K) (q7 : Rep q5.stage x q6) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.K) (NF.K q4) _ x _ q6 q8 q7 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q9 :); have q31 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), IsIntegral ℤ (q6 (q11.run i))) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q29 := (fun
        (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q15 q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q15 _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q15 _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q4 q15) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q15 _ q13 (@Transfer.Prog.models_empty q11.stage) q14) (Rep.reidx (Rep.reidx q3 q5) q11)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q4) _ x _ (fun i => q6 (q11.run i)) q18
        (Rep.reidx q7 q11) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q20 _ 1 _ (fun i => 1) q21 q19 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q4 q15 q15 x 1) _ q22 :); have q24 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q20 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4) q15) q15) (scalar z x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run i))⟩, q13 i⟩, q13 i⟩) (fun i => q6 (q11.run i) • 1) q18 q23 :); have q25 := (Transfer.Prog.tr_readProp _
        (fun ρ => Integral ρ.2) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ (q12 q26) (q13 q26) :); (Transfer.doneBase q11.stage _ (Transfer.finish (OK z (scalar z x)) _ q25 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q11.stage (Type 1) Type) q29 :) :); (Transfer.dischargeProof _ _ _ hx _ q10 q31 :) :); (Transfer.discharge _ _ (NF.K q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q34 :)
      exact Transfer.doneClose _ _ q36); clear x hx; intro capture x hx capture); exact integral_one.smul hx

theorem ht_scalar (x) : z.ht (z.scalar x) ≤ NF.home x / z.n := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x6 : StationField), ∀ (x7 : x6.K), ∀ (x8 : ℕ), @LE.le ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@rowHt x6.K capture capture _ (x7 • 1)) (Nat.cast x8)) (house x7 / Nat.cast x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := z.k
      let q16 := scalar z x
      let q17 : (Hy ℝ) := hnatCast z.n
      have q18 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht q16) q17
      let q23 := NF.mat q10 q4 q4
      have q34 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.home x) q17
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q51 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q49 := (fun (q8 : ShelfModel.Sample → StationField)
        (q9 : Rep q6.stage q10 q8) => have q47 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → (q8 (q11.run i)).K) (q13 : Rep q11.stage x q12) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q10 _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run
        (q11.run i))) q19 (Rep.reidx (Rep.reidx q3 q6) q11) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q11.run i))) q20 (Rep.reidx (Rep.reidx q3 q6) q11) :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q10 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q11.stage)
        (Rep.reidx (Rep.reidx q3 q6) q11)) (Rep.reidx q9 q11)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q10) _ x _ q12 q21 q13 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q23 _ 1 _ (fun i => 1) q24 q22 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q10 q4 q4 x 1) _ q25 :); have q27 := (@Transfer.Prog.models_push q11.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q10) q4) q4) q16 (fun i => ⟨⟨⟨PUnit.unit, q8 (q11.run i)⟩, q2
        (q6.run (q11.run i))⟩, q2 (q6.run (q11.run i))⟩) (fun i => q12 i • 1) q21 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q10 q4 q4 q16) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (NF.ht q16) _ (fun (i : ShelfModel.Sample) => @rowHt ((q8 (q11.run i)).K) (q2 (q6.run (q11.run i))) (q2 (q6.run (q11.run i))) _ (q12 i • 1)) (@Transfer.Prog.models_empty q11.stage) q28 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (NF.K q10) _ x _ q12 q19 q13 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.home._proof_1 q10 x) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (NF.home x) _ (fun i => house (q12 i)) (@Transfer.Prog.models_empty q11.stage) q36 :); have q45 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11.stage z.n q14) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ q14 (@Transfer.Prog.models_empty q11.stage) q15 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q17 _ (fun i => Nat.cast (q14 i)) q29 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ht z q16) _ (fun (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _ (@rowHt ((q8 (q11.run i)).K) (q2 (q6.run
        (q11.run i))) (q2 (q6.run (q11.run i))) _ (q12 i • 1)) (Nat.cast (q14 i))) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q17 _ (fun i => Nat.cast (q14 i)) q37 q31 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.home x / q17) _ (fun i => house (q12 i) / Nat.cast (q14 i)) q33
        (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q38) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q43 := (fun (q41 : ShelfModel.Sample) => q0 _ (q7 (q11.run q41)) (q8 (q11.run q41)) (q12 q41)
        (q14 q41) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q40 q43) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q45 :) :); (Transfer.discharge _ _ (NF.K q10) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q10 _ q8 (@Transfer.Prog.models_empty _) q9)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage
        (Type 1) StationField) q49 :) :); (Transfer.dischargeProof _ _ _ l _ q5 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
      exact Transfer.doneClose _ _ q54); clear x l; intro capture l capture x capture)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (rowHt_smul ..).trans (by rw [rowHt_one, add_zero])

theorem price_scalar {x} (hx : NF.Whole x) :
    z.price (z.scalar x) ≤ NF.home x / z.n :=
  (z.price_le (z.ok_scalar hx)).trans (z.ht_scalar x)

theorem price_scalar_inv {x} (hx : NF.Whole x) (h : x ≠ 0) :
    z.price (z.scalar x⁻¹) ≤ NF.home x / z.n := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x8 : StationField), ∀ {x9 : x8.K}, (IsIntegral ℤ x9) → (¬x9 = 0) → ∀ (x12 : ℕ), @LE.le ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@rowPrice x8.K capture capture _ (x9⁻¹ • 1)) (Nat.cast x12))
     (house x9 / Nat.cast x12) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := fixed StationField
      let q11 := z.k
      let q27 := scalar z x⁻¹
      let q28 : (Hy ℝ) := hnatCast z.n
      have q29 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.price q27) q28
      let q37 := NF.mat q11 q4 q4
      have q47 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.home x) q28
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q66 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q64 := (fun (q8 : ShelfModel.Sample → StationField)
        (q9 : Rep q6.stage q11 q8) => have q62 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → (q8 (q12.run i)).K) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _
        (fun i => q8 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q9 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (NF.K q11) _ x _ q13 q15 q14 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        IsIntegral ℤ ρ.2) _ _ q16 :); have q61 := (fun (q18 : Reidx q12.stage) (q19 : ∀ (i : ShelfModel.Sample), IsIntegral ℤ (q13 (q18.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q8
        (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q9 q12) q18) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElK._proof_1 q11) _ q20 :); have q22 := (Transfer.tr_eq _ _ _ _ _ _
        (Rep.reidx q14 q18) q21 :); have q59 := (fun (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), ¬q13 (q18.run (q23.run i)) = 0) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q8
        (q12.run (q18.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q12) q18) q23) :); have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q18) q23 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q18.run (q23.run i))))) q30 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q12.run (q18.run (q23.run i))))) q32 q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instInvElK._proof_1 q11 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q30
        (@Rep.reidx _ _ _ x _ (Rep.reidx q14 q18) q23)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q11) _ (x⁻¹) _ (fun i => (q13 (q18.run (q23.run i)))⁻¹) q33 q34 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q11 q4) _ (@Transfer.Prog.models_push _ _ _ q10 _ q11 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q23.stage) q31)
        (Rep.reidx (Rep.reidx (Rep.reidx q9 q12) q18) q23)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q37 _ 1 _ (fun i => 1) q35 q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q11 q4 q4 (x⁻¹) 1) _ q38 :); have q40 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q37 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q10 Transfer.Prog.empty q11) q4) q4) q27 (fun i => ⟨⟨⟨PUnit.unit, q8 (q12.run (q18.run (q23.run i)))⟩, q2 (q6.run (q12.run (q18.run (q23.run i))))⟩, q2 (q6.run (q12.run (q18.run (q23.run i))))⟩) (fun i => (q13 (q18.run
        (q23.run i)))⁻¹ • 1) q33 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.price._proof_1 q11 q4 q4 q27) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.price q27) _ (fun
        (i : ShelfModel.Sample) => @rowPrice ((q8 (q12.run (q18.run (q23.run i)))).K) (q2 (q6.run (q12.run (q18.run (q23.run i))))) (q2 (q6.run (q12.run (q18.run (q23.run i))))) _ ((q13 (q18.run (q23.run i)))⁻¹ • 1))
        (@Transfer.Prog.models_empty q23.stage) q41 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.home._proof_1 q11 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q30 (@Rep.reidx _ _ _ x _ (Rep.reidx q14 q18) q23)) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.home x) _ (fun i => house (q13 (q18.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q48 :); have q57 := (fun (q25 : ShelfModel.Sample → ℕ)
        (q26 : Rep q23.stage z.n q25) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q25 (@Transfer.Prog.models_empty q23.stage) q26 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun i => Nat.cast (q25 i)) q42 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (price z q27) _ (fun (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _ (@rowPrice ((q8 (q12.run (q18.run (q23.run i)))).K) (q2 (q6.run (q12.run (q18.run (q23.run i))))) (q2 (q6.run (q12.run (q18.run (q23.run i))))) _ ((q13 (q18.run
        (q23.run i)))⁻¹ • 1)) (Nat.cast (q25 i))) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun i => Nat.cast
        (q25 i)) q49 q44 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.home x / q28) _ (fun i => house (q13 (q18.run (q23.run i))) / Nat.cast (q25 i)) q46 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q50) :);
        have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q55 := (fun (q53 : ShelfModel.Sample) => q0 _ (q7 (q12.run (q18.run (q23.run q53)))) _ (q19 (q23.run q53)) (q24 q53) (q25 q53) :);
        (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q52 q55) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℕ) q57 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q22) q59 :) :);
        (Transfer.dischargeProof _ _ _ hx _ q17 q61 :) :); (Transfer.discharge _ _ (NF.K q11) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ q11 _ q8
        (@Transfer.Prog.models_empty _) q9)) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) StationField) q64 :) :); (Transfer.dischargeProof _ _ _ l _ q5 q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
      exact Transfer.doneClose _ _ q69); clear x hx h l; intro capture l capture x hx h capture)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Clear.rowPrice_le ⟨h, hx, ?_, le_rfl, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]; exact integral_one
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul, rowHt_one]
    exact house_nonneg _

def natMat (n : ℕˢ) := z.scalar (z.k.nn n)

theorem ok_natMat (n) : z.OK (z.natMat n) := by
  apply ok_scalar; (suffices q0 : ∀ (capture : StationField) (n : ℕ), IsIntegral ℤ (A := capture.K) (Nat.cast n) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := z.k
                       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q4 n) _
                         (@Transfer.Prog.models_push q1 _ _ _ _ n _ q5 q7 q6) :); have q9 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (NF.K q4) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                         (fixed StationField) Transfer.Prog.empty q4) (NF.nn q4 n) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Nat.cast (q5 i)) q7 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q9 :);
                         have q12 := (fun (q11 : ShelfModel.Sample) => q0 (q2 q11) (q5 q11) :); have q13 := (Transfer.finish (NF.Whole (NF.nn q4 n)) _ q10 q12 :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                         (@Transfer.tr_std q1 Type ℕ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q16 :)
                       exact Transfer.doneClose _ _ q18); clear n; intro capture n); exact isIntegral_natCast _

def logSize (n : ℕˢ) : ℝˢ := hlog n / z.n

theorem home_nn (n) : NF.home (z.k.nn n) / z.n ≤ z.logSize n := by
  (suffices q0 : ∀ (capture : StationField) (n capture_1 : ℕ), house (K := capture.K) (Nat.cast n) / Nat.cast capture_1 ≤ Real.log (Nat.cast n) / Nat.cast capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q9 := NF.nn q4 n
      let q10 := NF.home q9
      let q11 : (Hy ℝ) := hnatCast z.n
      have q12 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q10 q11
      have q22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog (hnatCast n)) q11
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q36 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q4 n) _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q5 q13 q6) :); have q15 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (NF.K q4) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty q4) q9 (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Nat.cast (q5 i)) q13 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.home._proof_1 q4 q9) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q10 _ (fun (i : ShelfModel.Sample) => house (K := (q2 i).K) (Nat.cast (q5 i))) (@Transfer.Prog.models_empty q1) q16 :); have q23 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q5 i)) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast n)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ (hlog (hnatCast n)) _ (fun i => Real.log (Nat.cast (q5 i))) (@Transfer.Prog.models_empty q1) q26 :); have q34 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q11 _ (fun i => Nat.cast (q7 i)) q17 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q10 / q11) _ (fun (i : ShelfModel.Sample) => house (K := (q2 i).K) (Nat.cast (q5 i)) / Nat.cast (q7 i))
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q11 _ (fun i => Nat.cast (q7 i)) q27 q19 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (logSize z n) _ (fun i => Real.log (Nat.cast (q5 i)) / Nat.cast (q7 i)) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q28) :); have q30 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q2 q31) (q5 q31) (q7 q31) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q38 :)
      exact Transfer.doneClose _ _ q40); clear n; intro capture n capture)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h, house_zero]
  rw [house_le]
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast h
  exact ⟨Real.log_nonneg h₁, fun σ => by rw [Real.exp_log (by positivity), map_natCast,
    Complex.norm_natCast]⟩

theorem ht_natMat (n) : z.ht (z.natMat n) ≤ z.logSize n :=
  (z.ht_scalar _).trans (z.home_nn n)

theorem price_natMat (n) : z.price (z.natMat n) ≤ z.logSize n :=
  (z.price_le (z.ok_natMat n)).trans (z.ht_natMat n)

theorem powMat_ofNat (p) (e : ℕˢ) : z.powMat p e = z.natMat (p.nat ^ e) := by
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : StationField), ∀ (x6 : Nat.Primes), ∀ (x7 : ℕ), @Eq (Matrix capture capture x5.K) (@HSMul.hSMul x5.K (Matrix capture capture x5.K) (Matrix capture capture x5.K) _ (@HPow.hPow x5.K ℤ x5.K _
     (Nat.cast x6.val) (Nat.cast x7)) 1) (@HSMul.hSMul x5.K (Matrix capture capture x5.K) (Matrix capture capture x5.K) _ (Nat.cast (x6.val ^ x7)) 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q7 := fixed StationField
      let q8 := z.k
      have q13 := powMat._proof_1 z p (hnatCast e)
      let q14 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ => Nat.cast ρ.1.2.val ^ ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ)
        (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q7 Transfer.Prog.empty q8) p) (hnatCast e)) (NF.K q8) q13
      let q25 := NF.mat q8 q4 q4
      let q28 := HPrime.nat p ^ e
      have q29 := NF.instSMulElKMat._proof_1 q8 q4 q4 (NF.nn q8 q28) 1
      have q30 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) e
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q47 := (fun (q5 : ShelfModel.Sample → StationField) (q6 : Rep q1 q8 q5) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q15 q3 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q16 q3 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q7 _ z.k _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q8 q4) _ (@Transfer.Prog.models_push q1 _ _ q7 _ q8 _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) q6) :);
        have q45 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q1 p q9) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 q20 q10 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _
        (fun i => (q9 i).val) (@Transfer.Prog.models_empty q1) q32 :); have q43 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 e q11) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q11
        (@Transfer.Prog.models_empty q1) q12 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i =>
        Nat.cast (q11 i)) q21 q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q8) _ q14 _ (fun (i : ShelfModel.Sample) => HPow.hPow (α := (q5 i).K) (β := ℤ) (Nat.cast ((q9 i).val (p := fun (p : ℕ) =>
        Nat.Prime p))) (Nat.cast (q11 i))) q17 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q25 _ 1 _ (fun i => 1) q23 q24 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q8 q4 q4 q14 1) _ q26 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q11 q33 q12 :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => (q9 i).val ^ q11 i) q15 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q34) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q8 q28) _ q35 :);
        have q37 := (@Transfer.Prog.models_push q1 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (NF.K q8) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q7 Transfer.Prog.empty q8) q4) q4) (NF.nn q8 q28)
        (fun i => ⟨⟨⟨PUnit.unit, q5 i⟩, q2 i⟩, q2 i⟩) (fun i => Nat.cast ((q9 i).val ^ q11 i)) q17 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q25 _ 1 _ (fun i => 1) q37 q24 :);
        have q39 := (Transfer.tr_eq _ _ (powMat z p (hnatCast e)) (natMat z q28) _ _ q27 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q38) :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 (q2 q40) (q5 q40) (q9 q40) (q11 q40) :);
        (Transfer.doneBase q1 _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
      exact Transfer.doneClose _ _ q51); clear p e; intro capture capture p e); simp

theorem ok_powMat (p) (e : ℕˢ) : z.OK (z.powMat p e) := by
  rw [powMat_ofNat]; exact z.ok_natMat _

theorem logSize_power (p : HPrime) (e : ℕˢ) :
    z.logSize (p.nat ^ e) = z.fare p e := by
  (suffices q0 : ∀ (p : Nat.Primes) (e capture : ℕ), Real.log (Nat.cast (p.val ^ e)) / Nat.cast capture = Int.cast (Nat.cast e) * Real.log (Nat.cast p.val) / Nat.cast capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := HPrime.nat p ^ e
      let q9 : (Hy ℝ) := hnatCast q8
      let q10 : (Hy ℝ) := hnatCast z.n
      have q11 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q9) q10
      have q12 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) e
      let q19 := fixed ℝ
      let q26 : (Hy ℝ) := hintCast (hnatCast e)
      have q27 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q26 * HPrime.log p) q10
      have q28 := @instMulHy._proof_1 ℝ Real.instMul q26 (HPrime.log p)
      have q29 := @hintCast._proof_1 ℝ Real.instIntCast (hnatCast e)
      have q34 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val)
        (@Transfer.Prog.models_empty q1) q14 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HPrime.num p) _ (fun i => Nat.cast (q2 i).val) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q15) :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q35 :); have q46 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 e q4) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ e _ q4 q15 q5 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => (q2 i).val ^ q4 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q16) :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q9 _ (fun i => Nat.cast ((q2 i).val ^ q4 i))
        (@Transfer.Prog.models_empty q1) q18 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q9) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (hlog q9) _ (fun i => Real.log (Nat.cast
        ((q2 i).val ^ q4 i))) (@Transfer.Prog.models_empty q1) q21 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt e) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q26 _ (fun i => Int.cast (Nat.cast (q4 i))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q32) :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q19 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q2 i).val)) q33 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (q26 * HPrime.log p) _ (fun i => Int.cast (Nat.cast (q4 i)) * Real.log (Nat.cast
        (q2 i).val)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q37) :); have q44 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q10 _
        (fun i => Nat.cast (q6 i)) q22 q24 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q10 _ (fun i => Nat.cast (q6 i)) q38 q24 :); have q40 := (Transfer.tr_eq _ _ (logSize z q8) (fare z p (hnatCast e)) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q25) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q39) :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 (q2 q41) (q4 q41) (q6 q41) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q48 :)
      exact Transfer.doneClose _ _ q50); clear p e; intro p e capture); rw [Nat.cast_pow, Real.log_pow, Int.cast_natCast]

theorem ht_powMat (p) (e : ℕˢ) :
    z.ht (z.powMat p e) ≤ z.fare p e := by
  rw [powMat_ofNat, ← logSize_power]
  exact z.ht_natMat _

set_option maxHeartbeats 4000000 in
theorem fare_add (p e e') : z.fare p (e+e') = z.fare p e + z.fare p e' := by
  (suffices q0 : ∀ (e e' : ℤ) (p : Nat.Primes) (capture : ℕ), Int.cast (e + e') * Real.log (Nat.cast p.val) / Nat.cast capture = Int.cast e * Real.log (Nat.cast p.val) / Nat.cast capture + Int.cast e' * Real.log
     (Nat.cast p.val) / Nat.cast capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := fixed ℝ
      let q11 : (Hy ℝ) := hintCast (e + e')
      let q12 := HPrime.log p
      let q13 : (Hy ℝ) := hnatCast z.n
      have q14 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q11 * q12) q13
      have q21 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q33 := @instAddHy._proof_1 ℝ Real.instAdd (fare z p e) (fare z p e')
      have q34 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast e * q12) q13
      have q35 := @instMulHy._proof_1 ℝ Real.instMul (hintCast e) q12
      have q42 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast e' * q12) q13
      have q43 := @instMulHy._proof_1 ℝ Real.instMul (hintCast e') q12
      have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast e) _ q15 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hintCast e) _ (fun i => Int.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q36 :); have q59 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 e' q4) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e' _ q4 q15 q5 :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd e e') _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (e + e') _ (fun i => q2 i + q4 i)
        (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (e + e')) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q11 _ (fun i => Int.cast
        (q2 i + q4 i)) (@Transfer.Prog.models_empty q1) q19 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e' _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hintCast._proof_1 ℝ Real.instIntCast e') _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hintCast e') _ (fun i => Int.cast (q4 i)) (@Transfer.Prog.models_empty q1) q45 :); have q57 := (fun
        (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (HPrime.nat._proof_1 p) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q6 i).val) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ (HPrime.num p) _ (fun i => Nat.cast (q6 i).val) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q24) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q12 _ (fun i => Real.log (Nat.cast (q6 i).val)) q20 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q11 q12) _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q11 * q12) _ (fun i => Int.cast (q2 i + q4 i) * Real.log (Nat.cast (q6 i).val)) (@Transfer.Prog.models_empty q1) q28 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ q12 _ (fun i => Real.log (Nat.cast (q6 i).val)) q37 q26 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hintCast e * q12) _ (fun i => Int.cast (q2 i) * Real.log (Nat.cast (q6 i).val))
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q12 _ (fun i => Real.log (Nat.cast (q6 i).val)) q46 q26 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hintCast e' * q12) _ (fun i => Int.cast (q4 i) * Real.log (Nat.cast (q6 i).val)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q47) :);
        have q55 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q13 _ (fun i => Nat.cast (q8 i)) q29 q31 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q13 _
        (fun i => Nat.cast (q8 i)) q39 q31 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (fare z p e) _ (fun i => Int.cast (q2 i) * Real.log (Nat.cast (q6 i).val) / Nat.cast (q8 i)) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q40) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q13 _ (fun i => Nat.cast (q8 i)) q48 q31 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (fare z p e') _
        (fun i => Int.cast (q4 i) * Real.log (Nat.cast (q6 i).val) / Nat.cast (q8 i)) q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q49) :); have q51 := (Transfer.tr_eq _ _ (fare z p (e + e')) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q32) (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q50) :); have q53 := (fun (q52 : ShelfModel.Sample) => q0 (q2 q52) (q4 q52) (q6 q52) (q8 q52) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q51 q53) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℤ) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q61 :)
      exact Transfer.doneClose _ _ q63); clear p e e'; intro e e' p capture); simp [add_mul, add_div]

theorem powMat_add (p e e') : z.powMat p (e+e') = z.powMat p e * z.powMat p e' := by
  have l := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x8 : StationField), ∀ (x9 : Nat.Primes), ∀ (x10 : ℤ), ∀ (x11 : ℤ), ∀ (x12 : Finite capture), @Eq (Matrix capture capture x8.K) (@HSMul.hSMul x8.K (Matrix capture capture x8.K)
     (Matrix capture capture x8.K) _ (Nat.cast x9.val ^ (x10 + x11)) 1) (@HMul.hMul (Matrix capture capture x8.K) (Matrix capture capture x8.K) (Matrix capture capture x8.K)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x8.K (@Fintype.ofFinite capture (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x8⟩, capture⟩, x12⟩) (@HSMul.hSMul x8.K
     (Matrix capture capture x8.K) (Matrix capture capture x8.K) _ (Nat.cast x9.val ^ x10) 1)) (@HSMul.hSMul x8.K (Matrix capture capture x8.K) (Matrix capture capture x8.K) _ (Nat.cast x9.val ^ x11) 1)))) _ _) (@HSMul.hSMul x8.K
     (Matrix capture capture x8.K) (Matrix capture capture x8.K) _ (Nat.cast x9.val ^ x10) 1) (@HSMul.hSMul x8.K (Matrix capture capture x8.K) (Matrix capture capture x8.K) _ (Nat.cast x9.val ^ x11) 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q11 := z.k
      let q21 := fun (ρ : PUnit.{1}) => StationField
      let q22 := fun (ρ : Sigma q21) => Nat.Primes
      let q23 : ((ρ : (_ : Sigma q22) × ℤ) → ρ.1.1.2.K) := fun ρ => Nat.cast ρ.1.2.val ^ ρ.2
      let q24 := Transfer.Prog.push (Sigma q21) q22 hPrimes (Transfer.Prog.push PUnit.{1} q21 (fixed StationField) Transfer.Prog.empty q11) p
      let q25 := NF.K q11
      have q26 := powMat._proof_1 z p (e + e')
      let q27 := Transfer.Prog.read ((_ : Sigma q22) × ℤ) (fun ρ => ρ.1.1.2.K) q23 (Transfer.Prog.push (Sigma q22) (fun ρ => ℤ) (fixed ℤ) q24 (e + e')) q25 q26
      let q35 := fun (ρ : (_ : (_ : Sigma q21) × Type) × Type) => ρ.1.1.2.K
      let q38 := fun (ρ : Sigma q35) => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K
      let q39 := NF.mat q11 q4 q4
      have q42 := @NF.instHMulElMatOfHFinite._proof_2 q11 q4 _ q4 (Settings.finite z.toSettings) (powMat z p e) (powMat z p e')
      let q43 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField
      have q47 := powMat._proof_1 z p e
      let q48 := Transfer.Prog.read ((_ : Sigma q22) × ℤ) (fun ρ => ρ.1.1.2.K) q23 (Transfer.Prog.push (Sigma q22) (fun ρ => ℤ) (fixed ℤ) q24 e) q25 q47
      let q53 := fun (ρ : { ρ : (_ : Sigma q43) × Type // Finite ρ.1.1.2 }) => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K
      have q55 := powMat._proof_1 z p e'
      let q56 := Transfer.Prog.read ((_ : Sigma q22) × ℤ) (fun ρ => ρ.1.1.2.K) q23 (Transfer.Prog.push (Sigma q22) (fun ρ => ℤ) (fixed ℤ) q24 e') q25 q55
      have q61 := Settings.finite z.toSettings
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q78 : (∀ (q6 : Reidx q1), (∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) → @Transfer.Need q6.stage (Transfer.charge (Transfer.charge (Transfer.charge
                                                                              (Transfer.charge ShelfModel.Stage.first (std ℤ) e') (std ℤ) e) (std Nat.Primes) p) (std StationField) q11) (@Eq (Obj.El (mat z)) (powMat z p (e + e'))
                                                                              (@Transfer.Prog.read ((ρ : Sigma q53) × Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (fun
                                                                              (ρ : (ρ : Sigma q53) × Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @HMul.hMul (Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2.K)
                                                                              (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K)
                                                                              (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.1.2
                                                                              (NF.instHMulElMatOfHFinite._proof_3 ρ)) _ _) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q53) (fun (ρ : Sigma q53) => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)
                                                                              (NF.mat q11 q4 q4) (Transfer.Prog.push { ρ : (_ : Sigma q43) × Type // Finite ρ.1.1.2 } q53 (NF.mat q11 q4 q4) (Transfer.Prog.assumeProof ((_ : Sigma q43) × Type)
                                                                              (fun (ρ : (_ : Sigma q43) × Type) => Finite ρ.1.1.2) (HFinite q4) (Transfer.Prog.push (Sigma q43) (fun (ρ : Sigma q43) => Type) (GermKit.U.standard Type)
                                                                              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q43 (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                                              (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                              (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q11) q4) q61) (powMat z p e)) (powMat z p e')) (NF.mat q11 q4 q4) q42))) := (fun (q6 : Reidx q1)
        (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => let q8 := (q6.stage :); have q18 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q8) (@Rep.reidx q1 _ _ _ q2 q3 q6))) :); have q76 := (fun (q9 : ShelfModel.Sample → StationField) (q10 : Rep q8 q11 q9) => have q74 := (fun (q12 : ShelfModel.Sample → Nat.Primes) (q13 : Rep q8 p q12) =>
        have q72 := (fun (q14 : ShelfModel.Sample → ℤ) (q15 : Rep q8 e q14) => have q70 := (fun (q16 : ShelfModel.Sample → ℤ) (q17 : Rep q8 e' q16) => have q68 := (fun (q19 : Reidx q8) (q20 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run
        (q19.run i)))) => have q28 := (Transfer.Prog.models_push _ q21 (fixed StationField) _ q11 _ (fun i => q9 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q10 q19) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q19.run i))) q28 (Rep.reidx (Rep.reidx q3 q6) q19) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run
        (q19.run i))) q29 (Rep.reidx (Rep.reidx q3 q6) q19) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ (fun i => q14 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q15 q19) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e' _ (fun i => q16 (q19.run i)) q31 (Rep.reidx q17 q19) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd e e') _ q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (e + e') _ (fun i => q14 (q19.run i) + q16 (q19.run i)) (@Transfer.Prog.models_push _ _ q22 _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q21 _ _ _ _ _
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q10 q19)) (@Rep.reidx q8 _ _ p q12 q13 q19)) q33 :); have q36 := (Transfer.Prog.models_push _ q35 q25 _ q27 _ ((fun i => Nat.cast (q12 (q19.run i)).val ^ (q14 (q19.run i) + q16
        (q19.run i)) : ((i : ShelfModel.Sample) → (q9 (q19.run i)).K)) :) q30 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q34) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q11 q4) _
        (@Transfer.Prog.models_push _ _ _ _ _ q11 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q6) q19)) (Rep.reidx q10 q19)) :);
        have q40 := (Transfer.Prog.models_push _ q38 q39 _ 1 _ (fun i => 1) q36 q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q11 q4 q4 q27 1) _ q40 :); have q44 := (Transfer.Prog.models_push _ q43
        (fixed StationField) _ q11 _ (fun i => q9 (q19.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q6) q19))
        (Rep.reidx (Rep.reidx q3 q6) q19)) (Rep.reidx q10 q19) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q19.run i))) q44 (Rep.reidx (Rep.reidx q3 q6) q19) :);
        have q46 := (@Transfer.Prog.models_assumeProof q19.stage ((_ : Sigma q43) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push (Sigma q43) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) q43 (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q11) q4) (Settings.finite z.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q19.run i))⟩, q2 (q6.run (q19.run i))⟩, q9 (q19.run i)⟩, q2 (q6.run (q19.run i))⟩) q20 q45 :);
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ q47 _ (@Transfer.Prog.models_push _ _ _ _ q24 e _ _ (@Transfer.Prog.models_push _ _ q22 _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q21 _ _ _ _ _
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q10 q19)) (@Rep.reidx q8 _ _ p q12 q13 q19)) (Rep.reidx q15 q19)) :); have q50 := (Transfer.Prog.models_push _ q35 q25 _ q48 _ ((fun i => Nat.cast (q12 (q19.run i)).val ^ q14
        (q19.run i) : ((i : ShelfModel.Sample) → (q9 (q19.run i)).K)) :) q30 q49 :); have q51 := (Transfer.Prog.models_push _ q38 q39 _ 1 _ (fun i => 1) q50 q37 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q11 q4 q4 q48 1) _ q51 :); have q54 := (Transfer.Prog.models_push _ q53 q39 _ (powMat z p e) _ (fun (i : ShelfModel.Sample) => HPow.hPow (α := (q9 (q19.run i)).K) (Nat.cast ((q12 (q19.run i)).val
        (p := fun (p : ℕ) => Nat.Prime p))) (q14 (q19.run i)) • OfNat.ofNat (nat_lit 1)) q46 q52 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ q55 _ (@Transfer.Prog.models_push _ _ _ _ q24 e' _ _
        (@Transfer.Prog.models_push _ _ q22 _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q21 _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q10 q19)) (@Rep.reidx q8 _ _ p q12 q13 q19)) (Rep.reidx q17 q19)) :);
        have q58 := (Transfer.Prog.models_push _ q35 q25 _ q56 _ ((fun i => Nat.cast (q12 (q19.run i)).val ^ q16 (q19.run i) : ((i : ShelfModel.Sample) → (q9 (q19.run i)).K)) :) q30 q57 :);
        have q59 := (Transfer.Prog.models_push _ q38 q39 _ 1 _ (fun i => 1) q58 q37 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q11 q4 q4 q56 1) _ q59 :); have q62 := (@Transfer.Prog.models_push q19.stage
        (Sigma q53) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q39 (Transfer.Prog.push { ρ : (_ : Sigma q43) × Type // Finite ρ.1.1.2 } q53 q39 (Transfer.Prog.assumeProof ((_ : Sigma q43) × Type) (fun (ρ : (_ : Sigma q43) × Type) =>
        Finite ρ.1.1.2) (HFinite q4) (Transfer.Prog.push (Sigma q43) (fun (ρ : Sigma q43) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q43 (fixed StationField) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q11) q4) q61)
        (powMat z p e)) (powMat z p e') (fun (i : ShelfModel.Sample) => Sigma.mk (β := q53) ⟨Sigma.mk (β := fun (ρ : Sigma q43) => Type) (Sigma.mk (β := q43) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
        (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q19.run i)))) (q2 (q6.run (q19.run i)))) (q9 (q19.run i))) (q2 (q6.run (q19.run i))), q20 i⟩ (HPow.hPow (α := (q9 (q19.run i)).K) (Nat.cast ((q12 (q19.run i)).val (p := fun (p : ℕ) =>
        Nat.Prime p))) (q14 (q19.run i)) • OfNat.ofNat (nat_lit 1))) (fun (i : ShelfModel.Sample) => HPow.hPow (α := (q9 (q19.run i)).K) (Nat.cast ((q12 (q19.run i)).val (p := fun (p : ℕ) => Nat.Prime p))) (q16 (q19.run i)) • OfNat.ofNat
        (nat_lit 1)) q54 q60 :); have q63 := (Transfer.tr_eq _ _ (powMat z p (e + e')) _ _ _ q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q62) :); have q66 := (fun (q64 : ShelfModel.Sample) => q0 _ (q7 (q19.run q64)) (q9 (q19.run q64)) (q12
        (q19.run q64)) (q14 (q19.run q64)) (q16 (q19.run q64)) (q20 q64) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q63 q66) :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite z.toSettings)) _ q18 q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℤ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℤ) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q8 Type Nat.Primes) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 1) StationField) q76 :) :); (Transfer.dischargeProof _ _ _ l _ q5 q78 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); clear p e e' l; intro capture l capture p e e' capture)
  let := @Fintype.ofFinite _ l
  rw [zpow_add₀ (by exact_mod_cast p.2.ne_zero), smul_mul_assoc, one_mul, smul_smul]

@[simp] theorem powMat_zero (p) : z.powMat p 0 = 1 := by (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) (p : Nat.Primes), @Eq (Matrix capture capture capture_1.K) (@HSMul.hSMul capture_1.K (Matrix capture capture capture_1.K)
                                                            (Matrix capture capture capture_1.K) (@instHSMul capture_1.K (Matrix capture capture capture_1.K) (@Matrix.smul capture capture capture_1.K capture_1.K (@instSMulOfMul capture_1.K
                                                            (@Distrib.toMul capture_1.K (@instDistribOfSemiring capture_1.K (@DivisionSemiring.toSemiring capture_1.K (@Semifield.toDivisionSemiring capture_1.K
                                                            (@Field.toSemifield capture_1.K capture_1.field)))))))) (@HPow.hPow capture_1.K Int capture_1.K (@instHPow capture_1.K Int (@ZPow.toPow capture_1.K
                                                            (@DivInvMonoid.toZPow capture_1.K (@DivisionRing.toDivInvMonoid capture_1.K (@Field.toDivisionRing capture_1.K capture_1.field))))) (@Nat.cast capture_1.K
                                                            (@AddMonoidWithOne.toNatCast capture_1.K (@AddGroupWithOne.toAddMonoidWithOne capture_1.K (@Ring.toAddGroupWithOne capture_1.K (@DivisionRing.toRing capture_1.K
                                                            (@Field.toDivisionRing capture_1.K capture_1.field))))) (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) p)) (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int
                                                            (@MulZeroClass.toZero Int (@instMulZeroClassOfSemiring Int Int.instSemiring))))) (@OfNat.ofNat (Matrix capture capture capture_1.K) (nat_lit 1) (@One.toOfNat1
                                                            (Matrix capture capture capture_1.K) (@Matrix.one capture capture_1.K (fun (a b : capture) => propDecidable (@Eq capture a b)) (@MulZeroClass.toZero capture_1.K
                                                            (@instMulZeroClassOfSemiring capture_1.K (@DivisionSemiring.toSemiring capture_1.K (@Semifield.toDivisionSemiring capture_1.K (@Field.toSemifield capture_1.K capture_1.field)))))
                                                            (@AddMonoidWithOne.toOne capture_1.K (@AddGroupWithOne.toAddMonoidWithOne capture_1.K (@Ring.toAddGroupWithOne capture_1.K (@DivisionRing.toRing capture_1.K
                                                            (@Field.toDivisionRing capture_1.K capture_1.field))))))))) (@OfNat.ofNat (Matrix capture capture capture_1.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture capture_1.K)
                                                            (@Matrix.one capture capture_1.K (fun (a b : capture) => propDecidable (@Eq capture a b)) (@MulZeroClass.toZero capture_1.K (@instMulZeroClassOfSemiring capture_1.K
                                                            (@DivisionSemiring.toSemiring capture_1.K (@Semifield.toDivisionSemiring capture_1.K (@Field.toSemifield capture_1.K capture_1.field))))) (@AddMonoidWithOne.toOne capture_1.K
                                                            (@AddGroupWithOne.toAddMonoidWithOne capture_1.K (@Ring.toAddGroupWithOne capture_1.K (@DivisionRing.toRing capture_1.K
                                                            (@Field.toDivisionRing capture_1.K capture_1.field)))))))) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q4 := z.L
                                                             let q7 := z.k
                                                             have q10 := powMat._proof_1 z p 0
                                                             let q11 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ => Nat.cast ρ.1.2.val ^ ρ.2) (Transfer.Prog.push
                                                               ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q7) p) 0) (NF.K q7) q10
                                                             have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q27 := (fun (q5 : ShelfModel.Sample → StationField)
                                                               (q6 : Rep q1 q7 q5) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                               have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q12 q3 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ q4 _ q2 q13 q3 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q5
                                                               (@Transfer.Prog.models_empty q1) q6 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q7 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ q5
                                                               (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) q6) :); have q25 := (fun (q8 : ShelfModel.Sample → Nat.Primes)
                                                               (q9 : Rep q1 p q8) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q8 q15 q9 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                               (fixed ℤ) _ 0 _ (fun i => 0) q16 (@Transfer.tr_std q1 ℤ 0) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (NF.K q7) _ q11 _ (fun (i : ShelfModel.Sample) =>
                                                               @HPow.hPow ((q5 i).K) ℤ ((q5 i).K) _ (Nat.cast (q8 i).val) 0) q14 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q17) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (NF.mat q7 q4 q4) _ 1 _ (fun i => 1) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (NF.instSMulElKMat._proof_1 q7 q4 q4 q11 1) _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q5 q22) (q8 q22) :); have q24 := (Transfer.finish _ _
                                                               (Transfer.tr_eq _ _ (powMat z p 0) _ _ _ q21 q19) q23 :); (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q25 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
                                                             exact Transfer.doneClose _ _ q31); clear p; intro capture capture p); simp

theorem price_powMat (p e) :
    z.price (z.powMat p e) ≤ |z.fare p e| := by
  have d : (∃ i : ℕˢ, e = i) ∨ (∃ i : ℕˢ, e = -(i:ℤˢ)) := by
    (suffices q0 : ∀ (e : ℤ), (∃ i, e = Nat.cast i) ∨ ∃ i, e = -Nat.cast i from (by
        set_option backward.isDefEq.respectTransparency false in
        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q11 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q6 (@Transfer.Prog.models_empty q5.stage) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q4) _ q8 :);
          (Transfer.tr_eq _ _ _ (hnatCast q4) _ _ (Rep.reidx q3 q5) q9 :) :); have q12 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun i => e = hnatCast i) (fun i i_1 => q2 i = Nat.cast i_1) (@Transfer.tr_std q1 Type ℕ) q11 :);
          have q22 := (fun (q13 : Obj.El (fixed ℕ)) (q14 : Reidx q1) (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14.stage q13 q15) => have q17 := (@instNegHy._proof_1 ℤ Int.instNegInt (hnatCast q13) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q15 (@Transfer.Prog.models_empty q14.stage) q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q13) _ q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q13) _ (fun i => Nat.cast (q15 i)) (@Transfer.Prog.models_empty q14.stage) q19 :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q14)
          (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :) :); have q23 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun i => e = -hnatCast i) (fun i i_1 => q2 i = -Nat.cast i_1) (@Transfer.tr_std q1 Type ℕ) q22 :);
          have q25 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q12 q23) (fun (q24 : ShelfModel.Sample) => q0 (q2 q24)) :); (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q26 :)
        exact Transfer.doneClose _ _ q28); clear e; intro e)
    cases e with
    | ofNat i => exact .inl ⟨i,rfl⟩
    | negSucc i => exact .inr ⟨i+1,rfl⟩
  rcases d with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (z.price_le (z.ok_powMat p i)).trans ((z.ht_powMat p i).trans (le_abs_self _))
  · rw [show z.fare p (-i) = -z.fare p i by (suffices q0 : ∀ (i : ℕ) (p : Nat.Primes) (capture : ℕ), Int.cast (-Nat.cast i) * Real.log (Nat.cast p.val) / Nat.cast capture = -(Int.cast (Nat.cast i) * Real.log
                                               (Nat.cast p.val) / Nat.cast capture) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q8 := fixed ℝ
                                                let q9 : (Hy ℤ) := hnatCast i
                                                let q10 : (Hy ℝ) := hintCast (-q9)
                                                let q11 := HPrime.log p
                                                let q12 : (Hy ℝ) := hnatCast z.n
                                                have q13 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q10 * q11) q12
                                                have q21 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                                                let q33 : (Hy ℝ) := hintCast q9
                                                have q34 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q33 * q11) q12
                                                have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt i) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                  (fixed ℤ) _ q9 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt q9) _ q16 :);
                                                  have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-q9) _ (fun i => -Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@hintCast._proof_1 ℝ Real.instIntCast (-q9)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q10 _ (fun i => Int.cast (-Nat.cast (q2 i)))
                                                  (@Transfer.Prog.models_empty q1) q19 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q9) _ q16 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  ℝ) q8 _ q33 _ (fun i => Int.cast (Nat.cast (q2 i))) (@Transfer.Prog.models_empty q1) q35 :); have q49 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) =>
                                                  have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (HPrime.nat._proof_1 p) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q4 i).val) (@Transfer.Prog.models_empty q1) q23 :);
                                                  have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (HPrime.num p) _ (fun i => Nat.cast (q4 i).val) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q24) :);
                                                  have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q11 _ (fun i => Real.log (Nat.cast
                                                  (q4 i).val)) q20 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q10 q11) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _
                                                  (q10 * q11) _ (fun i => Int.cast (-Nat.cast (q2 i)) * Real.log (Nat.cast (q4 i).val)) (@Transfer.Prog.models_empty q1) q28 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  ℝ) q8 _ q11 _ (fun i => Real.log (Nat.cast (q4 i).val)) q36 q26 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q33 q11) _ q37 :);
                                                  have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (q33 * q11) _ (fun i => Int.cast (Nat.cast (q2 i)) * Real.log (Nat.cast (q4 i).val)) (@Transfer.Prog.models_empty q1) q38 :);
                                                  have q47 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 (@Transfer.Prog.models_empty q1) q7 :);
                                                  have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q12 _ (fun i => Nat.cast
                                                  (q6 i)) q29 q31 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q12 _ (fun i => Nat.cast (q6 i)) q39 q31 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _
                                                  (fare z p q9) _ (fun i => Int.cast (Nat.cast (q2 i)) * Real.log (Nat.cast (q4 i).val) / Nat.cast (q6 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q40) :);
                                                  have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg (fare z p q9)) _ q41 :); have q43 := (Transfer.tr_eq _ _ (fare z p (-q9)) _ _ _
                                                  (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q32) q42 :); have q45 := (fun (q44 : ShelfModel.Sample) => q0 (q2 q44) (q4 q44) (q6 q44) :); (Transfer.doneBase q1 _
                                                  (Transfer.finish _ _ q43 q45) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q1 Type Nat.Primes) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
                                                exact Transfer.doneClose _ _ q53); clear p i; intro i p capture); simp [neg_div], abs_neg,
        show z.powMat p (-i) = z.scalar (z.k.nn (p.nat ^ i))⁻¹ by (suffices q0 : ∀ (capture : Type), ∀ (x5 : StationField), ∀ (x6 : Nat.Primes), ∀ (x7 : ℕ), @Eq (Matrix capture capture x5.K) (@HSMul.hSMul x5.K (Matrix capture capture x5.K)
                                                                     (Matrix capture capture x5.K) _ (@HPow.hPow x5.K ℤ x5.K _ (Nat.cast x6.val) (-Nat.cast x7)) 1) (@HSMul.hSMul x5.K (Matrix capture capture x5.K)
                                                                     (Matrix capture capture x5.K) _ ((Nat.cast (x6.val ^ x7))⁻¹) 1) from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q4 := z.L
                                                                      let q7 := fixed StationField
                                                                      let q8 := z.k
                                                                      let q13 : (Hy ℤ) := -hnatCast i
                                                                      let q14 := NF.K q8
                                                                      have q15 := powMat._proof_1 z p q13
                                                                      let q16 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ => Nat.cast ρ.1.2.val ^ ρ.2) (Transfer.Prog.push
                                                                        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q7 Transfer.Prog.empty q8) p) q13) q14 q15
                                                                      have q20 := @instNegHy._proof_1 ℤ Int.instNegInt (hnatCast i)
                                                                      let q29 := NF.mat q8 q4 q4
                                                                      let q32 := NF.nn q8 (HPrime.nat p ^ i)
                                                                      let q33 := q32⁻¹
                                                                      have q34 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) i
                                                                      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q54 := (fun
                                                                        (q5 : ShelfModel.Sample → StationField) (q6 : Rep q1 q8 q5) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) q7 _ q8 _ q5
                                                                        (@Transfer.Prog.models_empty q1) q6 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q17 q3 :);
                                                                        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q18 q3 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        StationField) q7 _ z.k _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q8 q4) _
                                                                        (@Transfer.Prog.models_push q1 _ _ q7 _ q8 _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) q6) :); have q52 := (fun
                                                                        (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q1 p q9) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 q24 q10 :);
                                                                        have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                        (HPrime.nat._proof_1 p) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 i).val)
                                                                        (@Transfer.Prog.models_empty q1) q36 :); have q50 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 i q11) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                        (fixed ℕ) _ i _ q11 (@Transfer.Prog.models_empty q1) q12 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt i) _ q21 :);
                                                                        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast i) _ (fun i => Nat.cast (q11 i)) (@Transfer.Prog.models_empty q1) q22 :);
                                                                        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q13 _ (fun i => -Nat.cast (q11 i)) q25 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q23) :);
                                                                        have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q14 _ q16 _ (fun (i : ShelfModel.Sample) => HPow.hPow (α := (q5 i).K) (β := ℤ) (Nat.cast ((q9 i).val
                                                                        (p := fun (p : ℕ) => Nat.Prime p))) (-Nat.cast (q11 i))) q19 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q29 _ 1 _ (fun i => 1) q27 q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q8 q4 q4 q16 1) _ q30 :);
                                                                        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q11 q37 q12 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                        (HPrime.nat p ^ i) _ (fun i => (q9 i).val ^ q11 i) q17 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q8
                                                                        (HPrime.nat p ^ i)) _ q39 :); have q41 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) q14 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                        StationField) q7 Transfer.Prog.empty q8) q32 (fun i => ⟨PUnit.unit, q5 i⟩) (fun i => Nat.cast ((q9 i).val ^ q11 i)) q17 q40 :);
                                                                        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instInvElK._proof_1 q8 q32) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q14 _ q33 _
                                                                        (fun i => (Nat.cast ((q9 i).val ^ q11 i))⁻¹) q19 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q29 _ 1 _ (fun i =>
                                                                        1) q43 q28 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q8 q4 q4 q33 1) _ q44 :); have q46 := (Transfer.tr_eq _ _ (powMat z p q13)
                                                                        (scalar z q33) _ _ q31 q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => q0 (q2 q47) (q5 q47) (q9 q47) (q11 q47) :); (Transfer.doneBase q1 _
                                                                        (Transfer.finish _ _ q46 q48) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                        (@Transfer.tr_std q1 Type Nat.Primes) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q54 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
                                                                      exact Transfer.doneClose _ _ q58); clear p i; intro capture capture p i); simp]
    refine (z.price_scalar_inv ?_ ?_).trans ((z.home_nn _).trans ?_)
    · (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (i : ℕ), IsIntegral ℤ (A := capture.K) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p) ^ i)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := z.k
          let q10 := HPrime.nat p ^ i
          have q11 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) i
          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q5
            (@Transfer.Prog.models_empty q1) q6 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q5 i).val)
            (@Transfer.Prog.models_empty q1) q13 :); have q23 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 i q7) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q7 q14 q8 :);
            have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => (q5 i).val ^ q7 i) q9 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q15) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
            (NF.nn._proof_1 q4 q10) _ q16 :); have q18 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (NF.K q4) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
            (fixed StationField) Transfer.Prog.empty q4) (NF.nn q4 q10) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Nat.cast ((q5 i).val ^ q7 i)) q9 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q18 :);
            have q21 := (fun (q20 : ShelfModel.Sample) => q0 (q2 q20) (q5 q20) (q7 q20) :); have q22 := (Transfer.finish (NF.Whole (NF.nn q4 q10)) _ q19 q21 :); (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q27 :)
          exact Transfer.doneClose _ _ q29); clear p i; intro capture p i); exact isIntegral_natCast _
    · (suffices q0 : ∀ (capture : StationField), ∀ (x6 : Nat.Primes), ∀ (x7 : ℕ), @Not (@Eq capture.K (Nat.cast (x6.val ^ x7)) 0) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := z.k
          have q10 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) i
          have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElK._proof_1 q4) _ q9 :); have q24 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) =>
            have q11 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q11 :);
            have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q1) q12 :); have q22 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 i q7) =>
            have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q7 q13 q8 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p ^ i) _ (fun i => (q5 i).val ^ q7 i) q9
            (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q14) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q4 (HPrime.nat p ^ i)) _ q15 :); have q18 := (Transfer.tr_eq _ _ (NF.nn q4 (HPrime.nat p ^ i)) _ _ _ q16 q17 :);
            have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 q19) (q5 q19) (q7 q19) :); have q21 := (Transfer.finish _ _ (Transfer.tr_not _ _ q18) q20 :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q26 :)
          exact Transfer.doneClose _ _ q28); clear p i; intro capture p i); exact_mod_cast pow_ne_zero i p.2.ne_zero
    · rw [logSize_power]; exact le_abs_self _

end Params
end OAI.NumberTheory.RankCircuits.Square
