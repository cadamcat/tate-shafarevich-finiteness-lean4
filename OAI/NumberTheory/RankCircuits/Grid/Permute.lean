-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Grid.Clears
public import OAI.NumberTheory.RankCircuits.HPerm

/-! Permutation matrices on internal labels. Match Freeze/Render `pm`
  at standard labels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA

variable (k : NF) {I : Obj.{0}}

open Classical in
def pm (f : HPerm I) : k.mat I I :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ((delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun
    (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ((delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (StationField.K (delta% (delta% ρ.1).2))) (fun
    (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ((delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) => DFunLike.coe (F := ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → StationField.K
    (delta% (delta% ρ.1).2)) ≃ Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (StationField.K (delta% (delta% ρ.1).2))) (β := fun
    (x : (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → StationField.K (delta% (delta% ρ.1).2)) => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (StationField.K
    (delta% (delta% ρ.1).2))) Matrix.of fun (i j : (delta% (delta% (delta% ρ.1).1).2)) => if i = DFunLike.coe (F := (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (β := fun
    (x : (delta% (delta% (delta% ρ.1).1).2)) => (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2) j then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun
    (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) => (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => StationField) (fixed StationField)
    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :);
         have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage f q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
         (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q19 := (fun
         (q10 : ShelfModel.Sample → StationField) (q11 : Rep q7.stage k q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q8 q13 q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q10 q15 q11 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :); have q18 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => DFunLike.coe Matrix.of
         fun i j => if i = DFunLike.coe ρ.2 j then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField)
         (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q10 i⟩, q8 i⟩) q14 q17 :);
         (Transfer.doneBase q7.stage _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) StationField) q19 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q6 q21 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

theorem pm_apply (f : HPerm I) (i j : I) [Decidable (i=f j)] :
    k.pm f i j = if i = f j then 1 else 0 := by
  split <;> rename_i h <;> (first
                            | (suffices q0 : ∀ {x8 : Type}, ∀ (x9 : x8), ∀ (x10 : x8 ≃ x8), ∀ (x11 : x8), (x9 = DFunLike.coe x10 x11) → ∀ (x13 : StationField), @Eq x13.K (@DFunLike.coe ((x8 → x8 → x13.K) ≃ Matrix x8 x8 x13.K) (x8 → x8 → x13.K) (fun x => Matrix x8 x8 x13.K) _ Matrix.of (fun (x14 : x8) => fun (x15 : x8) => @ite x13.K (x14 = DFunLike.coe x10 x15) (Classical.propDecidable (x14 = DFunLike.coe x10 x15)) 1 0) x9 x11) 1 from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q26 := @instCoeFunElMatForallForallK._proof_1 k I I (pm k f) i j
                                  have q54 := fun (q31 : ShelfModel.Stage) => have q52 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 I q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ I _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q32 q34 q33 :);
                                    have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q35 :); have q51 := (fun (q37 : Reidx q31) (q38 : (i : ShelfModel.Sample) → q32 (q37.run i) ≃ q32 (q37.run i))
                                    (q39 : Rep q37.stage f q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage)
                                    (Rep.reidx q33 q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q32 (q37.run i)) q42 (Rep.reidx q33 q37) :); have q49 := (fun
                                    (q40 : ShelfModel.Sample → StationField) (q41 : Rep q37.stage k q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q40 q42 q41 :);
                                    have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q38 q43 q39 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                    (fixed StationField) _ k _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q46 :); have q48 := (@Transfer.Prog.fits q37.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) =>
                                    @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (x11 : ρ.1.1.2) => fun
                                    (x12 : ρ.1.1.2) => @ite ρ.1.2.K (x11 = DFunLike.coe ρ.2 x12) (Classical.propDecidable (x11 = DFunLike.coe ρ.2 x12)) 1 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ =>
                                    ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                    (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q32 (q37.run i)⟩, q40 i⟩, q38 i⟩) q44 q47 :); (Transfer.doneBase q37.stage _ q48 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage (Type 1) StationField) q49 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q36 q51 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q52 :)
                                  have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q71 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                    (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 ≃ ρ.2) _ _ q8 :); have q70 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) ≃ q2 (q4.run (q10.run i))) (q12 : Rep q10.stage f q11) => have q68 := (fun
                                    (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run i)))) (q15 : Rep q13.stage j q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :);
                                    have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q10.run (q13.run i)))) q16 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :);
                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) _ f _ (fun i => q11 (q13.run i)) q17 (Rep.reidx q12 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                    ρ.1.1.2) I _ j _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I f j) _ q19 :); have q21 := (Transfer.tr_eq _ _ _ (HEquiv.eval f j) _ _ (Rep.reidx
                                    (Rep.reidx q6 q10) q13) q20 :); have q67 := (fun (q22 : Reidx q13.stage) (q23 : ∀ (i : ShelfModel.Sample), q5 (q10.run (q13.run (q22.run i))) = DFunLike.coe (q11 (q13.run (q22.run i))) (q14
                                    (q22.run i))) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
                                    (q4.run (q10.run (q13.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run
                                    (q10.run (q13.run (q22.run i))))) q28 q27 :); have q65 := (fun (q24 : ShelfModel.Sample → StationField) (q25 : Rep q22.stage k q24) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                    (fixed StationField) _ k _ q24 q29 q25 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _
                                    (@Transfer.Prog.models_push _ _ _ _ _ k _ q24 q28 q25) (@Rep.reidx _ _ _ f _ (Rep.reidx q12 q13) q22)) :); have q56 := (@Transfer.Prog.models_push q22.stage
                                    ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField)
                                    (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                    (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) (pm k f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q22.run i))))⟩, q2 (q4.run (q10.run (q13.run (q22.run i))))⟩, q24 i⟩) (fun
                                    (x41 : ShelfModel.Sample) => @DFunLike.coe ((q2 (q4.run (q10.run (q13.run (q22.run x41)))) → q2 (q4.run (q10.run (q13.run (q22.run x41)))) → (q24 x41).K) ≃ Matrix (q2 (q4.run (q10.run (q13.run
                                    (q22.run x41))))) (q2 (q4.run (q10.run (q13.run (q22.run x41))))) (q24 x41).K) (q2 (q4.run (q10.run (q13.run (q22.run x41)))) → q2 (q4.run (q10.run (q13.run (q22.run x41)))) → (q24 x41).K) (fun x =>
                                    Matrix (q2 (q4.run (q10.run (q13.run (q22.run x41))))) (q2 (q4.run (q10.run (q13.run (q22.run x41))))) (q24 x41).K) _ Matrix.of (fun (x42 : q2 (q4.run (q10.run (q13.run (q22.run x41))))) => fun (x43 : q2
                                    (q4.run (q10.run (q13.run (q22.run x41))))) => @ite ((q24 x41).K) (x42 = DFunLike.coe (q11 (q13.run (q22.run x41))) x43) (Classical.propDecidable (x42 = DFunLike.coe (q11 (q13.run
                                    (q22.run x41))) x43)) 1 0)) q30 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => q5 (q10.run (q13.run (q22.run i)))) q56 (Rep.reidx (Rep.reidx
                                    (Rep.reidx q6 q10) q13) q22) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ j _ (fun i => q14 (q22.run i)) q57 (Rep.reidx q15 q22) :); have q59 := (Transfer.Prog.models_push _
                                    (fun ρ => StationField) (fixed StationField) _ k _ q24 (@Transfer.Prog.models_empty q22.stage) q25 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (instOneElK._proof_1 k) _ q59 :);
                                    have q61 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q58) q60 :); have q63 := (fun (q62 : ShelfModel.Sample) => q0 _ _ _ (q23 q62) (q24 q62) :); (Transfer.doneBase q22.stage _
                                    (Transfer.finish _ _ q61 q63) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage (Type 1) StationField) q65 :) :); (Transfer.dischargeProof _ _ _ h _ q21 q67 :) :);
                                    (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q10) q68 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q9 q70 :) :); (Transfer.discharge _ _ _ _ _ q3 q71 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :)
                                  exact Transfer.doneClose _ _ q74); rename_i qc0; clear k I pm_apply f i j qc0 h; intro I i f j h k)
                            | (suffices q0 : ∀ {x8 : Type}, ∀ (x9 : x8), ∀ (x10 : x8 ≃ x8), ∀ (x11 : x8), (¬x9 = DFunLike.coe x10 x11) → ∀ (x13 : StationField), @Eq x13.K (@DFunLike.coe ((x8 → x8 → x13.K) ≃ Matrix x8 x8 x13.K) (x8 → x8 → x13.K) (fun x => Matrix x8 x8 x13.K) _ Matrix.of (fun (x14 : x8) => fun (x15 : x8) => @ite x13.K (x14 = DFunLike.coe x10 x15) (Classical.propDecidable (x14 = DFunLike.coe x10 x15)) 1 0) x9 x11) 0 from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q26 := @instCoeFunElMatForallForallK._proof_1 k I I (pm k f) i j
                                  have q54 := fun (q31 : ShelfModel.Stage) => have q52 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 I q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ I _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q32 q34 q33 :);
                                    have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q35 :); have q51 := (fun (q37 : Reidx q31) (q38 : (i : ShelfModel.Sample) → q32 (q37.run i) ≃ q32 (q37.run i))
                                    (q39 : Rep q37.stage f q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage)
                                    (Rep.reidx q33 q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q32 (q37.run i)) q42 (Rep.reidx q33 q37) :); have q49 := (fun
                                    (q40 : ShelfModel.Sample → StationField) (q41 : Rep q37.stage k q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q40 q42 q41 :);
                                    have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q38 q43 q39 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                    (fixed StationField) _ k _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q46 :); have q48 := (@Transfer.Prog.fits q37.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) =>
                                    @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (x11 : ρ.1.1.2) => fun
                                    (x12 : ρ.1.1.2) => @ite ρ.1.2.K (x11 = DFunLike.coe ρ.2 x12) (Classical.propDecidable (x11 = DFunLike.coe ρ.2 x12)) 1 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ =>
                                    ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                    (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q32 (q37.run i)⟩, q40 i⟩, q38 i⟩) q44 q47 :); (Transfer.doneBase q37.stage _ q48 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage (Type 1) StationField) q49 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q36 q51 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q52 :)
                                  have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q72 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                    (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 ≃ ρ.2) _ _ q8 :); have q71 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) ≃ q2 (q4.run (q10.run i))) (q12 : Rep q10.stage f q11) => have q69 := (fun
                                    (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run i)))) (q15 : Rep q13.stage j q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :);
                                    have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q10.run (q13.run i)))) q16 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :);
                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) _ f _ (fun i => q11 (q13.run i)) q17 (Rep.reidx q12 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                    ρ.1.1.2) I _ j _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I f j) _ q19 :); have q21 := (Transfer.tr_eq _ _ _ (HEquiv.eval f j) _ _ (Rep.reidx
                                    (Rep.reidx q6 q10) q13) q20 :); have q67 := (fun (q22 : Reidx q13.stage) (q23 : ∀ (i : ShelfModel.Sample), ¬q5 (q10.run (q13.run (q22.run i))) = DFunLike.coe (q11 (q13.run (q22.run i))) (q14
                                    (q22.run i))) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
                                    (q4.run (q10.run (q13.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run
                                    (q10.run (q13.run (q22.run i))))) q28 q27 :); have q65 := (fun (q24 : ShelfModel.Sample → StationField) (q25 : Rep q22.stage k q24) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                    (fixed StationField) _ k _ q24 q29 q25 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _
                                    (@Transfer.Prog.models_push _ _ _ _ _ k _ q24 q28 q25) (@Rep.reidx _ _ _ f _ (Rep.reidx q12 q13) q22)) :); have q56 := (@Transfer.Prog.models_push q22.stage
                                    ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField)
                                    (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                    (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) (pm k f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q22.run i))))⟩, q2 (q4.run (q10.run (q13.run (q22.run i))))⟩, q24 i⟩) (fun
                                    (x41 : ShelfModel.Sample) => @DFunLike.coe ((q2 (q4.run (q10.run (q13.run (q22.run x41)))) → q2 (q4.run (q10.run (q13.run (q22.run x41)))) → (q24 x41).K) ≃ Matrix (q2 (q4.run (q10.run (q13.run
                                    (q22.run x41))))) (q2 (q4.run (q10.run (q13.run (q22.run x41))))) (q24 x41).K) (q2 (q4.run (q10.run (q13.run (q22.run x41)))) → q2 (q4.run (q10.run (q13.run (q22.run x41)))) → (q24 x41).K) (fun x =>
                                    Matrix (q2 (q4.run (q10.run (q13.run (q22.run x41))))) (q2 (q4.run (q10.run (q13.run (q22.run x41))))) (q24 x41).K) _ Matrix.of (fun (x42 : q2 (q4.run (q10.run (q13.run (q22.run x41))))) => fun (x43 : q2
                                    (q4.run (q10.run (q13.run (q22.run x41))))) => @ite ((q24 x41).K) (x42 = DFunLike.coe (q11 (q13.run (q22.run x41))) x43) (Classical.propDecidable (x42 = DFunLike.coe (q11 (q13.run
                                    (q22.run x41))) x43)) 1 0)) q30 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => q5 (q10.run (q13.run (q22.run i)))) q56 (Rep.reidx (Rep.reidx
                                    (Rep.reidx q6 q10) q13) q22) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ j _ (fun i => q14 (q22.run i)) q57 (Rep.reidx q15 q22) :); have q59 := (Transfer.Prog.models_push _
                                    (fun ρ => StationField) (fixed StationField) _ k _ q24 (@Transfer.Prog.models_empty q22.stage) q25 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (instZeroElK._proof_1 k) _ q59 :);
                                    have q61 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q58) q60 :); have q63 := (fun (q62 : ShelfModel.Sample) => q0 _ _ _ (q23 q62) (q24 q62) :); (Transfer.doneBase q22.stage _
                                    (Transfer.finish _ _ q61 q63) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage (Type 1) StationField) q65 :) :); (Transfer.dischargeProof _ _ _ h _
                                    (Transfer.tr_not _ _ q21) q67 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q10) q69 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q9 q71 :) :);
                                    (Transfer.discharge _ _ _ _ _ q3 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q73 :)
                                  exact Transfer.doneClose _ _ q75); rename_i qc0; clear k I pm_apply f i j qc0 h; intro I i f j h k)) <;> simp [h]

theorem ok_pm (f : HPerm I) : OK (k.pm f) := by
  (suffices q0 : ∀ (x4 : StationField), ∀ {x5 : Type}, ∀ (x6 : x5 ≃ x5), @Integral x4.K x5 x5 _ (@DFunLike.coe ((x5 → x5 → x4.K) ≃ Matrix x5 x5 x4.K) (x5 → x5 → x4.K) (fun x => Matrix x5 x5 x4.K) _ Matrix.of (fun (i : x5) => fun (j : x5) =>
     @ite x4.K (i = DFunLike.coe x6 j) (Classical.propDecidable (i = DFunLike.coe x6 j)) 1 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q38 := fun (q15 : ShelfModel.Stage) => have q36 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 I q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :);
        have q35 := (fun (q21 : Reidx q15) (q22 : (i : ShelfModel.Sample) → q16 (q21.run i) ≃ q16 (q21.run i)) (q23 : Rep q21.stage f q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q16 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q17 q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q21.run i)) q26 (Rep.reidx q17 q21) :);
        have q33 := (fun (q24 : ShelfModel.Sample → StationField) (q25 : Rep q21.stage k q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q24 q26 q25 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q22 q27 q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q24 q29 q25 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q30 :); have q32 := (@Transfer.Prog.fits q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j) (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q16 (q21.run i)⟩, q24 i⟩, q22 i⟩) q28 q31 :); (Transfer.doneBase q21.stage _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q21.stage (Type 1) StationField) q33 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q20 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q36 :)
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q47 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q46 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) q12
        (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q10 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9))
        (Rep.reidx q3 q9)) q11) :); have q40 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (pm k f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, q4 (q9.run i)⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q4 (q9.run i) → q4 (q9.run i) → (q2
        (q9.run i)).K) ≃ Matrix (q4 (q9.run i)) (q4 (q9.run i)) (q2 (q9.run i)).K) (q4 (q9.run i) → q4 (q9.run i) → (q2 (q9.run i)).K) (fun x => Matrix (q4 (q9.run i)) (q4 (q9.run i)) (q2 (q9.run i)).K) _ Matrix.of (fun (x22 : q4
        (q9.run i)) => fun (j : q4 (q9.run i)) => @ite ((q2 (q9.run i)).K) (x22 = DFunLike.coe (q10 i) j) (Classical.propDecidable (x22 = DFunLike.coe (q10 i) j)) 1 0)) q14 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q9.run q42)) (q4 (q9.run q42)) (q10 q42) :); (Transfer.doneBase q9.stage _ (Transfer.finish (OK (pm k f)) _ q41 q44) :) :); (Transfer.discharge _ _
        (HPerm I) _ _ q8 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q49 :)
      exact Transfer.doneClose _ _ q51); clear k I ok_pm f; intro k I f); intro i j; simp only [Matrix.of_apply]; split
  · exact isIntegral_one
  · exact isIntegral_zero

variable [h : HFinite I]

theorem ht_pm (f : HPerm I) : ht (k.pm f) = 0 := by
  (suffices q0 : ∀ {x5 : Type}, ∀ [x6 : Finite x5], ∀ (x7 : StationField), ∀ (x8 : x5 ≃ x5), @Eq ℝ (@rowHt x7.K x5 x5 _ (@DFunLike.coe ((x5 → x5 → x7.K) ≃ Matrix x5 x5 x7.K) (x5 → x5 → x7.K) (fun x => Matrix x5 x5 x7.K) _ Matrix.of (fun
     (i : x5) => fun (j : x5) => @ite x7.K (i = DFunLike.coe x8 j) (Classical.propDecidable (i = DFunLike.coe x8 j)) 1 0))) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 I q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q19
        (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q22 :);
        have q38 := (fun (q24 : Reidx q18) (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) ≃ q19 (q24.run i)) (q26 : Rep q24.stage f q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q24.run i)) q29 (Rep.reidx q20 q24) :);
        have q36 := (fun (q27 : ShelfModel.Sample → StationField) (q28 : Rep q24.stage k q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q27 q29 q28 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q25 q30 q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q27 q32 q28 :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q33 :); have q35 := (@Transfer.Prog.fits q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j) (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q19 (q24.run i)⟩, q27 i⟩, q25 i⟩) q31 q34 :); (Transfer.doneBase q24.stage _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24.stage (Type 1) StationField) q36 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q23 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q39 :)
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q5.run i)) q9 (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q51 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) => have q50 := (fun
        (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) ≃ q2 (q5.run (q12.run i))) (q14 : Rep q12.stage f q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _
        (fun i => q7 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q15 (Rep.reidx
        (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q16 (Rep.reidx (Rep.reidx q3 q5) q12) :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q13 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12)) (Rep.reidx q8 q12)) q14) :); have q43 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (pm k f) (fun i => ⟨⟨⟨PUnit.unit, q7 (q12.run i)⟩, q2 (q5.run (q12.run i))⟩, q2 (q5.run (q12.run i))⟩)
        (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q5.run (q12.run i)) → q2 (q5.run (q12.run i)) → (q7 (q12.run i)).K) ≃ Matrix (q2 (q5.run (q12.run i))) (q2 (q5.run (q12.run i))) (q7 (q12.run i)).K) (q2 (q5.run (q12.run i)) → q2
        (q5.run (q12.run i)) → (q7 (q12.run i)).K) (fun x => Matrix (q2 (q5.run (q12.run i))) (q2 (q5.run (q12.run i))) (q7 (q12.run i)).K) _ Matrix.of (fun (x26 : q2 (q5.run (q12.run i))) => fun (j : q2 (q5.run (q12.run i))) => @ite ((q7
        (q12.run i)).K) (x26 = DFunLike.coe (q13 i) j) (Classical.propDecidable (x26 = DFunLike.coe (q13 i) j)) 1 0)) q17 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ht._proof_1 k I I (pm k f)) _ q43 :);
        have q45 := (Transfer.tr_eq _ _ (ht (pm k f)) _ _ _ q44 (@Transfer.tr_std q12.stage ℝ 0) :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 _ (q6 (q12.run q46)) (q7 (q12.run q46)) (q13 q46) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (HPerm I) _ _ q11 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) StationField) q51 :) :);
        (Transfer.dischargeProof _ _ _ h _ q4 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
      exact Transfer.doneClose _ _ q56); clear k I h ht_pm f; intro I h k f); classical
  let := Fintype.ofFinite I
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl, ?_⟩) (rowHt_nonneg _)
  intro φ i
  simp only [Matrix.of_apply]
  obtain ⟨j,rfl⟩ := f.surjective i
  simp [apply_ite]

theorem clears_pm (f : HPerm I) : Clears (k.pm f) 1 0 := by
  rw [← k.ht_pm f]; have g := k.ok_pm f
  (suffices q0 : ∀ (x6 : StationField), ∀ {x7 : Type}, ∀ (x8 : x7 ≃ x7), (@Integral x6.K x7 x7 _ (@DFunLike.coe ((x7 → x7 → x6.K) ≃ Matrix x7 x7 x6.K) (x7 → x7 → x6.K) (fun x => Matrix x7 x7 x6.K) _ Matrix.of (fun (i : x7) => fun
     (j : x7) => @ite x6.K (i = DFunLike.coe x8 j) (Classical.propDecidable (i = DFunLike.coe x8 j)) 1 0))) → @Clear x6.K x7 x7 _ (@DFunLike.coe ((x7 → x7 → x6.K) ≃ Matrix x7 x7 x6.K) (x7 → x7 → x6.K) (fun x =>
     Matrix x7 x7 x6.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x6.K (i = DFunLike.coe x8 j) (Classical.propDecidable (i = DFunLike.coe x8 j)) 1 0)) 1 (@rowHt x6.K x7 x7 _ (@DFunLike.coe ((x7 → x7 → x6.K) ≃ Matrix x7 x7 x6.K)
     (x7 → x7 → x6.K) (fun x => Matrix x7 x7 x6.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x6.K (i = DFunLike.coe x8 j) (Classical.propDecidable (i = DFunLike.coe x8 j)) 1 0))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q38 := fun (q15 : ShelfModel.Stage) => have q36 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 I q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :);
        have q35 := (fun (q21 : Reidx q15) (q22 : (i : ShelfModel.Sample) → q16 (q21.run i) ≃ q16 (q21.run i)) (q23 : Rep q21.stage f q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q16 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q17 q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q21.run i)) q26 (Rep.reidx q17 q21) :);
        have q33 := (fun (q24 : ShelfModel.Sample → StationField) (q25 : Rep q21.stage k q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q24 q26 q25 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q22 q27 q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q24 q29 q25 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q30 :); have q32 := (@Transfer.Prog.fits q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j) (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q16 (q21.run i)⟩, q24 i⟩, q22 i⟩) q28 q31 :); (Transfer.doneBase q21.stage _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q21.stage (Type 1) StationField) q33 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q20 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q36 :)
      have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q59 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q58 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) q12
        (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q10 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9))
        (Rep.reidx q3 q9)) q11) :); have q40 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (pm k f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, q4 (q9.run i)⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q4 (q9.run i) → q4 (q9.run i) → (q2
        (q9.run i)).K) ≃ Matrix (q4 (q9.run i)) (q4 (q9.run i)) (q2 (q9.run i)).K) (q4 (q9.run i) → q4 (q9.run i) → (q2 (q9.run i)).K) (fun x => Matrix (q4 (q9.run i)) (q4 (q9.run i)) (q2 (q9.run i)).K) _ Matrix.of (fun (x24 : q4
        (q9.run i)) => fun (j : q4 (q9.run i)) => @ite ((q2 (q9.run i)).K) (x24 = DFunLike.coe (q10 i) j) (Classical.propDecidable (x24 = DFunLike.coe (q10 i) j)) 1 0)) q14 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q40 :); have q57 := (fun (q42 : Reidx q9.stage) (q43 : ∀ (i : ShelfModel.Sample), @Integral ((q2 (q9.run (q42.run i))).K) (q4 (q9.run (q42.run i))) (q4 (q9.run (q42.run i))) _ (@DFunLike.coe ((q4 (q9.run
        (q42.run i)) → q4 (q9.run (q42.run i)) → (q2 (q9.run (q42.run i))).K) ≃ Matrix (q4 (q9.run (q42.run i))) (q4 (q9.run (q42.run i))) (q2 (q9.run (q42.run i))).K) (q4 (q9.run (q42.run i)) → q4 (q9.run (q42.run i)) → (q2 (q9.run
        (q42.run i))).K) (fun x => Matrix (q4 (q9.run (q42.run i))) (q4 (q9.run (q42.run i))) (q2 (q9.run (q42.run i))).K) _ Matrix.of (fun (x27 : q4 (q9.run (q42.run i))) => fun (j : q4 (q9.run (q42.run i))) => @ite ((q2 (q9.run
        (q42.run i))).K) (x27 = DFunLike.coe (q10 (q42.run i)) j) (Classical.propDecidable (x27 = DFunLike.coe (q10 (q42.run i)) j)) 1 0))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _
        (fun i => q2 (q9.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q9) q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run
        (q42.run i))) q44 (Rep.reidx (Rep.reidx q5 q9) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run (q42.run i))) q45 (Rep.reidx (Rep.reidx q5 q9) q42) :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q5 q9) q42)) (Rep.reidx (Rep.reidx q3 q9) q42)) (@Rep.reidx _ _ _ f q10 q11 q42)) :); have q48 := (@Transfer.Prog.models_push q42.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (pm k f) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q9.run (q42.run i))⟩, q4 (q9.run (q42.run i))⟩, q4 (q9.run (q42.run i))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q4 (q9.run (q42.run i)) → q4 (q9.run (q42.run i)) → (q2 (q9.run (q42.run i))).K) ≃ Matrix
        (q4 (q9.run (q42.run i))) (q4 (q9.run (q42.run i))) (q2 (q9.run (q42.run i))).K) (q4 (q9.run (q42.run i)) → q4 (q9.run (q42.run i)) → (q2 (q9.run (q42.run i))).K) (fun x => Matrix (q4 (q9.run (q42.run i))) (q4 (q9.run (q42.run i)))
        (q2 (q9.run (q42.run i))).K) _ Matrix.of (fun (x32 : q4 (q9.run (q42.run i))) => fun (j : q4 (q9.run (q42.run i))) => @ite ((q2 (q9.run (q42.run i))).K) (x32 = DFunLike.coe (q10 (q42.run i)) j) (Classical.propDecidable
        (x32 = DFunLike.coe (q10 (q42.run i)) j)) 1 0)) q46 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (instOneElK._proof_1 k) _ q44 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ 1 _ (fun i =>
        1) q48 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ht._proof_1 k I I (pm k f)) _ q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ht (pm k f)) _ (fun (i : ShelfModel.Sample) => @rowHt ((q2
        (q9.run (q42.run i))).K) (q4 (q9.run (q42.run i))) (q4 (q9.run (q42.run i))) _ (@DFunLike.coe ((q4 (q9.run (q42.run i)) → q4 (q9.run (q42.run i)) → (q2 (q9.run (q42.run i))).K) ≃ Matrix (q4 (q9.run (q42.run i))) (q4 (q9.run
        (q42.run i))) (q2 (q9.run (q42.run i))).K) (q4 (q9.run (q42.run i)) → q4 (q9.run (q42.run i)) → (q2 (q9.run (q42.run i))).K) (fun x => Matrix (q4 (q9.run (q42.run i))) (q4 (q9.run (q42.run i))) (q2 (q9.run
        (q42.run i))).K) _ Matrix.of (fun (x36 : q4 (q9.run (q42.run i))) => fun (j : q4 (q9.run (q42.run i))) => @ite ((q2 (q9.run (q42.run i))).K) (x36 = DFunLike.coe (q10 (q42.run i)) j) (Classical.propDecidable (x36 = DFunLike.coe (q10
        (q42.run i)) j)) 1 0))) q50 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 _ _ (q43 q54) :); have q56 := (Transfer.finish (Clears
        (pm k f) 1 (ht (pm k f))) _ q53 q55 :); (Transfer.doneBase q42.stage _ q56 :) :); (Transfer.dischargeProof _ _ _ g _ q41 q57 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q8 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q61 :)
      exact Transfer.doneClose _ _ q63); clear k I h clears_pm f g; intro k I f g); exact g.clear

theorem price_pm (f : HPerm I) : price (k.pm f) = 0 :=
  le_antisymm (k.clears_pm f).price (by (suffices q0 : ∀ {x5 : Type}, ∀ [x6 : Finite x5], ∀ (x7 : StationField), ∀ (x8 : x5 ≃ x5), @LE.le ℝ Real.partialOrder.toLE 0 (@rowPrice x7.K x5 x5 _ (@DFunLike.coe
                                           ((x5 → x5 → x7.K) ≃ Matrix x5 x5 x7.K) (x5 → x5 → x7.K) (fun x => Matrix x5 x5 x7.K) _ Matrix.of (fun (i : x5) => fun (j : x5) => @ite x7.K (i = DFunLike.coe x8 j) (Classical.propDecidable
                                           (i = DFunLike.coe x8 j)) 1 0))) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q42 := fun (q19 : ShelfModel.Stage) => have q40 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 I q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ I _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q20 q22 q21 :);
                                              have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q23 :); have q39 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → q20 (q25.run i) ≃ q20 (q25.run i))
                                              (q27 : Rep q25.stage f q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage)
                                              (Rep.reidx q21 q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q20 (q25.run i)) q30 (Rep.reidx q21 q25) :); have q37 := (fun
                                              (q28 : ShelfModel.Sample → StationField) (q29 : Rep q25.stage k q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q28 q30 q29 :);
                                              have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q26 q31 q27 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ k _ q28 q33 q29 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q36 := (@Transfer.Prog.fits q25.stage
                                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) =>
                                              @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun
                                              (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j) (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ =>
                                              ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                              (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q20 (q25.run i)⟩, q28 i⟩, q26 i⟩) q32 q35 :); (Transfer.doneBase q25.stage _ q36 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage (Type 1) StationField) q37 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q24 q39 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q40 :)
                                            have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _
                                              (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q55 := (fun (q5 : Reidx q1)
                                              (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i))
                                              (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) q9
                                              (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q53 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) =>
                                              have q52 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) ≃ q2 (q5.run (q12.run i))) (q14 : Rep q12.stage f q13) =>
                                              have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 0) :);
                                              have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q7 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :);
                                              have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q16 (Rep.reidx (Rep.reidx q3 q5) q12) :);
                                              have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q17 (Rep.reidx (Rep.reidx q3 q5) q12) :);
                                              have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q13 (@Transfer.Prog.models_push _ _ _ _ _ k _ _
                                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12)) (Rep.reidx q8 q12)) q14) :);
                                              have q44 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push
                                              ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (pm k f) (fun i => ⟨⟨⟨PUnit.unit, q7 (q12.run i)⟩, q2 (q5.run (q12.run i))⟩, q2 (q5.run
                                              (q12.run i))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q5.run (q12.run i)) → q2 (q5.run (q12.run i)) → (q7 (q12.run i)).K) ≃ Matrix (q2 (q5.run (q12.run i))) (q2 (q5.run
                                              (q12.run i))) (q7 (q12.run i)).K) (q2 (q5.run (q12.run i)) → q2 (q5.run (q12.run i)) → (q7 (q12.run i)).K) (fun x => Matrix (q2 (q5.run (q12.run i))) (q2 (q5.run (q12.run i))) (q7
                                              (q12.run i)).K) _ Matrix.of (fun (x27 : q2 (q5.run (q12.run i))) => fun (j : q2 (q5.run (q12.run i))) => @ite ((q7 (q12.run i)).K) (x27 = DFunLike.coe (q13 i) j) (Classical.propDecidable
                                              (x27 = DFunLike.coe (q13 i) j)) 1 0)) q18 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@price._proof_1 k I I (pm k f)) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                              (fixed ℝ) _ (price (pm k f)) _ (fun (i : ShelfModel.Sample) => @rowPrice ((q7 (q12.run i)).K) (q2 (q5.run (q12.run i))) (q2 (q5.run (q12.run i))) _ (@DFunLike.coe ((q2 (q5.run (q12.run i)) → q2
                                              (q5.run (q12.run i)) → (q7 (q12.run i)).K) ≃ Matrix (q2 (q5.run (q12.run i))) (q2 (q5.run (q12.run i))) (q7 (q12.run i)).K) (q2 (q5.run (q12.run i)) → q2 (q5.run (q12.run i)) → (q7
                                              (q12.run i)).K) (fun x => Matrix (q2 (q5.run (q12.run i))) (q2 (q5.run (q12.run i))) (q7 (q12.run i)).K) _ Matrix.of (fun (x29 : q2 (q5.run (q12.run i))) => fun (j : q2 (q5.run (q12.run i))) =>
                                              @ite ((q7 (q12.run i)).K) (x29 = DFunLike.coe (q13 i) j) (Classical.propDecidable (x29 = DFunLike.coe (q13 i) j)) 1 0))) q15 q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                              ρ.1.2 ≤ ρ.2) _ _ q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @q0 _ (q6 (q12.run q48)) (q7 (q12.run q48)) (q13 q48) :); (Transfer.doneBase q12.stage _
                                              (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (HPerm I) _ _ q11 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) StationField) q53 :) :);
                                              (Transfer.dischargeProof _ _ _ h _ q4 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
                                            exact Transfer.doneClose _ _ q58); clear k I h price_pm f; intro I h k f); exact rowPrice_nonneg _)

omit h in
theorem pm_one : k.pm (1 : HPerm I) = 1 := by
  (suffices q0 : ∀ {x3 : Type}, ∀ (x4 : StationField), @Eq (Matrix x3 x3 x4.K) (@DFunLike.coe ((x3 → x3 → x4.K) ≃ Matrix x3 x3 x4.K) (x3 → x3 → x4.K) (fun x => Matrix x3 x3 x4.K) _ Matrix.of (fun (i : x3) => fun (j : x3) => @ite x4.K
     (i = DFunLike.coe (Equiv.refl x3) j) (Classical.propDecidable (i = DFunLike.coe (Equiv.refl x3) j)) 1 0)) (@OfNat.ofNat (Matrix x3 x3 x4.K) (nat_lit 1) (@One.toOfNat1 (Matrix x3 x3 x4.K) (@Matrix.one x3 x4.K (fun a b =>
     Classical.propDecidable (a = b)) _ _))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := fun (q6 : ShelfModel.Stage) => have q27 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q6 I q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :);
        have q26 := (fun (q12 : Reidx q6) (q13 : (i : ShelfModel.Sample) → q7 (q12.run i) ≃ q7 (q12.run i)) (q14 : @Rep q12.stage (HPerm I) (fun i => q7 (q12.run i) ≃ q7 (q12.run i)) 1 q13) => have q17 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => q7 (q12.run i)) q17 (Rep.reidx q8 q12) :); have q24 := (fun (q15 : ShelfModel.Sample → StationField) (q16 : Rep q12.stage k q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ q15 q17 q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ 1 _ q13 q18 q14 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q21 :); have q23 := (@Transfer.Prog.fits q12.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe
        ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j)
        (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField)
        (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) 1) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q7 (q12.run i)⟩, q15 i⟩, q13 i⟩) q19 q22 :);
        (Transfer.doneBase q12.stage _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) StationField) q24 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q11 q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 1) Type) q27 :)
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 I) _ q30 :); have q39 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 k q4) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q4 q30 q5 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ 1 _ (fun i => Equiv.refl (q2 i)) q32 q31 :);
        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (instOneElMat._proof_1 k I) _ q32 :); have q37 := (fun (q36 : ShelfModel.Sample) => @q0 (q2 q36)
        (q4 q36) :); have q38 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (pm k 1) _ _ _ q34 q35) q37 :); (Transfer.doneBase q1 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
      exact Transfer.doneClose _ _ q43); clear k I pm_one; intro I k); classical
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

variable {k}

theorem mul_pm_apply (A : k.mat I I) (f : HPerm I) (i j : I) :
    (A * k.pm f) i j = A i (f j) := by
  (suffices q0 : ∀ {x8 : Type}, ∀ [x9 : Finite x8], ∀ {x10 : StationField}, ∀ (x11 : Matrix x8 x8 x10.K), ∀ (x12 : x8 ≃ x8), ∀ (x13 : x8), ∀ (x14 : x8), @Eq x10.K (@HMul.hMul (Matrix x8 x8 x10.K) (Matrix x8 x8 x10.K) (Matrix x8 x8 x10.K)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 x10.K (@Fintype.ofFinite x8 (@instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K)
     (⟨⟨⟨⟨⟨⟨PUnit.unit, x8⟩, x8⟩, x10⟩, x8⟩, x9⟩, x11⟩) (@DFunLike.coe ((x8 → x8 → x10.K) ≃ Matrix x8 x8 x10.K) (x8 → x8 → x10.K) (fun x => Matrix x8 x8 x10.K) _ Matrix.of (fun (x15 : x8) => fun (x16 : x8) => @ite x10.K
     (x15 = DFunLike.coe x12 x16) (Classical.propDecidable (x15 = DFunLike.coe x12 x16)) 1 0))))) _ _) x11 (@DFunLike.coe ((x8 → x8 → x10.K) ≃ Matrix x8 x8 x10.K) (x8 → x8 → x10.K) (fun x => Matrix x8 x8 x10.K) _ Matrix.of (fun
     (x15 : x8) => fun (x16 : x8) => @ite x10.K (x15 = DFunLike.coe x12 x16) (Classical.propDecidable (x15 = DFunLike.coe x12 x16)) 1 0)) x13 x14) (x11 x13 (DFunLike.coe x12 x14)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed StationField
      let q17 := mat k I I
      have q31 := @instCoeFunElMatForallForallK._proof_1 k I I (A * pm k f) i j
      have q36 := @instHMulElMatOfHFinite._proof_2 k I _ I h A (pm k f)
      have q64 := fun (q41 : ShelfModel.Stage) => have q62 := (fun (q42 : ShelfModel.Sample → Type) (q43 : Rep q41 I q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q42
        (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q42 q44 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q45 :);
        have q61 := (fun (q47 : Reidx q41) (q48 : (i : ShelfModel.Sample) → q42 (q47.run i) ≃ q42 (q47.run i)) (q49 : Rep q47.stage f q48) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q42 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q43 q47) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q42 (q47.run i)) q52 (Rep.reidx q43 q47) :);
        have q59 := (fun (q50 : ShelfModel.Sample → StationField) (q51 : Rep q47.stage k q50) => have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q50 q52 q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q48 q53 q49 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q50 q55 q51 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q56 :);
        have q58 := (@Transfer.Prog.fits q47.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (x14 : ρ.1.1.2) => fun (x15 : ρ.1.1.2) => @ite ρ.1.2.K (x14 = DFunLike.coe ρ.2 x15) (Classical.propDecidable (x14 = DFunLike.coe ρ.2 x15)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) q17 (fun i => ⟨⟨⟨PUnit.unit, q42 (q47.run i)⟩, q50 i⟩, q48 i⟩) q54 q57 :); (Transfer.doneBase q47.stage _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q47.stage (Type 1) StationField) q59 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q46 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 1) Type) q62 :)
      have q70 := @instCoeFunElMatForallForallK._proof_1 k I I A i (HEquiv.eval f j)
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q90 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q5.run i)) q10 (Rep.reidx q3 q5) :); have q88 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q7 q11 q8 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q12 :); have q87 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q14.run i))) (q2 (q5.run (q14.run i))) (q7
        (q14.run i)).K) (q16 : Rep q14.stage A q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx q3 q5) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q14.run i))) q18 (Rep.reidx (Rep.reidx q3 q5) q14) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q86 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run i))) ≃ q2 (q5.run (q14.run (q21.run i))))
        (q23 : Rep q21.stage f q22) => have q84 := (fun (q24 : Reidx q21.stage) (q25 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q24.run i))))) (q26 : Rep q24.stage i q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q14) q21) q24 :); have q83 := (fun (q28 : Reidx q24.stage) (q29 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q24.run (q28.run i)))))) (q30 : Rep q28.stage j q29) => have q32 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q8 q14) q21) q24) q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q24.run (q28.run i))))))
        (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ I _ q27 q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q24.run (q28.run i)))))) q33
        (Rep.reidx q27 q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ (fun i => q7 (q14.run (q21.run (q24.run (q28.run i))))) q34 q32 :); have q38 := (fun (q37 : ShelfModel.Sample) => q6 (q14.run (q21.run
        (q24.run (q28.run q37)))) :); have q39 := (@Transfer.Prog.models_assumeProof q28.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) I) h (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q21.run (q24.run (q28.run i)))))⟩, q2
        (q5.run (q14.run (q21.run (q24.run (q28.run i)))))⟩, q7 (q14.run (q21.run (q24.run (q28.run i))))⟩, q2 (q5.run (q14.run (q21.run (q24.run (q28.run i)))))⟩) q38 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q35 (Rep.reidx q27 q28)) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q17 _ A _ (fun i => q15 (q21.run (q24.run (q28.run i)))) q39 (@Rep.reidx _ q17 _ A _ (@Rep.reidx _ q17 _ A _
        (@Rep.reidx _ q17 _ A q15 q16 q21) q24) q28) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ q9 _ k _ _ q33 q32)
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q22 q23 q24) q28)) :); have q66 := (@Transfer.Prog.models_push q28.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q17
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q17 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) I) h) A) (pm k f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q21.run (q24.run (q28.run i)))))⟩, q2 (q5.run
        (q14.run (q21.run (q24.run (q28.run i)))))⟩, q7 (q14.run (q21.run (q24.run (q28.run i))))⟩, q2 (q5.run (q14.run (q21.run (q24.run (q28.run i)))))⟩, q6 (q14.run (q21.run (q24.run (q28.run i))))⟩, q15 (q21.run (q24.run (q28.run i)))⟩)
        (fun (x50 : ShelfModel.Sample) => @DFunLike.coe ((q2 (q5.run (q14.run (q21.run (q24.run (q28.run x50))))) → q2 (q5.run (q14.run (q21.run (q24.run (q28.run x50))))) → (q7 (q14.run (q21.run (q24.run (q28.run x50))))).K) ≃ Matrix (q2
        (q5.run (q14.run (q21.run (q24.run (q28.run x50)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x50)))))) (q7 (q14.run (q21.run (q24.run (q28.run x50))))).K) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x50))))) → q2
        (q5.run (q14.run (q21.run (q24.run (q28.run x50))))) → (q7 (q14.run (q21.run (q24.run (q28.run x50))))).K) (fun x => Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x50)))))) (q2 (q5.run (q14.run (q21.run (q24.run
        (q28.run x50)))))) (q7 (q14.run (q21.run (q24.run (q28.run x50))))).K) _ Matrix.of (fun (x51 : q2 (q5.run (q14.run (q21.run (q24.run (q28.run x50)))))) => fun (x52 : q2 (q5.run (q14.run (q21.run (q24.run (q28.run x50)))))) => @ite
        ((q7 (q14.run (q21.run (q24.run (q28.run x50))))).K) (x51 = DFunLike.coe (q22 (q24.run (q28.run x50))) x52) (Classical.propDecidable (x51 = DFunLike.coe (q22 (q24.run (q28.run x50))) x52)) 1 0)) q40 q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q17 _ (A * pm k f) _ (fun (x51 : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q2 (q5.run (q14.run
        (q21.run (q24.run (q28.run x51)))))) (q7 (q14.run (q21.run (q24.run (q28.run x51))))).K) (Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q7 (q14.run
        (q21.run (q24.run (q28.run x51))))).K) (Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q7 (q14.run (q21.run (q24.run (q28.run x51))))).K)
        (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) ((q7
        (q14.run (q21.run (q24.run (q28.run x51))))).K) (Fintype.ofFinite (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51))))))) _ _) (q15 (q21.run (q24.run (q28.run x51)))) (@DFunLike.coe ((q2 (q5.run (q14.run (q21.run (q24.run
        (q28.run x51))))) → q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51))))) → (q7 (q14.run (q21.run (q24.run (q28.run x51))))).K) ≃ Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q2 (q5.run (q14.run (q21.run
        (q24.run (q28.run x51)))))) (q7 (q14.run (q21.run (q24.run (q28.run x51))))).K) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51))))) → q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51))))) → (q7 (q14.run (q21.run (q24.run
        (q28.run x51))))).K) (fun x => Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) (q7 (q14.run (q21.run (q24.run (q28.run x51))))).K) _ Matrix.of (fun (x52 : q2
        (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) => fun (x53 : q2 (q5.run (q14.run (q21.run (q24.run (q28.run x51)))))) => @ite ((q7 (q14.run (q21.run (q24.run (q28.run x51))))).K) (x52 = DFunLike.coe (q22 (q24.run
        (q28.run x51))) x53) (Classical.propDecidable (x52 = DFunLike.coe (q22 (q24.run (q28.run x51))) x53)) 1 0))) q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q66) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _
        (fun i => q25 (q28.run i)) q67 (@Rep.reidx _ I _ i q25 q26 q28) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ j _ q29 q68 q30 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q17 _ A _ (fun i => q15 (q21.run (q24.run (q28.run i)))) q35 (@Rep.reidx _ q17 _ A _ (@Rep.reidx _ q17 _ A _ (@Rep.reidx _ q17 _ A q15 q16 q21) q24) q28) :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => q25 (q28.run i)) q71 (@Rep.reidx _ I _ i q25 q26 q28) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) _ f _ (fun i => q22 (q24.run (q28.run i))) q34
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q22 q23 q24) q28) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ q29 q73 q30 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HEquiv.eval._proof_1 I I f j) _ q74 :); have q76 := (@Transfer.Prog.models_push q28.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) × ρ.1.1.1.2) (fun ρ => ρ.1.1.1.2) I
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) A) i) (HEquiv.eval f j) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q21.run (q24.run (q28.run i)))))⟩, q2 (q5.run (q14.run
        (q21.run (q24.run (q28.run i)))))⟩, q7 (q14.run (q21.run (q24.run (q28.run i))))⟩, q15 (q21.run (q24.run (q28.run i)))⟩, q25 (q28.run i)⟩) (fun i => DFunLike.coe (q22 (q24.run (q28.run i))) (q29 i)) q72 q75 :);
        have q77 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q69) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q76) :);
        have q81 : (∀ (q78 : ShelfModel.Sample), @Eq ((q7 (q14.run (q21.run (q24.run (q28.run q78))))).K) (@HMul.hMul (Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q2 (q5.run (q14.run (q21.run (q24.run
          (q28.run q78)))))) (q7 (q14.run (q21.run (q24.run (q28.run q78))))).K) (Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q7 (q14.run (q21.run (q24.run
          (q28.run q78))))).K) (Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q7 (q14.run (q21.run (q24.run (q28.run q78))))).K)
          (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) ((q7
          (q14.run (q21.run (q24.run (q28.run q78))))).K) (Fintype.ofFinite (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78))))))) _ _) (q15 (q21.run (q24.run (q28.run q78)))) (@DFunLike.coe ((q2 (q5.run (q14.run (q21.run (q24.run
          (q28.run q78))))) → q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78))))) → (q7 (q14.run (q21.run (q24.run (q28.run q78))))).K) ≃ Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q2 (q5.run (q14.run (q21.run
          (q24.run (q28.run q78)))))) (q7 (q14.run (q21.run (q24.run (q28.run q78))))).K) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78))))) → q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78))))) → (q7 (q14.run (q21.run (q24.run
          (q28.run q78))))).K) (fun x => Matrix (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) (q7 (q14.run (q21.run (q24.run (q28.run q78))))).K) _ Matrix.of (fun
          (x63 : q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) => fun (x64 : q2 (q5.run (q14.run (q21.run (q24.run (q28.run q78)))))) => @ite ((q7 (q14.run (q21.run (q24.run (q28.run q78))))).K) (x63 = DFunLike.coe (q22 (q24.run
          (q28.run q78))) x64) (Classical.propDecidable (x63 = DFunLike.coe (q22 (q24.run (q28.run q78))) x64)) 1 0)) (q25 (q28.run q78)) (q29 q78)) (q15 (q21.run (q24.run (q28.run q78))) (q25 (q28.run q78)) (DFunLike.coe (q22 (q24.run
          (q28.run q78))) (q29 q78)))) := (fun (q78 : ShelfModel.Sample) => let q79 := (q21.run (q24.run (q28.run q78)) :); (@q0 _ (q6 (q14.run q79)) (q7 (q14.run q79)) (q15 q79) (q22 (q24.run (q28.run q78))) (q25 (q28.run q78))
        (q29 q78) :) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q77 q81) :) :); (Transfer.discharge _ _ _ _ _ q27 q83 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) q84 :) :);
        (Transfer.discharge _ _ (HPerm I) _ _ q20 q86 :) :); (Transfer.discharge _ _ q17 _ _ q13 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) StationField) q88 :) :);
        (Transfer.dischargeProof _ _ _ h _ q4 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
      exact Transfer.doneClose _ _ q93); clear k I h mul_pm_apply A f i j; intro I h k A f i j); classical
  let := Fintype.ofFinite I
  simp [Matrix.mul_apply]

theorem pm_mul_apply (f : HPerm I) (A : k.mat I I) (i j : I) :
    (k.pm f * A) (f i) j = A i j := by
  (suffices q0 : ∀ {x8 : Type}, ∀ [x9 : Finite x8], ∀ {x10 : StationField}, ∀ (x11 : x8 ≃ x8), ∀ (x12 : Matrix x8 x8 x10.K), ∀ (x13 : x8), ∀ (x14 : x8), @Eq x10.K (@HMul.hMul (Matrix x8 x8 x10.K) (Matrix x8 x8 x10.K) (Matrix x8 x8 x10.K)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 x10.K (@Fintype.ofFinite x8 (@instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, x8⟩, x8⟩, x10⟩, x8⟩, x9⟩) (@DFunLike.coe
     ((x8 → x8 → x10.K) ≃ Matrix x8 x8 x10.K) (x8 → x8 → x10.K) (fun x => Matrix x8 x8 x10.K) _ Matrix.of (fun (x15 : x8) => fun (x16 : x8) => @ite x10.K (x15 = DFunLike.coe x11 x16) (Classical.propDecidable
     (x15 = DFunLike.coe x11 x16)) 1 0))) x12))) _ _) (@DFunLike.coe ((x8 → x8 → x10.K) ≃ Matrix x8 x8 x10.K) (x8 → x8 → x10.K) (fun x => Matrix x8 x8 x10.K) _ Matrix.of (fun (x15 : x8) => fun (x16 : x8) => @ite x10.K
     (x15 = DFunLike.coe x11 x16) (Classical.propDecidable (x15 = DFunLike.coe x11 x16)) 1 0)) x12 (DFunLike.coe x11 x13) x14) (x12 x13 x14) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed StationField
      have q30 := @instCoeFunElMatForallForallK._proof_1 k I I (pm k f * A) (HEquiv.eval f i) j
      have q35 := @instHMulElMatOfHFinite._proof_2 k I _ I h (pm k f) A
      have q62 := fun (q39 : ShelfModel.Stage) => have q60 := (fun (q40 : ShelfModel.Sample → Type) (q41 : Rep q39 I q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q40 q42 q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q43 :);
        have q59 := (fun (q45 : Reidx q39) (q46 : (i : ShelfModel.Sample) → q40 (q45.run i) ≃ q40 (q45.run i)) (q47 : Rep q45.stage f q46) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q40 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q41 q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q40 (q45.run i)) q50 (Rep.reidx q41 q45) :);
        have q57 := (fun (q48 : ShelfModel.Sample → StationField) (q49 : Rep q45.stage k q48) => have q51 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q48 q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q46 q51 q47 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q48 q53 q49 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q54 :);
        have q56 := (@Transfer.Prog.fits q45.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (x13 : ρ.1.1.2) => fun (x14 : ρ.1.1.2) => @ite ρ.1.2.K (x13 = DFunLike.coe ρ.2 x14) (Classical.propDecidable (x13 = DFunLike.coe ρ.2 x14)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q40 (q45.run i)⟩, q48 i⟩, q46 i⟩) q52 q55 :); (Transfer.doneBase q45.stage _ q56 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q45.stage (Type 1) StationField) q57 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q44 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 1) Type) q60 :)
      have q73 := @instCoeFunElMatForallForallK._proof_1 k I I A i j
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q90 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q5.run i)) q10 (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q88 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) => have q87 := (fun
        (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run i)) ≃ q2 (q5.run (q13.run i))) (q15 : Rep q13.stage f q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run
        (q13.run i))) q16 (Rep.reidx (Rep.reidx q3 q5) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ (fun i => q7 (q13.run i)) q17 (Rep.reidx q8 q13) :); have q19 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q86 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q13.run (q20.run i)))) (q2 (q5.run (q13.run (q20.run i)))) (q7 (q13.run (q20.run i))).K)
        (q22 : Rep q20.stage A q21) => have q84 := (fun (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q20.run (q23.run i))))) (q25 : Rep q23.stage i q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q13) q20) q23 :); have q83 := (fun (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q20.run (q23.run (q27.run i)))))) (q29 : Rep q27.stage j q28) => have q31 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q8 q13) q20) q23) q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q13.run (q20.run (q23.run (q27.run i))))))
        (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ I _ q26 q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q13.run (q20.run (q23.run (q27.run i)))))) q32
        (Rep.reidx q26 q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ (fun i => q7 (q13.run (q20.run (q23.run (q27.run i))))) q33 q31 :); have q37 := (fun (q36 : ShelfModel.Sample) => q6 (q13.run (q20.run
        (q23.run (q27.run q36)))) :); have q38 := (@Transfer.Prog.models_assumeProof q27.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) I) h (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q20.run (q23.run (q27.run i)))))⟩, q2
        (q5.run (q13.run (q20.run (q23.run (q27.run i)))))⟩, q7 (q13.run (q20.run (q23.run (q27.run i))))⟩, q2 (q5.run (q13.run (q20.run (q23.run (q27.run i)))))⟩) q37 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q34 (Rep.reidx q26 q27)) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ (fun i => q7 (q13.run (q20.run (q23.run (q27.run i))))) q32 q31 :); have q64 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q14 q15 q20) q23) q27 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ (fun i => q14 (q20.run (q23.run (q27.run i)))) q63 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q65 :);
        have q67 := (@Transfer.Prog.models_push q27.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (mat k I I)
        (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) I) h) (pm k f) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q20.run (q23.run (q27.run i)))))⟩, q2 (q5.run (q13.run (q20.run
        (q23.run (q27.run i)))))⟩, q7 (q13.run (q20.run (q23.run (q27.run i))))⟩, q2 (q5.run (q13.run (q20.run (q23.run (q27.run i)))))⟩, q6 (q13.run (q20.run (q23.run (q27.run i))))⟩) (fun (x51 : ShelfModel.Sample) => @DFunLike.coe ((q2
        (q5.run (q13.run (q20.run (q23.run (q27.run x51))))) → q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51))))) → (q7 (q13.run (q20.run (q23.run (q27.run x51))))).K) ≃ Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51))))))
        (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51)))))) (q7 (q13.run (q20.run (q23.run (q27.run x51))))).K) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51))))) → q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51))))) → (q7
        (q13.run (q20.run (q23.run (q27.run x51))))).K) (fun x => Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51)))))) (q7 (q13.run (q20.run (q23.run
        (q27.run x51))))).K) _ Matrix.of (fun (x52 : q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51)))))) => fun (x53 : q2 (q5.run (q13.run (q20.run (q23.run (q27.run x51)))))) => @ite ((q7 (q13.run (q20.run (q23.run
        (q27.run x51))))).K) (x52 = DFunLike.coe (q14 (q20.run (q23.run (q27.run x51)))) x53) (Classical.propDecidable (x52 = DFunLike.coe (q14 (q20.run (q23.run (q27.run x51)))) x53)) 1 0)) q38 q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat k I I) _ A _ (fun i => q21 (q23.run (q27.run i))) q67 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q21 q22 q23) q27) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I I) _ (pm k f * A) _ (fun (x53 : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q2 (q5.run
        (q13.run (q20.run (q23.run (q27.run x53)))))) (q7 (q13.run (q20.run (q23.run (q27.run x53))))).K) (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q7
        (q13.run (q20.run (q23.run (q27.run x53))))).K) (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q7 (q13.run (q20.run (q23.run (q27.run x53))))).K)
        (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) ((q7
        (q13.run (q20.run (q23.run (q27.run x53))))).K) (Fintype.ofFinite (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53))))))) _ _) (@DFunLike.coe ((q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53))))) → q2 (q5.run (q13.run
        (q20.run (q23.run (q27.run x53))))) → (q7 (q13.run (q20.run (q23.run (q27.run x53))))).K) ≃ Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q7 (q13.run
        (q20.run (q23.run (q27.run x53))))).K) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53))))) → q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53))))) → (q7 (q13.run (q20.run (q23.run (q27.run x53))))).K) (fun x => Matrix (q2
        (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) (q7 (q13.run (q20.run (q23.run (q27.run x53))))).K) _ Matrix.of (fun (x54 : q2 (q5.run (q13.run (q20.run (q23.run
        (q27.run x53)))))) => fun (x55 : q2 (q5.run (q13.run (q20.run (q23.run (q27.run x53)))))) => @ite ((q7 (q13.run (q20.run (q23.run (q27.run x53))))).K) (x54 = DFunLike.coe (q14 (q20.run (q23.run (q27.run x53)))) x55)
        (Classical.propDecidable (x54 = DFunLike.coe (q14 (q20.run (q23.run (q27.run x53)))) x55)) 1 0)) (q21 (q23.run (q27.run x53)))) q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q68) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HEquiv.eval._proof_1 I I f i) _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q33 q64) (@Rep.reidx _ I _ i q24 q25 q27)) :); have q71 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) (pm k f * A)) (HEquiv.eval f i) (fun (x55 : ShelfModel.Sample) => @Sigma.mk
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))⟩, q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))⟩, q7
        (q13.run (q20.run (q23.run (q27.run x55))))⟩) (@HMul.hMul (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q7 (q13.run (q20.run (q23.run
        (q27.run x55))))).K) (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q7 (q13.run (q20.run (q23.run (q27.run x55))))).K) (Matrix (q2 (q5.run (q13.run
        (q20.run (q23.run (q27.run x55)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q7 (q13.run (q20.run (q23.run (q27.run x55))))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q13.run (q20.run (q23.run
        (q27.run x55)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) ((q7 (q13.run (q20.run (q23.run (q27.run x55))))).K) (Fintype.ofFinite (q2 (q5.run (q13.run
        (q20.run (q23.run (q27.run x55))))))) _ _) (@DFunLike.coe ((q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55))))) → q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55))))) → (q7 (q13.run (q20.run (q23.run
        (q27.run x55))))).K) ≃ Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q7 (q13.run (q20.run (q23.run (q27.run x55))))).K) (q2 (q5.run (q13.run (q20.run
        (q23.run (q27.run x55))))) → q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55))))) → (q7 (q13.run (q20.run (q23.run (q27.run x55))))).K) (fun x => Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) (q2 (q5.run
        (q13.run (q20.run (q23.run (q27.run x55)))))) (q7 (q13.run (q20.run (q23.run (q27.run x55))))).K) _ Matrix.of (fun (x56 : q2 (q5.run (q13.run (q20.run (q23.run (q27.run x55)))))) => fun (x57 : q2 (q5.run (q13.run (q20.run (q23.run
        (q27.run x55)))))) => @ite ((q7 (q13.run (q20.run (q23.run (q27.run x55))))).K) (x56 = DFunLike.coe (q14 (q20.run (q23.run (q27.run x55)))) x57) (Classical.propDecidable (x56 = DFunLike.coe (q14 (q20.run (q23.run
        (q27.run x55)))) x57)) 1 0)) (q21 (q23.run (q27.run x55))))) (fun i => DFunLike.coe (q14 (q20.run (q23.run (q27.run i)))) (q24 (q27.run i))) q69 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2) I _ j _ q28 q71 q29 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I I) _ A _ (fun i => q21 (q23.run (q27.run i))) q34 (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q21 q22 q23) q27) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => q24 (q27.run i)) q74 (Rep.reidx q25 q27) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2) I _ j _ q28 q75 q29 :); have q77 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q72) (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q76) :);
        have q81 : (∀ (q78 : ShelfModel.Sample), @Eq ((q7 (q13.run (q20.run (q23.run (q27.run q78))))).K) (@HMul.hMul (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q2 (q5.run (q13.run (q20.run (q23.run
          (q27.run q78)))))) (q7 (q13.run (q20.run (q23.run (q27.run q78))))).K) (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q7 (q13.run (q20.run (q23.run
          (q27.run q78))))).K) (Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q7 (q13.run (q20.run (q23.run (q27.run q78))))).K)
          (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) ((q7
          (q13.run (q20.run (q23.run (q27.run q78))))).K) (Fintype.ofFinite (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78))))))) _ _) (@DFunLike.coe ((q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78))))) → q2 (q5.run (q13.run
          (q20.run (q23.run (q27.run q78))))) → (q7 (q13.run (q20.run (q23.run (q27.run q78))))).K) ≃ Matrix (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q7 (q13.run
          (q20.run (q23.run (q27.run q78))))).K) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78))))) → q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78))))) → (q7 (q13.run (q20.run (q23.run (q27.run q78))))).K) (fun x => Matrix (q2
          (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) (q7 (q13.run (q20.run (q23.run (q27.run q78))))).K) _ Matrix.of (fun (x63 : q2 (q5.run (q13.run (q20.run (q23.run
          (q27.run q78)))))) => fun (x64 : q2 (q5.run (q13.run (q20.run (q23.run (q27.run q78)))))) => @ite ((q7 (q13.run (q20.run (q23.run (q27.run q78))))).K) (x63 = DFunLike.coe (q14 (q20.run (q23.run (q27.run q78)))) x64)
          (Classical.propDecidable (x63 = DFunLike.coe (q14 (q20.run (q23.run (q27.run q78)))) x64)) 1 0)) (q21 (q23.run (q27.run q78))) (DFunLike.coe (q14 (q20.run (q23.run (q27.run q78)))) (q24 (q27.run q78))) (q28 q78)) (q21 (q23.run
          (q27.run q78)) (q24 (q27.run q78)) (q28 q78))) := (fun (q78 : ShelfModel.Sample) => let q79 := (q20.run (q23.run (q27.run q78)) :); (@q0 _ (q6 (q13.run q79)) (q7 (q13.run q79)) (q14 q79) (q21 (q23.run (q27.run q78))) (q24
        (q27.run q78)) (q28 q78) :) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q77 q81) :) :); (Transfer.discharge _ _ _ _ _ q26 q83 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q13) q20) q84 :) :); (Transfer.discharge _ _ (mat k I I) _ _ q19 q86 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q12 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
        (Type 1) StationField) q88 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
      exact Transfer.doneClose _ _ q93); clear k I h pm_mul_apply f A i j; intro I h k f A i j); classical
  let := Fintype.ofFinite I
  simp [Matrix.mul_apply]

variable (k)

theorem pm_mul (f g : HPerm I) : k.pm (f*g) = k.pm f * k.pm g := by
  (suffices q0 : ∀ {x6 : Type}, ∀ [x7 : Finite x6], ∀ (x8 : StationField), ∀ (x9 : x6 ≃ x6), ∀ (x10 : x6 ≃ x6), @Eq (Matrix x6 x6 x8.K) (@DFunLike.coe ((x6 → x6 → x8.K) ≃ Matrix x6 x6 x8.K) (x6 → x6 → x8.K) (fun x =>
     Matrix x6 x6 x8.K) _ Matrix.of (fun (i : x6) => fun (j : x6) => @ite x8.K (i = DFunLike.coe (Equiv.trans x9 x10) j) (Classical.propDecidable (i = DFunLike.coe (Equiv.trans x9 x10) j)) 1 0)) (@HMul.hMul (Matrix x6 x6 x8.K)
     (Matrix x6 x6 x8.K) (Matrix x6 x6 x8.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x6 x6 x6 x8.K (@Fintype.ofFinite x6 (@instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, x6⟩, x6⟩, x8⟩, x6⟩, x7⟩) (@DFunLike.coe
     ((x6 → x6 → x8.K) ≃ Matrix x6 x6 x8.K) (x6 → x6 → x8.K) (fun x => Matrix x6 x6 x8.K) _ Matrix.of (fun (i : x6) => fun (j : x6) => @ite x8.K (i = DFunLike.coe x10 j) (Classical.propDecidable (i = DFunLike.coe x10 j)) 1 0)))
     (@DFunLike.coe ((x6 → x6 → x8.K) ≃ Matrix x6 x6 x8.K) (x6 → x6 → x8.K) (fun x => Matrix x6 x6 x8.K) _ Matrix.of (fun (i : x6) => fun (j : x6) => @ite x8.K (i = DFunLike.coe x9 j) (Classical.propDecidable
     (i = DFunLike.coe x9 j)) 1 0))))) _ _) (@DFunLike.coe ((x6 → x6 → x8.K) ≃ Matrix x6 x6 x8.K) (x6 → x6 → x8.K) (fun x => Matrix x6 x6 x8.K) _ Matrix.of (fun (i : x6) => fun (j : x6) => @ite x8.K (i = DFunLike.coe x10 j)
     (Classical.propDecidable (i = DFunLike.coe x10 j)) 1 0)) (@DFunLike.coe ((x6 → x6 → x8.K) ≃ Matrix x6 x6 x8.K) (x6 → x6 → x8.K) (fun x => Matrix x6 x6 x8.K) _ Matrix.of (fun (i : x6) => fun (j : x6) => @ite x8.K (i = DFunLike.coe x9 j)
     (Classical.propDecidable (i = DFunLike.coe x9 j)) 1 0))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed StationField
      have q45 := fun (q22 : ShelfModel.Stage) => have q43 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 I q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q23
        (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q23 q25 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q26 :);
        have q42 := (fun (q28 : Reidx q22) (q29 : (i : ShelfModel.Sample) → q23 (q28.run i) ≃ q23 (q28.run i)) (q30 : Rep q28.stage (f * g) q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => q23 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q23 (q28.run i)) q33
        (Rep.reidx q24 q28) :); have q40 := (fun (q31 : ShelfModel.Sample → StationField) (q32 : Rep q28.stage k q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q31 q33 q32 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ (f * g) _ q29 q34 q30 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q31 q36 q32 :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q37 :); have q39 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j) (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) (f * g)) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q23 (q28.run i)⟩, q31 i⟩, q29 i⟩) q35 q38 :); (Transfer.doneBase q28.stage _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28.stage (Type 1) StationField) q40 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q27 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q43 :)
      have q55 := @instHMulElMatOfHFinite._proof_2 k I _ I h (pm k f) (pm k g)
      have q82 := fun (q59 : ShelfModel.Stage) => have q80 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q59 I q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q60
        (@Transfer.Prog.models_empty q59) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q60 q62 q61 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q63 :);
        have q79 := (fun (q65 : Reidx q59) (q66 : (i : ShelfModel.Sample) → q60 (q65.run i) ≃ q60 (q65.run i)) (q67 : Rep q65.stage f q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q60 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q61 q65) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q60 (q65.run i)) q70 (Rep.reidx q61 q65) :);
        have q77 := (fun (q68 : ShelfModel.Sample → StationField) (q69 : Rep q65.stage k q68) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q68 q70 q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q66 q71 q67 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q68 q73 q69 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q74 :);
        have q76 := (@Transfer.Prog.fits q65.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j) (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) f) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q60 (q65.run i)⟩, q68 i⟩, q66 i⟩) q72 q75 :); (Transfer.doneBase q65.stage _ q76 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q65.stage (Type 1) StationField) q77 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q64 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q80 :)
      have q108 := fun (q85 : ShelfModel.Stage) => have q106 := (fun (q86 : ShelfModel.Sample → Type) (q87 : Rep q85 I q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q86
        (@Transfer.Prog.models_empty q85) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q86 q88 q87 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q89 :);
        have q105 := (fun (q91 : Reidx q85) (q92 : (i : ShelfModel.Sample) → q86 (q91.run i) ≃ q86 (q91.run i)) (q93 : Rep q91.stage g q92) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => q86 (q91.run i)) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q87 q91) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q86 (q91.run i)) q96
        (Rep.reidx q87 q91) :); have q103 := (fun (q94 : ShelfModel.Sample → StationField) (q95 : Rep q91.stage k q94) => have q97 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q94 q96 q95 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ g _ q92 q97 q93 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ q94 q99 q95 :); have q101 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q100 :); have q102 := (@Transfer.Prog.fits q91.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x =>
        Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j) (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) g) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q86 (q91.run i)⟩, q94 i⟩, q92 i⟩) q98 q101 :); (Transfer.doneBase q91.stage _ q102 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q91.stage (Type 1) StationField) q103 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q90 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 1) Type) q106 :)
      have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q120 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q5.run i)) q10 (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q118 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) => have q117 := (fun
        (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run i)) ≃ q2 (q5.run (q13.run i))) (q15 : Rep q13.stage g q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run
        (q13.run i))) q16 (Rep.reidx (Rep.reidx q3 q5) q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q17 :); have q116 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run
        (q19.run i))) ≃ q2 (q5.run (q13.run (q19.run i)))) (q21 : Rep q19.stage f q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q13.run (q19.run i))))
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q19) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q13.run (q19.run i)))) q46
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q19) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q13.run (q19.run i)))) q47 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q13) q19) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv I I) _ g _ (fun i => q14 (q19.run i)) q48 (@Rep.reidx _ _ _ g q14 q15 q19) :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv I I) _ f _ q20 q49 q21 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 I I I g f) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ k _ (fun i =>
        q7 (q13.run (q19.run i))) q46 (Rep.reidx (Rep.reidx q8 q13) q19) :); have q53 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) (f * g) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q13.run (q19.run i)))⟩, q7 (q13.run
        (q19.run i))⟩) (fun i => Equiv.trans (q14 (q19.run i)) (q20 i)) q52 q51 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q53 :); have q57 := (fun (q56 : ShelfModel.Sample) => q6 (q13.run
        (q19.run q56)) :); have q58 := (@Transfer.Prog.models_assumeProof q19.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) I) h (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q19.run i)))⟩, q2 (q5.run (q13.run
        (q19.run i)))⟩, q7 (q13.run (q19.run i))⟩, q2 (q5.run (q13.run (q19.run i)))⟩) q57 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ _ _ q9 _ k _ _ q47 (Rep.reidx (Rep.reidx q8 q13) q19)) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q13) q19)) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q20 q52 q21) :); have q84 := (@Transfer.Prog.models_push q19.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) I) h) (pm k f) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q19.run i)))⟩, q2 (q5.run (q13.run (q19.run i)))⟩, q7 (q13.run (q19.run i))⟩, q2 (q5.run (q13.run
        (q19.run i)))⟩, q6 (q13.run (q19.run i))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q5.run (q13.run (q19.run i))) → q2 (q5.run (q13.run (q19.run i))) → (q7 (q13.run (q19.run i))).K) ≃ Matrix (q2 (q5.run (q13.run
        (q19.run i)))) (q2 (q5.run (q13.run (q19.run i)))) (q7 (q13.run (q19.run i))).K) (q2 (q5.run (q13.run (q19.run i))) → q2 (q5.run (q13.run (q19.run i))) → (q7 (q13.run (q19.run i))).K) (fun x => Matrix (q2 (q5.run (q13.run
        (q19.run i)))) (q2 (q5.run (q13.run (q19.run i)))) (q7 (q13.run (q19.run i))).K) _ Matrix.of (fun (x44 : q2 (q5.run (q13.run (q19.run i)))) => fun (j : q2 (q5.run (q13.run (q19.run i)))) => @ite ((q7 (q13.run (q19.run i))).K)
        (x44 = DFunLike.coe (q20 i) j) (Classical.propDecidable (x44 = DFunLike.coe (q20 i) j)) 1 0)) q58 q83 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q108) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ _ q52
        (@Rep.reidx _ _ _ g q14 q15 q19)) :); have q110 := (@Transfer.Prog.models_push q19.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat k I I)
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun
        (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) => Finite ρ.1.1.2) (HFinite I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun
        (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) q9
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) I) k) I) h) (pm k f)) (pm k g) (fun (i : ShelfModel.Sample) => @Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q19.run i)))⟩, q2 (q5.run (q13.run (q19.run i)))⟩, q7 (q13.run (q19.run i))⟩, q2 (q5.run (q13.run (q19.run i)))⟩, q6 (q13.run (q19.run i))⟩)
        (@DFunLike.coe ((q2 (q5.run (q13.run (q19.run i))) → q2 (q5.run (q13.run (q19.run i))) → (q7 (q13.run (q19.run i))).K) ≃ Matrix (q2 (q5.run (q13.run (q19.run i)))) (q2 (q5.run (q13.run (q19.run i)))) (q7 (q13.run (q19.run i))).K)
        (q2 (q5.run (q13.run (q19.run i))) → q2 (q5.run (q13.run (q19.run i))) → (q7 (q13.run (q19.run i))).K) (fun x => Matrix (q2 (q5.run (q13.run (q19.run i)))) (q2 (q5.run (q13.run (q19.run i)))) (q7 (q13.run
        (q19.run i))).K) _ Matrix.of (fun (x47 : q2 (q5.run (q13.run (q19.run i)))) => fun (j : q2 (q5.run (q13.run (q19.run i)))) => @ite ((q7 (q13.run (q19.run i))).K) (x47 = DFunLike.coe (q20 i) j) (Classical.propDecidable
        (x47 = DFunLike.coe (q20 i) j)) 1 0))) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q5.run (q13.run (q19.run i))) → q2 (q5.run (q13.run (q19.run i))) → (q7 (q13.run (q19.run i))).K) ≃ Matrix (q2 (q5.run (q13.run
        (q19.run i)))) (q2 (q5.run (q13.run (q19.run i)))) (q7 (q13.run (q19.run i))).K) (q2 (q5.run (q13.run (q19.run i))) → q2 (q5.run (q13.run (q19.run i))) → (q7 (q13.run (q19.run i))).K) (fun x => Matrix (q2 (q5.run (q13.run
        (q19.run i)))) (q2 (q5.run (q13.run (q19.run i)))) (q7 (q13.run (q19.run i))).K) _ Matrix.of (fun (x47 : q2 (q5.run (q13.run (q19.run i)))) => fun (j : q2 (q5.run (q13.run (q19.run i)))) => @ite ((q7 (q13.run (q19.run i))).K)
        (x47 = DFunLike.coe (q14 (q19.run i)) j) (Classical.propDecidable (x47 = DFunLike.coe (q14 (q19.run i)) j)) 1 0)) q84 q109 :); have q111 := (Transfer.tr_eq _ _ (pm k (f * g)) _ _ _ q54
        (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q110) :); have q114 := (fun (q112 : ShelfModel.Sample) => @q0 _ (q6 (q13.run (q19.run q112))) (q7 (q13.run (q19.run q112))) (q14 (q19.run q112)) (q20 q112) :); (Transfer.doneBase q19.stage _
        (Transfer.finish _ _ q111 q114) :) :); (Transfer.discharge _ _ (HPerm I) _ _ q18 q116 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q12 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
        (Type 1) StationField) q118 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :)
      exact Transfer.doneClose _ _ q123); clear k I h pm_mul f g; intro I h k g f); classical
  let := Fintype.ofFinite I
  ext i j
  by_cases hij : i = f (g j) <;> simp [Matrix.mul_apply, hij]

theorem full_pm (f : HPerm I) : Full (k.pm f) := by
  have h₁ : k.pm f * k.pm f⁻¹ = 1 := by rw [← pm_mul,mul_inv_cancel,pm_one]
  have h₂ : k.pm f⁻¹ * k.pm f = 1 := by rw [← pm_mul,inv_mul_cancel,pm_one]
  (suffices q0 : ∀ {x7 : Type}, ∀ [x8 : Finite x7], ∀ (x9 : StationField), ∀ (x10 : x7 ≃ x7), (@Eq (Matrix x7 x7 x9.K) (@HMul.hMul (Matrix x7 x7 x9.K) (Matrix x7 x7 x9.K) (Matrix x7 x7 x9.K)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x7 x7 x7 x9.K (@Fintype.ofFinite x7 (@instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, x7⟩, x7⟩, x9⟩, x7⟩, x8⟩) (@DFunLike.coe
     ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K (i = DFunLike.coe x10 j) (Classical.propDecidable (i = DFunLike.coe x10 j)) 1 0)))
     (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K (i = DFunLike.coe (Equiv.symm x10) j) (Classical.propDecidable (i = DFunLike.coe
     (Equiv.symm x10) j)) 1 0))))) _ _) (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K (i = DFunLike.coe x10 j)
     (Classical.propDecidable (i = DFunLike.coe x10 j)) 1 0)) (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K (i = DFunLike.coe
     (Equiv.symm x10) j) (Classical.propDecidable (i = DFunLike.coe (Equiv.symm x10) j)) 1 0))) (@OfNat.ofNat (Matrix x7 x7 x9.K) (nat_lit 1) (@One.toOfNat1 (Matrix x7 x7 x9.K) (@Matrix.one x7 x9.K (fun a b => Classical.propDecidable
     (a = b)) _ _)))) → (@Eq (Matrix x7 x7 x9.K) (@HMul.hMul (Matrix x7 x7 x9.K) (Matrix x7 x7 x9.K) (Matrix x7 x7 x9.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x7 x7 x7 x9.K (@Fintype.ofFinite x7 (@instHMulElMatOfHFinite._proof_3
     (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, x7⟩, x7⟩, x9⟩, x7⟩, x8⟩) (@DFunLike.coe
     ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K (i = DFunLike.coe (Equiv.symm x10) j) (Classical.propDecidable (i = DFunLike.coe
     (Equiv.symm x10) j)) 1 0))) (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K (i = DFunLike.coe x10 j) (Classical.propDecidable
     (i = DFunLike.coe x10 j)) 1 0))))) _ _) (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K (i = DFunLike.coe (Equiv.symm x10) j)
     (Classical.propDecidable (i = DFunLike.coe (Equiv.symm x10) j)) 1 0)) (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K
     (i = DFunLike.coe x10 j) (Classical.propDecidable (i = DFunLike.coe x10 j)) 1 0))) (@OfNat.ofNat (Matrix x7 x7 x9.K) (nat_lit 1) (@One.toOfNat1 (Matrix x7 x7 x9.K) (@Matrix.one x7 x9.K (fun a b => Classical.propDecidable
     (a = b)) _ _)))) → @Function.Injective (x7 → x9.K) (x7 → x9.K) (@Matrix.mulVec x7 x7 x9.K _ (@Fintype.ofFinite x7 (@Full._proof_1 (@Sigma.mk ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
     Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (⟨⟨⟨PUnit.unit, x7⟩, x9⟩, x8⟩) (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) => @ite x9.K
     (i = DFunLike.coe x10 j) (Classical.propDecidable (i = DFunLike.coe x10 j)) 1 0))))) (@DFunLike.coe ((x7 → x7 → x9.K) ≃ Matrix x7 x7 x9.K) (x7 → x7 → x9.K) (fun x => Matrix x7 x7 x9.K) _ Matrix.of (fun (i : x7) => fun (j : x7) =>
     @ite x9.K (i = DFunLike.coe x10 j) (Classical.propDecidable (i = DFunLike.coe x10 j)) 1 0))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q10 := fixed StationField
      have q17 := @instHMulElMatOfHFinite._proof_2 k I _ I h (pm k f) (pm k f⁻¹)
      let q24 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) k) I
      let q40 := mat k I I
      have q50 := fun (q26 : ShelfModel.Stage) => have q48 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q26 I q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q27 q29 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q30 :); have q47 := (fun (q32 : Reidx q26) (q33 : (i : ShelfModel.Sample) → q27
        (q32.run i) ≃ q27 (q32.run i)) (q34 : Rep q32.stage f q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q27 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q28 q32) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q27 (q32.run i)) q37 (Rep.reidx q28 q32) :); have q45 := (fun (q35 : ShelfModel.Sample → StationField) (q36 : Rep q32.stage k q35) =>
        have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ k _ q35 q37 q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ q33 q38 q34 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q10 _ k _ q35 q41 q36 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q42 :); have q44 := (@Transfer.Prog.fits q32.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe
        ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j)
        (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) k) f) q40 (fun i => ⟨⟨⟨PUnit.unit, q27 (q32.run i)⟩, q35 i⟩, q33 i⟩) q39 q43 :); (Transfer.doneBase q32.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32.stage (Type 1) StationField) q45 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q31 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q48 :)
      have q76 := fun (q53 : ShelfModel.Stage) => have q74 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q53 I q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q54 (@Transfer.Prog.models_empty q53) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q54 q56 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q57 :); have q73 := (fun (q59 : Reidx q53) (q60 : (i : ShelfModel.Sample) → q54
        (q59.run i) ≃ q54 (q59.run i)) (q61 : Rep q59.stage f⁻¹ q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q54 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q55 q59) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q54 (q59.run i)) q64 (Rep.reidx q55 q59) :); have q71 := (fun (q62 : ShelfModel.Sample → StationField) (q63 : Rep q59.stage k q62) =>
        have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ k _ q62 q64 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ (f⁻¹) _ q60 q65 q61 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ k _ q62 q67 q63 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q68 :); have q70 := (@Transfer.Prog.fits q59.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 ≃ ρ.1.2)) => @DFunLike.coe
        ((ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (ρ.1.1.2 → ρ.1.1.2 → ρ.1.2.K) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite ρ.1.2.K (i = DFunLike.coe ρ.2 j)
        (Classical.propDecidable (i = DFunLike.coe ρ.2 j)) 1 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) k) f⁻¹) q40 (fun i => ⟨⟨⟨PUnit.unit, q54 (q59.run i)⟩, q62 i⟩, q60 i⟩) q66 q69 :); (Transfer.doneBase q59.stage _ q70 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q59.stage (Type 1) StationField) q71 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q58 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 1) Type) q74 :)
      have q86 := @instHMulElMatOfHFinite._proof_2 k I _ I h (pm k f⁻¹) (pm k f)
      have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q124 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run i)) q11 (Rep.reidx q3 q6) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q12 :); have q122 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q6.stage k q8) => have q121 := (fun (q14 : Reidx q6.stage)
        (q15 : (i : ShelfModel.Sample) → q2 (q6.run (q14.run i)) ≃ q2 (q6.run (q14.run i))) (q16 : Rep q14.stage f q15) => have q19 := (fun (q18 : ShelfModel.Sample) => q7 (q14.run q18) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q2 (q6.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q6) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q14.run i))) q20
        (Rep.reidx (Rep.reidx q3 q6) q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ k _ (fun i => q8 (q14.run i)) q21 (Rep.reidx q9 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q2 (q6.run (q14.run i))) q22 (Rep.reidx (Rep.reidx q3 q6) q14) :); have q25 := (@Transfer.Prog.models_assumeProof q14.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ =>
        Finite ρ.1.1.2) _ q24 h (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q14.run i))⟩, q2 (q6.run (q14.run i))⟩, q8 (q14.run i)⟩, q2 (q6.run (q14.run i))⟩) q19 q23 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q50) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q15 (@Transfer.Prog.models_push _ _ _ q10 _ k _ _ q20 (Rep.reidx q9 q14)) q16) :); have q52 := (@Transfer.Prog.models_push q14.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q40 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite I) q24 h) (pm k f) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q14.run i))⟩, q2 (q6.run (q14.run i))⟩, q8 (q14.run i)⟩, q2 (q6.run
        (q14.run i))⟩, q7 (q14.run i)⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q6.run (q14.run i)) → q2 (q6.run (q14.run i)) → (q8 (q14.run i)).K) ≃ Matrix (q2 (q6.run (q14.run i))) (q2 (q6.run (q14.run i))) (q8 (q14.run i)).K)
        (q2 (q6.run (q14.run i)) → q2 (q6.run (q14.run i)) → (q8 (q14.run i)).K) (fun x => Matrix (q2 (q6.run (q14.run i))) (q2 (q6.run (q14.run i))) (q8 (q14.run i)).K) _ Matrix.of (fun (x36 : q2 (q6.run (q14.run i))) => fun (j : q2
        (q6.run (q14.run i))) => @ite ((q8 (q14.run i)).K) (x36 = DFunLike.coe (q15 i) j) (Classical.propDecidable (x36 = DFunLike.coe (q15 i) j)) 1 0)) q25 q51 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@hsymm._proof_1 I I f) _
        (@Transfer.Prog.models_push _ _ _ _ _ f _ q15 q21 q16) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ k _ (fun i => q8 (q14.run i)) q20 (Rep.reidx q9 q14) :);
        have q79 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) k) (f⁻¹) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q14.run i))⟩, q8 (q14.run i)⟩) (fun i => Equiv.symm (q15 i)) q78 q77 :);
        have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q79 :); have q81 := (@Transfer.Prog.models_push q14.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q40
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q40 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite I) q24 h) (pm k f)) (pm k f⁻¹) (fun (i : ShelfModel.Sample) => @Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q14.run i))⟩, q2 (q6.run (q14.run i))⟩, q8 (q14.run i)⟩, q2 (q6.run (q14.run i))⟩, q7 (q14.run i)⟩) (@DFunLike.coe ((q2 (q6.run (q14.run i)) → q2 (q6.run
        (q14.run i)) → (q8 (q14.run i)).K) ≃ Matrix (q2 (q6.run (q14.run i))) (q2 (q6.run (q14.run i))) (q8 (q14.run i)).K) (q2 (q6.run (q14.run i)) → q2 (q6.run (q14.run i)) → (q8 (q14.run i)).K) (fun x => Matrix (q2 (q6.run (q14.run i)))
        (q2 (q6.run (q14.run i))) (q8 (q14.run i)).K) _ Matrix.of (fun (x42 : q2 (q6.run (q14.run i))) => fun (j : q2 (q6.run (q14.run i))) => @ite ((q8 (q14.run i)).K) (x42 = DFunLike.coe (q15 i) j) (Classical.propDecidable
        (x42 = DFunLike.coe (q15 i) j)) 1 0))) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q6.run (q14.run i)) → q2 (q6.run (q14.run i)) → (q8 (q14.run i)).K) ≃ Matrix (q2 (q6.run (q14.run i))) (q2 (q6.run (q14.run i))) (q8
        (q14.run i)).K) (q2 (q6.run (q14.run i)) → q2 (q6.run (q14.run i)) → (q8 (q14.run i)).K) (fun x => Matrix (q2 (q6.run (q14.run i))) (q2 (q6.run (q14.run i))) (q8 (q14.run i)).K) _ Matrix.of (fun (x42 : q2 (q6.run (q14.run i))) =>
        fun (j : q2 (q6.run (q14.run i))) => @ite ((q8 (q14.run i)).K) (x42 = DFunLike.coe (Equiv.symm (q15 i)) j) (Classical.propDecidable (x42 = DFunLike.coe (Equiv.symm (q15 i)) j)) 1 0)) q52 q80 :);
        have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (instOneElMat._proof_1 k I) _ q78 :); have q83 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q81) q82 :); have q120 := (fun (q84 : Reidx q14.stage)
        (q85 : ∀ (i : ShelfModel.Sample), @Eq (Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) (@HMul.hMul (Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run
        (q84.run i)))) (q8 (q14.run (q84.run i))).K) (Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) (Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run
        (q84.run i)))) (q8 (q14.run (q84.run i))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) ((q8 (q14.run (q84.run i))).K)
        (Fintype.ofFinite (q2 (q6.run (q14.run (q84.run i))))) _ _) (@DFunLike.coe ((q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) ≃ Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2
        (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) (q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) (fun x => Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run
        (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) _ Matrix.of (fun (x46 : q2 (q6.run (q14.run (q84.run i)))) => fun (j : q2 (q6.run (q14.run (q84.run i)))) => @ite ((q8 (q14.run (q84.run i))).K) (x46 = DFunLike.coe (q15
        (q84.run i)) j) (Classical.propDecidable (x46 = DFunLike.coe (q15 (q84.run i)) j)) 1 0)) (@DFunLike.coe ((q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) ≃ Matrix (q2 (q6.run
        (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) (q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) (fun x => Matrix (q2 (q6.run (q14.run
        (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) _ Matrix.of (fun (x46 : q2 (q6.run (q14.run (q84.run i)))) => fun (j : q2 (q6.run (q14.run (q84.run i)))) => @ite ((q8 (q14.run (q84.run i))).K)
        (x46 = DFunLike.coe (Equiv.symm (q15 (q84.run i))) j) (Classical.propDecidable (x46 = DFunLike.coe (Equiv.symm (q15 (q84.run i))) j)) 1 0))) (@OfNat.ofNat (Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run
        (q84.run i)))) (q8 (q14.run (q84.run i))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) (@Matrix.one (q2 (q6.run (q14.run (q84.run i))))
        ((q8 (q14.run (q84.run i))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) => have q88 := (fun (q87 : ShelfModel.Sample) => q7 (q14.run (q84.run q87)) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q2 (q6.run (q14.run (q84.run i)))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q14) q84) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run
        (q14.run (q84.run i)))) q89 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q14) q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ k _ (fun i => q8 (q14.run (q84.run i))) q90 (Rep.reidx
        (Rep.reidx q9 q14) q84) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q14.run (q84.run i)))) q91 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q14) q84) :);
        have q93 := (@Transfer.Prog.models_assumeProof q84.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ q24 h (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q14.run (q84.run i)))⟩, q2
        (q6.run (q14.run (q84.run i)))⟩, q8 (q14.run (q84.run i))⟩, q2 (q6.run (q14.run (q84.run i)))⟩) q88 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ k _ (fun i => q8 (q14.run (q84.run i))) q89
        (Rep.reidx (Rep.reidx q9 q14) q84) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@hsymm._proof_1 I I f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q90 (@Rep.reidx _ _ _ f q15 q16 q84)) :);
        have q96 := (@Transfer.Prog.models_push q84.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) k) (f⁻¹) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q14.run (q84.run i)))⟩, q8 (q14.run (q84.run i))⟩) (fun i => Equiv.symm (q15 (q84.run i))) q94 q95 :);
        have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q96 :); have q98 := (@Transfer.Prog.models_push q84.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 })
        (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q40 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite I) q24 h) (pm k f⁻¹) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q14.run (q84.run i)))⟩, q2 (q6.run (q14.run (q84.run i)))⟩, q8 (q14.run (q84.run i))⟩, q2 (q6.run (q14.run (q84.run i)))⟩, q7 (q14.run (q84.run i))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2
        (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) ≃ Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) (q2 (q6.run (q14.run
        (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) (fun x => Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) _ Matrix.of (fun (x58 : q2
        (q6.run (q14.run (q84.run i)))) => fun (j : q2 (q6.run (q14.run (q84.run i)))) => @ite ((q8 (q14.run (q84.run i))).K) (x58 = DFunLike.coe (Equiv.symm (q15 (q84.run i))) j) (Classical.propDecidable (x58 = DFunLike.coe (Equiv.symm
        (q15 (q84.run i))) j)) 1 0)) q93 q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q94 (@Rep.reidx _ _ _ f q15 q16 q84)) :);
        have q100 := (@Transfer.Prog.models_push q84.stage ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q40 (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun
        (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q40 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) => Finite ρ.1.1.2) (HFinite I) q24 h) (pm k f⁻¹)) (pm k f) (fun
        (i : ShelfModel.Sample) => @Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q14.run
        (q84.run i)))⟩, q2 (q6.run (q14.run (q84.run i)))⟩, q8 (q14.run (q84.run i))⟩, q2 (q6.run (q14.run (q84.run i)))⟩, q7 (q14.run (q84.run i))⟩) (@DFunLike.coe ((q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run
        (q84.run i))) → (q8 (q14.run (q84.run i))).K) ≃ Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) (q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run
        (q84.run i))) → (q8 (q14.run (q84.run i))).K) (fun x => Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run (q84.run i))).K) _ Matrix.of (fun (x60 : q2 (q6.run (q14.run (q84.run i)))) => fun
        (j : q2 (q6.run (q14.run (q84.run i)))) => @ite ((q8 (q14.run (q84.run i))).K) (x60 = DFunLike.coe (Equiv.symm (q15 (q84.run i))) j) (Classical.propDecidable (x60 = DFunLike.coe (Equiv.symm (q15 (q84.run i))) j)) 1 0))) (fun
        (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) ≃ Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8
        (q14.run (q84.run i))).K) (q2 (q6.run (q14.run (q84.run i))) → q2 (q6.run (q14.run (q84.run i))) → (q8 (q14.run (q84.run i))).K) (fun x => Matrix (q2 (q6.run (q14.run (q84.run i)))) (q2 (q6.run (q14.run (q84.run i)))) (q8 (q14.run
        (q84.run i))).K) _ Matrix.of (fun (x59 : q2 (q6.run (q14.run (q84.run i)))) => fun (j : q2 (q6.run (q14.run (q84.run i)))) => @ite ((q8 (q14.run (q84.run i))).K) (x59 = DFunLike.coe (q15 (q84.run i)) j) (Classical.propDecidable
        (x59 = DFunLike.coe (q15 (q84.run i)) j)) 1 0)) q98 q99 :); have q101 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q100) (@Transfer.Prog.rep_read _ _ _ _ _ q40 (instOneElMat._proof_1 k I) _ q94) :);
        have q119 := (fun (q102 : Reidx q84.stage) (q103 : ∀ (i : ShelfModel.Sample), @Eq (Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K)
        (@HMul.hMul (Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) (Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run
        (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) (Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K)
        (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) ((q8 (q14.run (q84.run (q102.run i)))).K)
        (Fintype.ofFinite (q2 (q6.run (q14.run (q84.run (q102.run i)))))) _ _) (@DFunLike.coe ((q2 (q6.run (q14.run (q84.run (q102.run i)))) → q2 (q6.run (q14.run (q84.run (q102.run i)))) → (q8 (q14.run (q84.run (q102.run i)))).K) ≃ Matrix
        (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) (q2 (q6.run (q14.run (q84.run (q102.run i)))) → q2 (q6.run (q14.run (q84.run
        (q102.run i)))) → (q8 (q14.run (q84.run (q102.run i)))).K) (fun x => Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) _ Matrix.of (fun
        (x63 : q2 (q6.run (q14.run (q84.run (q102.run i))))) => fun (j : q2 (q6.run (q14.run (q84.run (q102.run i))))) => @ite ((q8 (q14.run (q84.run (q102.run i)))).K) (x63 = DFunLike.coe (Equiv.symm (q15 (q84.run (q102.run i)))) j)
        (Classical.propDecidable (x63 = DFunLike.coe (Equiv.symm (q15 (q84.run (q102.run i)))) j)) 1 0)) (@DFunLike.coe ((q2 (q6.run (q14.run (q84.run (q102.run i)))) → q2 (q6.run (q14.run (q84.run (q102.run i)))) → (q8 (q14.run (q84.run
        (q102.run i)))).K) ≃ Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) (q2 (q6.run (q14.run (q84.run (q102.run i)))) → q2 (q6.run (q14.run
        (q84.run (q102.run i)))) → (q8 (q14.run (q84.run (q102.run i)))).K) (fun x => Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) _ Matrix.of
        (fun (x63 : q2 (q6.run (q14.run (q84.run (q102.run i))))) => fun (j : q2 (q6.run (q14.run (q84.run (q102.run i))))) => @ite ((q8 (q14.run (q84.run (q102.run i)))).K) (x63 = DFunLike.coe (q15 (q84.run (q102.run i))) j)
        (Classical.propDecidable (x63 = DFunLike.coe (q15 (q84.run (q102.run i))) j)) 1 0))) (@OfNat.ofNat (Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run
        (q102.run i)))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) (@Matrix.one (q2 (q6.run (q14.run (q84.run
        (q102.run i))))) ((q8 (q14.run (q84.run (q102.run i)))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) => have q105 := (fun (q104 : ShelfModel.Sample) => q7 (q14.run (q84.run (q102.run q104))) :);
        have q106 := (@Transfer.Prog.models_assumeProof q102.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) k) h (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q14.run (q84.run (q102.run i))))⟩, q8 (q14.run (q84.run (q102.run i)))⟩) q105
        (@Transfer.Prog.models_push _ _ _ q10 _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q14) q84) q102))
        (@Rep.reidx _ q10 _ k _ (Rep.reidx (Rep.reidx q9 q14) q84) q102)) :); have q107 := (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q84) q102 :); have q108 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q14) q84) q102 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q14.run (q84.run (q102.run i))))) (@Transfer.Prog.models_empty q102.stage) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q10 _ k _ (fun i => q8 (q14.run (q84.run (q102.run i)))) q109 q107 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ f _ (fun i => q15 (q84.run (q102.run i))) q110 (Rep.reidx
        (@Rep.reidx _ _ _ f q15 q16 q84) q102) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q111 :); have q113 := (@Transfer.Prog.models_push q102.stage
        ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q40 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite I)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) k) h) (pm k f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q14.run (q84.run
        (q102.run i))))⟩, q8 (q14.run (q84.run (q102.run i)))⟩, q7 (q14.run (q84.run (q102.run i)))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q6.run (q14.run (q84.run (q102.run i)))) → q2 (q6.run (q14.run (q84.run
        (q102.run i)))) → (q8 (q14.run (q84.run (q102.run i)))).K) ≃ Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run (q84.run (q102.run i)))).K) (q2 (q6.run (q14.run (q84.run
        (q102.run i)))) → q2 (q6.run (q14.run (q84.run (q102.run i)))) → (q8 (q14.run (q84.run (q102.run i)))).K) (fun x => Matrix (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q2 (q6.run (q14.run (q84.run (q102.run i))))) (q8 (q14.run
        (q84.run (q102.run i)))).K) _ Matrix.of (fun (x72 : q2 (q6.run (q14.run (q84.run (q102.run i))))) => fun (j : q2 (q6.run (q14.run (q84.run (q102.run i))))) => @ite ((q8 (q14.run (q84.run (q102.run i)))).K) (x72 = DFunLike.coe (q15
        (q84.run (q102.run i))) j) (Classical.propDecidable (x72 = DFunLike.coe (q15 (q84.run (q102.run i))) j)) 1 0)) q106 q112 :); have q114 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) => @Function.Injective (ρ.1.1.1.2 → ρ.1.1.2.K) (ρ.1.1.1.2 → ρ.1.1.2.K) (@Matrix.mulVec ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K _
        (@Fintype.ofFinite ρ.1.1.1.2 (Full._proof_1 ρ)) ρ.2)) _ _ q113 :); have q117 := (fun (q115 : ShelfModel.Sample) => @q0 _ (q7 (q14.run (q84.run (q102.run q115)))) _ _ (q85 (q102.run q115)) (q103 q115) :);
        (Transfer.doneBase q102.stage _ (Transfer.finish (Full (pm k f)) _ q114 q117) :) :); (Transfer.dischargeProof _ _ _ h₂ _ q101 q119 :) :); (Transfer.dischargeProof _ _ _ h₁ _ q83 q120 :) :); (Transfer.discharge _ _
        (HPerm I) _ _ q13 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) StationField) q122 :) :); (Transfer.dischargeProof _ _ _ h _ q5 q124 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q125 :)
      exact Transfer.doneClose _ _ q127); clear k I h full_pm f h₁ h₂; intro I h k f h₁ h₂); classical
  let := Fintype.ofFinite I
  rw [Matrix.mulVec_injective_iff_isUnit,isUnit_iff_exists]
  exact ⟨_,h₁,h₂⟩

end OAI.NumberTheory.RankCircuits.Square.NF
