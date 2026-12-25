-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.SendHt

/-!
# Branch rendering
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

variable (u : Setup)

def br (σ : u.d.Br) : u.params.k.Gal := Transfer.Prog.read PUnit.{1} (fun ρ => Script.Br u.d) (fun ρ => σ) Transfer.Prog.empty (NF.Gal (params u).k) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                             exact Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => σ) _ (NF.Gal (params u).k) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1
                                               (@Transfer.tr_std _ _ _)))))

theorem br_inj : Function.Injective u.br := by
  intro σ τ h
  by_contra e
  (suffices q0 : (@Eq (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
     (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) σ τ) → False from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q3 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => σ) _ (NF.Gal (params u).k) _ q2 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q2 (@Transfer.tr_std _ _ _)))
      have q5 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => τ) _ (NF.Gal (params u).k) _ q2 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q2 (@Transfer.tr_std _ _ _)))
      have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      have q14 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ q3 _ (@Transfer.Prog.models_empty q1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ q5 _ (@Transfer.Prog.models_empty q1) :); have q12 := (fun
        (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), σ = τ) => have q11 := (Transfer.finish _ _ (@Transfer.tr_const q7.stage False) (fun (q10 : ShelfModel.Sample) => q0 (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :);
        (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_eq _ _ (br u σ) (br u τ) _ _ q4 q6) q12 :)
      exact Transfer.doneClose _ _ q14); clear h; intro h)
  exact e h

theorem br_surj : Function.Surjective u.br := by
  intro σ
  let x : Hy u.d.Br := Transfer.Prog.read ((_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ)) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Gal((field u.d).K/ℚ)) (NF.Gal
    (params u).k) Transfer.Prog.empty σ) (fixed (Script.Br u.d)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q3 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                            have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q4 : Rep q1 σ q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) (NF.Gal
                              (params u).k) _ σ _ q2 (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.fits _ (fun ρ => Gal((field u.d).K/ℚ)) (fun ρ => ρ.2) _ (fixed (Script.Br u.d)) _ q5 (@Transfer.tr_std q1 Type
                              (Script.Br u.d)) :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ (NF.Gal (params u).k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q7 :)
                            exact Transfer.doneClose _ _ q9))
  obtain ⟨τ,e⟩ := standard_of_mem Set.finite_univ (x := x) (by (suffices q0 : ∀ (x4 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
                                                                  (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
                                                                  ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
                                                                  (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))), @Membership.mem (Script.Br u.d) (Set
                                                                  (Script.Br u.d)) _ Set.univ x4 from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q3 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                                                                   have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q7 : Rep q5 σ q6) => have q8 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Gal((field u.d).K/ℚ)) (NF.Gal (params u).k) _ σ _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Gal((field u.d).K/ℚ))
                                                                     (fun ρ => ρ.2) _ (fixed (Script.Br u.d)) _ q8 (@Transfer.tr_std q5 Type (Script.Br u.d)) :); (Transfer.doneBase q5 _ q9 :) :);
                                                                     (Transfer.dischargeFixed _ _ (NF.Gal (params u).k) _ _ (@Transfer.Prog.rep_readType q5 _ _ _ _ (@Transfer.Prog.models_push q5 (PUnit.{1}) _ _ _ _ _ _
                                                                        (@Transfer.Prog.models_empty q5) (@Transfer.tr_std q5 _ _))) q10 :)
                                                                   have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q4 : Rep q1 σ q2) =>
                                                                     have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ σ _ q2
                                                                     (@Transfer.Prog.models_empty q1) q4) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Script.Br u.d) (fixed (Script.Br u.d)) _ x _ (fun i => q2 i)
                                                                     (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ Set.univ) _ _ q14 :); have q17 := (Transfer.finish _ _ q15 (fun
                                                                     (q16 : ShelfModel.Sample) => q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :);
                                                                     (Transfer.dischargeFixed _ _ (NF.Gal (params u).k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q18 :)
                                                                   exact Transfer.doneClose _ _ q20); clear σ x; intro σ); trivial)
  refine ⟨τ, ?_⟩
  dsimp [x] at e; (suffices q0 : ∀ (x6 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
                     ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))), (@Eq
                     (Script.Br u.d) x6 τ) → @Eq (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
                     ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
                     ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) τ x6 from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q3 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                      let q5 := NF.Gal (params u).k
                      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q8 : Rep q6 σ q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q5 _ σ _ q7
                        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Gal((field u.d).K/ℚ)) (fun ρ => ρ.2) _ (fixed (Script.Br u.d)) _ q9 (@Transfer.tr_std q6 Type (Script.Br u.d)) :);
                        (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q6 _ _ _ _ (@Transfer.Prog.models_push q6 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6)
                                                              (@Transfer.tr_std q6 _ _))) q11 :)
                      have q18 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                      have q19 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => τ) _ q5 _ q18 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q18 (@Transfer.tr_std _ _ _)))
                      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q4 : Rep q1 σ q2) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _
                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ σ _ q2 (@Transfer.Prog.models_empty q1) q4) :); have q15 := (Transfer.tr_eq _ _ _ _ _ _ q14 (@Transfer.tr_std q1 (Script.Br u.d) τ) :); have q24 := (fun
                        (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), q2 (q16.run i) = τ) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ (@Transfer.Prog.models_empty q16.stage) :); have q21 := (Transfer.tr_eq _ _
                        (br u τ) _ _ _ q20 (@Rep.reidx q1 q5 _ σ q2 q4 q16) :); have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 _ (q17 q22)) :); (Transfer.doneBase q16.stage _ q23 :) :);
                        (Transfer.dischargeProof _ _ _ e _ q15 q24 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                                             (@Transfer.tr_std q1 _ _))) q25 :)
                      exact Transfer.doneClose _ _ q27); clear σ x e; intro σ e); exact e.symm

set_option maxHeartbeats 4000000 in
private theorem exists_partial (A : u.d.Bop) (s : Finset u.d.Br) :
    ∃ M : u.params.branch, ∀ σ ∈ s, M (u.br σ) = u.send (A σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert σ s h ih =>
    obtain ⟨M,m⟩ := ih
    refine ⟨(Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2))
      (field u.d).K)) × (Gate → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra u.d.K Gate)) (fun ρ =>
      Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2))
      ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (field u.d).K) (fun ρ => Function.update (delta% (delta% (delta% ρ.1).1).2) σ (Represent.send (delta% (delta% ρ.1).2)
      (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2))
      (field u.d).K)) × (Gate → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra u.d.K Gate))
      (opObj u.d.S u.d.K Gate) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K)) (fun ρ =>
      Gate → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (Arr (fixed Gate) (HPerm (delta% u.h.1))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix
      ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) (Params.branch (params u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) M) (delta% u.h.5)) (A σ)) (Params.branch (params u)) (by
                (set_option backward.isDefEq.respectTransparency false in
                 let q4 := GermKit.U.standard Type
                 let q22 := opObj u.d.S u.d.K Gate
                 let q23 := params u
                 let q24 := q23.k
                 have q25 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                 let q30 := q23.L
                 have q64 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q62 := (fun
                   (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.d.S q2) => have q60 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.h.I q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q5
                   (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :);
                   have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q5 i ≃ q5 i) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q58 := (fun
                   (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Gate → q5 (q13.run i) ≃ q5 (q13.run i)) (q15 : Rep q13.stage u.h.move q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q2
                   (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q2 (q13.run i)) q16 (Rep.reidx q3 q13) :);
                   have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q17 :); have q57 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q13.run (q19.run i))) (q2
                   (q13.run (q19.run i))) (MonoidAlgebra u.d.K Gate)) (q21 : Rep q19.stage (A σ) q20) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.Gal q24) _ (fun i => Gal((field u.d).K/ℚ))
                   (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std _ _ _))) :);
                   have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q5 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q6 q13) q19) :);
                   have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q2 (q13.run (q19.run i))) q27 (Rep.reidx (Rep.reidx q3 q13) q19) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   ρ.1.2 × ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => q5 (q13.run (q19.run i)) × q2 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q29 :);
                   have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => q5 (q13.run (q19.run i)) × q2 (q13.run (q19.run i))) q31 q29 :); have q33 := (@Transfer.tr_std q19.stage StationField (field u.d) :);
                   have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q24 _ (fun i => field u.d) q32 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :);
                   have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q23) _ (fun i => Matrix (q5 (q13.run (q19.run i)) × q2 (q13.run (q19.run i))) (q5 (q13.run (q19.run i)) × q2 (q13.run (q19.run i)))
                   (field u.d).K) q26 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q55 := (fun (q38 : Reidx q19.stage) (q39 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q5 (q13.run
                   (q19.run (q38.run i))) × q2 (q13.run (q19.run (q38.run i)))) (q5 (q13.run (q19.run (q38.run i))) × q2 (q13.run (q19.run (q38.run i)))) (field u.d).K) (q40 : Rep q38.stage M q39) => have q41 := (Transfer.Prog.models_push _
                   (fun ρ => Type) q4 _ u.h.I _ (fun i => q5 (q13.run (q19.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q19) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                   Type) q4 _ u.d.S _ (fun i => q2 (q13.run (q19.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2)
                   (ρ.1.2 × ρ.2) (field u.d).K) (Params.branch q23) _ M _ q39 q42 q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) (Arr (fixed Gate) (HPerm u.h.I)) _ u.h.move _ (fun i => q14 (q19.run
                   (q38.run i))) q43 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q14 q15 q19) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q22 _ (A σ) _ (fun i => q20
                   (q38.run i)) q44 (@Rep.reidx _ q22 _ _ q20 q21 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.Gal q24) _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q38.stage)
                   (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q24 _ _ (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std _ _ _))) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                   Type) q4 _ q30 _ (fun i => q5 (q13.run (q19.run (q38.run i))) × q2 (q13.run (q19.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                   (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q19) q38)) (Rep.reidx (Rep.reidx
                   (Rep.reidx q3 q13) q19) q38))) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => q5 (q13.run (q19.run (q38.run i))) × q2 (q13.run (q19.run (q38.run i)))) q47
                   (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx
                   (Rep.reidx q6 q13) q19) q38)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q38))) :); have q49 := (@Transfer.tr_std q38.stage StationField (field u.d) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                   (fixed StationField) _ q24 _ (fun i => field u.d) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                   (Params.mat q23) _ (fun i => Matrix (q5 (q13.run (q19.run (q38.run i))) × q2 (q13.run (q19.run (q38.run i)))) (q5 (q13.run (q19.run (q38.run i))) × q2 (q13.run (q19.run (q38.run i)))) (field u.d).K) q46 q51 :);
                   have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (@Transfer.Prog.fits q38.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2)
                   (ρ.1.2 × ρ.2) (field u.d).K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.1.1.2 × ρ.1.1.1.2) (ρ.1.1.1.1.2 × ρ.1.1.1.2) (field u.d).K)
                   (fun ρ => Function.update ρ.1.1.2 σ (Represent.send ρ.1.2 ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2)
                   (field u.d).K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q22 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2)
                   (ρ.1.2 × ρ.2) (field u.d).K)) (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) (Arr (fixed Gate) (HPerm u.h.I)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2)
                   (ρ.1.2 × ρ.2) (field u.d).K) (Params.branch q23) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) M) u.h.move) (A σ))
                   (Params.branch q23) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q5 (q13.run (q19.run (q38.run i)))⟩, q2 (q13.run (q19.run (q38.run i)))⟩, q39 i⟩, q14 (q19.run (q38.run i))⟩, q20 (q38.run i)⟩) q45 q53 :);
                   (Transfer.doneBase q38.stage _ q54 :) :); (Transfer.discharge _ _ (Params.branch q23) _ _ q37 q55 :) :); (Transfer.discharge _ _ q22 _ _ q18 q57 :) :); (Transfer.discharge _ _ (Arr (fixed Gate)
                   (HPerm u.h.I)) _ _ q12 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :)
                 exact Transfer.doneClose _ _ q64))), ?_⟩
    intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτ
    · (suffices q0 : ∀ (capture : Type), ∀ (x13 : Type), ∀ (x14 : (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
         ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
         ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix
         (capture × x13) (capture × x13) (field u.d).K), ∀ (x15 : Gate → capture ≃ capture), ∀ (x16 : Matrix x13 x13 (MonoidAlgebra u.d.K Gate)), @Eq (Matrix (capture × x13) (capture × x13) (field u.d).K) (Function.update x14 τ
         (Represent.send x15 x16) τ) (Represent.send x15 x16) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard Type
          let q7 := (params u).k
          let q8 := NF.Gal q7
          let q9 := field u.d
          have q10 := NF.Gal._proof_1 (⟨PUnit.unit, q9⟩)
          let q12 := (params u).L
          let q18 := fixed StationField
          let q21 := Params.mat (params u)
          let q27 := Params.branch (params u)
          let q37 := Arr (fixed Gate) (HPerm u.h.I)
          let q44 := opObj u.d.S u.d.K Gate
          let q45 := Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
            (MonoidAlgebra u.d.K Gate)) q44 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q37 (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type) q4 Transfer.Prog.empty u.h.I) u.d.S) M) u.h.move) (A τ)
          have q101 := fun (q46 : ShelfModel.Stage) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q46) (@Transfer.tr_std q46 Type Gate) :); have q99 := (fun
            (q47 : ShelfModel.Sample → Type) (q48 : Rep q46 u.d.S q47) => have q97 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q46 u.h.I q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q49
            (@Transfer.Prog.models_empty q46) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q49 q52 q50 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q53 :);
            have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q49 i ≃ q49 i) q51 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q96 := (fun (q57 : Reidx q46)
            (q58 : (i : ShelfModel.Sample) → Gate → q49 (q57.run i) ≃ q49 (q57.run i)) (q59 : Rep q57.stage u.h.move q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run i))
            (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q48 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run i)) q60 (Rep.reidx q48 q57) :);
            have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q61 :); have q95 := (fun (q63 : Reidx q57.stage) (q64 : (i : ShelfModel.Sample) → Matrix (q47 (q57.run (q63.run i))) (q47
            (q57.run (q63.run i))) (MonoidAlgebra u.d.K Gate)) (q65 : Rep q63.stage (A τ) q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q63.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q7 _ _ (@Transfer.Prog.models_empty q63.stage) (@Transfer.tr_std _ _ q9))) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ u.h.I _ (fun i => q49 (q57.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q50 q57) q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run
            (q63.run i))) q67 (Rep.reidx (Rep.reidx q48 q57) q63) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run
            (q63.run i)) × q47 (q57.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run (q63.run i)) × q47 (q57.run
            (q63.run i))) q70 q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q71 (@Transfer.tr_std q63.stage StationField q9) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q49 (q57.run (q63.run i)) × q47 (q57.run (q63.run i))) (q49 (q57.run (q63.run i)) × q47 (q57.run
            (q63.run i))) q9.K) q66 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q94 := (fun (q76 : Reidx q63.stage) (q77 : (i : ShelfModel.Sample) → Gal(q9.K/ℚ) → Matrix (q49 (q57.run (q63.run
            (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) (q49 (q57.run (q63.run (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) q9.K) (q78 : Rep q76.stage M q77) => have q79 := (Rep.reidx (Rep.reidx
            (Rep.reidx q50 q57) q63) q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q49 (q57.run (q63.run (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) q79 :); have q81 := (Rep.reidx
            (Rep.reidx (Rep.reidx q48 q57) q63) q76 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run (q63.run (q76.run i)))) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
            Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K) q27 _ M _ q77 q82 q78 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q37 _ u.h.move _ (fun i => q58 (q63.run (q76.run i))) q83
            (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ q58 q59 q63) q76) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q44 _ (A τ) _ (fun i => q64 (q76.run i)) q84
            (@Rep.reidx _ q44 _ _ q64 q65 q76) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q7 _ _ (@Transfer.Prog.models_empty q76.stage) (@Transfer.tr_std _ _ q9))) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run (q63.run
            (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q76.stage) q79) q81)) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run (q63.run (q76.run i))) × q47 (q57.run (q63.run
            (q76.run i)))) q87 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q76.stage) q79) q81)) :);
            have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q88 (@Transfer.tr_std q76.stage StationField q9) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q49 (q57.run (q63.run (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) (q49 (q57.run (q63.run
            (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) q9.K) q86 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits q76.stage
            ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Gal(q9.K/ℚ) → Matrix
            (ρ.1.1.1.1.2 × ρ.1.1.1.2) (ρ.1.1.1.1.2 × ρ.1.1.1.2) q9.K) (fun ρ => Function.update ρ.1.1.2 τ (Represent.send ρ.1.2 ρ.2)) q45 q27 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q49 (q57.run (q63.run (q76.run i)))⟩, q47 (q57.run (q63.run
            (q76.run i)))⟩, q77 i⟩, q58 (q63.run (q76.run i))⟩, q64 (q76.run i)⟩) q85 q92 :); (Transfer.doneBase q76.stage _ q93 :) :); (Transfer.discharge _ _ q27 _ _ q75 q94 :) :); (Transfer.discharge _ _ q44 _ _ q62 q95 :) :);
            (Transfer.discharge _ _ q37 _ _ q56 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q99 :)
          have q102 := Transfer.doneClose _ _ q101
          let q103 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate))
            (fun ρ => Gal(q9.K/ℚ) → Matrix (ρ.1.1.1.1.2 × ρ.1.1.1.2) (ρ.1.1.1.1.2 × ρ.1.1.1.2) q9.K) (fun ρ => Function.update ρ.1.1.2 τ (Represent.send ρ.1.2 ρ.2)) q45 q27 q102
          have q119 := @Transfer.Prog.models_empty ShelfModel.Stage.first
          have q120 := @Transfer.tr_std ShelfModel.Stage.first StationField q9
          have q121 := Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q119 q120
          have q122 := Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q121
          have q123 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => τ) _ q8 _ q119 q122
          have q144 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q142 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
            have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q140 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) =>
            have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q13 q6 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
            (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 i × q5 i) q16 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
            StationField) q18 _ q7 _ (fun i => q9) q17 (@Transfer.tr_std q1 StationField q9) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ q21 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) q9.K) q11 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q139 := (fun (q24 : Reidx q1)
            (q25 : (i : ShelfModel.Sample) → Gal(q9.K/ℚ) → Matrix (q2 (q24.run i) × q5 (q24.run i)) (q2 (q24.run i) × q5 (q24.run i)) q9.K) (q26 : Rep q24.stage M q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
            (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type Gate) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run i))
            (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run i)) q29 (Rep.reidx q3 q24) :); have q31 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 (q24.run i) ≃ q2 (q24.run i)) q28 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q32 :); have q138 := (fun (q34 : Reidx q24.stage) (q35 : (i : ShelfModel.Sample) → Gate → q2 (q24.run (q34.run i)) ≃ q2 (q24.run (q34.run i))) (q36 : Rep q34.stage u.h.move q35) =>
            have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q6 q24) q34) :); have q39 := (Transfer.Prog.models_push _
            (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run i))) q38 (Rep.reidx (Rep.reidx q6 q24) q34) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q39 :);
            have q137 := (fun (q41 : Reidx q34.stage) (q42 : (i : ShelfModel.Sample) → Matrix (q5 (q24.run (q34.run (q41.run i)))) (q5 (q24.run (q34.run (q41.run i)))) (MonoidAlgebra u.d.K Gate)) (q43 : Rep q41.stage (A τ) q42) =>
            have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q7 _ _
            (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std _ _ q9))) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run (q34.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage)
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q24) q34) q41) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run (q41.run i)))) q105 (Rep.reidx (Rep.reidx
            (Rep.reidx q6 q24) q34) q41) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 (q24.run (q34.run
            (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run
            (q34.run (q41.run i)))) q108 q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q109 (@Transfer.tr_std q41.stage StationField q9) :); have q111 := (Transfer.Prog.rep_readType _
            (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) (q2 (q24.run
            (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) q9.K) q104 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run (q34.run (q41.run i))))
            (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q24) q34) q41) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run (q41.run i)))) q113 (Rep.reidx
            (Rep.reidx (Rep.reidx q6 q24) q34) q41) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K) q27 _ M _ (fun i => q25 (q34.run (q41.run i))) q114 (Rep.reidx
            (@Rep.reidx _ q27 _ M q25 q26 q34) q41) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q37 _ u.h.move _ (fun i => q35 (q41.run i)) q115 (Rep.reidx q36 q41) :);
            have q117 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q44 _ (A τ) _ q42 q116 q43 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q21) _ q103 _
            (fun i => Function.update (q25 (q34.run (q41.run i))) τ (Represent.send (q35 (q41.run i)) (q42 i))) q112 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q117) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ q123 _
            (@Transfer.Prog.models_empty q41.stage) :); have q125 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q21) q103)
            (br u τ) (fun i => ⟨⟨⟨PUnit.unit, Gal(q9.K/ℚ)⟩, Matrix (q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) (q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) q9.K⟩, Function.update
            (q25 (q34.run (q41.run i))) τ (Represent.send (q35 (q41.run i)) (q42 i))⟩) (fun i => τ) q118 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q21 q103 (br u τ)) _ q125 :);
            have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q24) q34) q41) :);
            have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run (q34.run (q41.run i)))) q127 (Rep.reidx (Rep.reidx (Rep.reidx q3 q24) q34) q41) :); have q129 := (Transfer.Prog.models_push _ (fun ρ =>
            Gate → ρ.2 ≃ ρ.2) q37 _ u.h.move _ (fun i => q35 (q41.run i)) q128 (Rep.reidx q36 q41) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q44 _ (A τ) _ q42 q129 q43 :);
            have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (send._proof_1 u (A τ)) _ q130 :); have q132 := (Transfer.tr_eq _ _ (ieval q103 (br u τ)) (send u (A τ)) _ _ q126 q131 :); have q135 := (fun (q133 : ShelfModel.Sample) => q0 (q2
            (q24.run (q34.run (q41.run q133)))) (q5 (q24.run (q34.run (q41.run q133)))) (q25 (q34.run (q41.run q133))) (q35 (q41.run q133)) (q42 q133) :); (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q132 q135) :) :);
            (Transfer.discharge _ _ q44 _ _ q40 q137 :) :); (Transfer.discharge _ _ q37 _ _ q33 q138 :) :); (Transfer.discharge _ _ q27 _ _ q23 q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q140 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q142 :)
          exact Transfer.doneClose _ _ q144); clear M m; intro capture capture M capture capture); simp
    · rw [←m τ hτ]
      (suffices q0 : ∀ (capture : Type), ∀ (x13 : Type), ∀ (x14 : (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
         ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
         ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix
         (capture × x13) (capture × x13) (field u.d).K), ∀ (capture_1 : Gate → capture ≃ capture) (capture_2 : Matrix x13 x13 (MonoidAlgebra u.d.K Gate)), Function.update x14 σ (Represent.send capture_1 capture_2) τ = x14 τ from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard Type
          let q7 := (params u).k
          let q8 := NF.Gal q7
          let q9 := field u.d
          have q10 := NF.Gal._proof_1 (⟨PUnit.unit, q9⟩)
          let q12 := (params u).L
          let q18 := fixed StationField
          let q21 := Params.mat (params u)
          let q27 := Params.branch (params u)
          let q37 := Arr (fixed Gate) (HPerm u.h.I)
          let q44 := opObj u.d.S u.d.K Gate
          let q45 := Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
            (MonoidAlgebra u.d.K Gate)) q44 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q37 (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type) q4 Transfer.Prog.empty u.h.I) u.d.S) M) u.h.move) (A σ)
          have q101 := fun (q46 : ShelfModel.Stage) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q46) (@Transfer.tr_std q46 Type Gate) :); have q99 := (fun
            (q47 : ShelfModel.Sample → Type) (q48 : Rep q46 u.d.S q47) => have q97 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q46 u.h.I q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q49
            (@Transfer.Prog.models_empty q46) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q49 q52 q50 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q53 :);
            have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q49 i ≃ q49 i) q51 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q96 := (fun (q57 : Reidx q46)
            (q58 : (i : ShelfModel.Sample) → Gate → q49 (q57.run i) ≃ q49 (q57.run i)) (q59 : Rep q57.stage u.h.move q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run i))
            (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q48 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run i)) q60 (Rep.reidx q48 q57) :);
            have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q61 :); have q95 := (fun (q63 : Reidx q57.stage) (q64 : (i : ShelfModel.Sample) → Matrix (q47 (q57.run (q63.run i))) (q47
            (q57.run (q63.run i))) (MonoidAlgebra u.d.K Gate)) (q65 : Rep q63.stage (A σ) q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q63.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q7 _ _ (@Transfer.Prog.models_empty q63.stage) (@Transfer.tr_std _ _ q9))) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ u.h.I _ (fun i => q49 (q57.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q50 q57) q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run
            (q63.run i))) q67 (Rep.reidx (Rep.reidx q48 q57) q63) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run
            (q63.run i)) × q47 (q57.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run (q63.run i)) × q47 (q57.run
            (q63.run i))) q70 q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q71 (@Transfer.tr_std q63.stage StationField q9) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q49 (q57.run (q63.run i)) × q47 (q57.run (q63.run i))) (q49 (q57.run (q63.run i)) × q47 (q57.run
            (q63.run i))) q9.K) q66 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q94 := (fun (q76 : Reidx q63.stage) (q77 : (i : ShelfModel.Sample) → Gal(q9.K/ℚ) → Matrix (q49 (q57.run (q63.run
            (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) (q49 (q57.run (q63.run (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) q9.K) (q78 : Rep q76.stage M q77) => have q79 := (Rep.reidx (Rep.reidx
            (Rep.reidx q50 q57) q63) q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q49 (q57.run (q63.run (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) q79 :); have q81 := (Rep.reidx
            (Rep.reidx (Rep.reidx q48 q57) q63) q76 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q47 (q57.run (q63.run (q76.run i)))) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
            Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K) q27 _ M _ q77 q82 q78 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q37 _ u.h.move _ (fun i => q58 (q63.run (q76.run i))) q83
            (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ q58 q59 q63) q76) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q44 _ (A σ) _ (fun i => q64 (q76.run i)) q84
            (@Rep.reidx _ q44 _ _ q64 q65 q76) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q7 _ _ (@Transfer.Prog.models_empty q76.stage) (@Transfer.tr_std _ _ q9))) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run (q63.run
            (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q76.stage) q79) q81)) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q49 (q57.run (q63.run (q76.run i))) × q47 (q57.run (q63.run
            (q76.run i)))) q87 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q76.stage) q79) q81)) :);
            have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q88 (@Transfer.tr_std q76.stage StationField q9) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q49 (q57.run (q63.run (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) (q49 (q57.run (q63.run
            (q76.run i))) × q47 (q57.run (q63.run (q76.run i)))) q9.K) q86 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits q76.stage
            ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Gal(q9.K/ℚ) → Matrix
            (ρ.1.1.1.1.2 × ρ.1.1.1.2) (ρ.1.1.1.1.2 × ρ.1.1.1.2) q9.K) (fun ρ => Function.update ρ.1.1.2 σ (Represent.send ρ.1.2 ρ.2)) q45 q27 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q49 (q57.run (q63.run (q76.run i)))⟩, q47 (q57.run (q63.run
            (q76.run i)))⟩, q77 i⟩, q58 (q63.run (q76.run i))⟩, q64 (q76.run i)⟩) q85 q92 :); (Transfer.doneBase q76.stage _ q93 :) :); (Transfer.discharge _ _ q27 _ _ q75 q94 :) :); (Transfer.discharge _ _ q44 _ _ q62 q95 :) :);
            (Transfer.discharge _ _ q37 _ _ q56 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q99 :)
          have q102 := Transfer.doneClose _ _ q101
          let q103 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K)) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate))
            (fun ρ => Gal(q9.K/ℚ) → Matrix (ρ.1.1.1.1.2 × ρ.1.1.1.2) (ρ.1.1.1.1.2 × ρ.1.1.1.2) q9.K) (fun ρ => Function.update ρ.1.1.2 σ (Represent.send ρ.1.2 ρ.2)) q45 q27 q102
          have q119 := @Transfer.Prog.models_empty ShelfModel.Stage.first
          have q120 := @Transfer.tr_std ShelfModel.Stage.first StationField q9
          have q121 := Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q119 q120
          have q122 := Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q121
          have q123 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => τ) _ q8 _ q119 q122
          have q140 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q138 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
            have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q136 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) =>
            have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q13 q6 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
            (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 i × q5 i) q16 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
            StationField) q18 _ q7 _ (fun i => q9) q17 (@Transfer.tr_std q1 StationField q9) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ q21 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) q9.K) q11 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q135 := (fun (q24 : Reidx q1)
            (q25 : (i : ShelfModel.Sample) → Gal(q9.K/ℚ) → Matrix (q2 (q24.run i) × q5 (q24.run i)) (q2 (q24.run i) × q5 (q24.run i)) q9.K) (q26 : Rep q24.stage M q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
            (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type Gate) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run i))
            (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run i)) q29 (Rep.reidx q3 q24) :); have q31 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 (q24.run i) ≃ q2 (q24.run i)) q28 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q32 :); have q134 := (fun (q34 : Reidx q24.stage) (q35 : (i : ShelfModel.Sample) → Gate → q2 (q24.run (q34.run i)) ≃ q2 (q24.run (q34.run i))) (q36 : Rep q34.stage u.h.move q35) =>
            have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q6 q24) q34) :); have q39 := (Transfer.Prog.models_push _
            (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run i))) q38 (Rep.reidx (Rep.reidx q6 q24) q34) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q39 :);
            have q133 := (fun (q41 : Reidx q34.stage) (q42 : (i : ShelfModel.Sample) → Matrix (q5 (q24.run (q34.run (q41.run i)))) (q5 (q24.run (q34.run (q41.run i)))) (MonoidAlgebra u.d.K Gate)) (q43 : Rep q41.stage (A σ) q42) =>
            have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal(q9.K/ℚ)) (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q7 _ _
            (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std _ _ q9))) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run (q34.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage)
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q24) q34) q41) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run (q41.run i)))) q105 (Rep.reidx (Rep.reidx
            (Rep.reidx q6 q24) q34) q41) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 (q24.run (q34.run
            (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run
            (q34.run (q41.run i)))) q108 q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7 _ (fun i => q9) q109 (@Transfer.tr_std q41.stage StationField q9) :); have q111 := (Transfer.Prog.rep_readType _
            (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) (q2 (q24.run
            (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) q9.K) q104 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run (q34.run (q41.run i))))
            (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q24) q34) q41) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q34.run (q41.run i)))) q113 (Rep.reidx
            (Rep.reidx (Rep.reidx q6 q24) q34) q41) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Gal(q9.K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) q9.K) q27 _ M _ (fun i => q25 (q34.run (q41.run i))) q114 (Rep.reidx
            (@Rep.reidx _ q27 _ M q25 q26 q34) q41) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q37 _ u.h.move _ (fun i => q35 (q41.run i)) q115 (Rep.reidx q36 q41) :);
            have q117 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q44 _ (A σ) _ q42 q116 q43 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q21) _ q103 _
            (fun i => Function.update (q25 (q34.run (q41.run i))) σ (Represent.send (q35 (q41.run i)) (q42 i))) q112 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q117) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ q123 _
            (@Transfer.Prog.models_empty q41.stage) :); have q125 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q21) q103)
            (br u τ) (fun i => ⟨⟨⟨PUnit.unit, Gal(q9.K/ℚ)⟩, Matrix (q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) (q2 (q24.run (q34.run (q41.run i))) × q5 (q24.run (q34.run (q41.run i)))) q9.K⟩, Function.update
            (q25 (q34.run (q41.run i))) σ (Represent.send (q35 (q41.run i)) (q42 i))⟩) (fun i => τ) q118 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q21 q103 (br u τ)) _ q125 :);
            have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q21 M (br u τ)) _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q112 (Rep.reidx
            (@Rep.reidx _ q27 _ M q25 q26 q34) q41)) q124) :); have q128 := (Transfer.tr_eq _ _ (ieval q103 (br u τ)) (ieval M (br u τ)) _ _ q126 q127 :); have q131 := (fun (q129 : ShelfModel.Sample) => q0 (q2 (q24.run (q34.run
            (q41.run q129)))) (q5 (q24.run (q34.run (q41.run q129)))) (q25 (q34.run (q41.run q129))) (q35 (q41.run q129)) (q42 q129) :); (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q128 q131) :) :);
            (Transfer.discharge _ _ q44 _ _ q40 q133 :) :); (Transfer.discharge _ _ q37 _ _ q33 q134 :) :); (Transfer.discharge _ _ q27 _ _ q23 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q136 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q138 :)
          exact Transfer.doneClose _ _ q140); clear M m; intro capture capture M capture capture); exact Function.update_of_ne (ne_of_mem_of_not_mem hτ h) _ _

theorem exists_sendB (A : u.d.Bop) :
    ∃ M : u.params.branch, ∀ σ, M (u.br σ) = u.send (A σ) := by
  let := Fintype.ofFinite u.d.Br
  simpa using u.exists_partial A Finset.univ

def sendB (A : u.d.Bop) : u.params.branch := (u.exists_sendB A).choose

@[simp] theorem sendB_apply (A : u.d.Bop) (σ) :
    u.sendB A (u.br σ) = u.send (A σ) := (u.exists_sendB A).choose_spec σ

theorem br_ext {M N : u.params.branch} (h : ∀ σ, M (u.br σ) = N (u.br σ)) : M = N := by
  have k : ∀ σ, M σ = N σ := by
    intro σ; obtain ⟨τ,rfl⟩ := u.br_surj σ; exact h τ
  (suffices q0 : ∀ (capture capture_1 : Type) {M N : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K}, (∀ (σ : Gal((field u.d).K/ℚ)), M σ = N σ) → M = N from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := (params u).k
      let q8 := NF.Gal q7
      have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q11 := (params u).L
      let q19 := Params.mat (params u)
      have q76 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q72 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i)
        (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i) q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q7 _ (fun i => field u.d) q16 (@Transfer.tr_std q1 StationField (field u.d)) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q10 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
        have q70 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) (q24 : Rep q22.stage M q23) =>
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _
        (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ _ _))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run i)) q26 (Rep.reidx q6 q22) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q22.run i) × q5 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _
        (fun i => q2 (q22.run i) × q5 (q22.run i)) q29 q28 :); have q31 := (@Transfer.tr_std q22.stage StationField (field u.d) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i =>
        field u.d) q30 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => Matrix (q2 (q22.run i) × q5
        (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) q25 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q68 := (fun (q36 : Reidx q22.stage)
        (q37 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q22.run (q36.run i)) × q5 (q22.run (q36.run i))) (q2 (q22.run (q36.run i)) × q5 (q22.run (q36.run i))) (field u.d).K) (q38 : Rep q36.stage N q37) =>
        have q60 := (fun (q39 : Obj.El q8) (q40 : Reidx q36.stage) (q41 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i =>
        Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q40.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std _ _ _))) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run (q36.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q22) q36) q40) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run (q36.run (q40.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q6 q22) q36) q40) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q22.run (q36.run (q40.run i))) × q5 (q22.run (q36.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q22.run (q36.run (q40.run i))) × q5 (q22.run (q36.run (q40.run i)))) q47 q46 :); have q49 := (@Transfer.tr_std q40.stage StationField (field u.d) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => field u.d) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q50 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => Matrix (q2 (q22.run (q36.run (q40.run i))) × q5 (q22.run (q36.run (q40.run i)))) (q2 (q22.run (q36.run (q40.run i))) × q5 (q22.run (q36.run (q40.run i))))
        (field u.d).K) q43 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q19) _ M _ (fun i => q23 (q36.run (q40.run i))) q52 (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q23 q24 q36) q40) :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ q39 _ q41 q53 q42 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q19 M q39) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q8 q19) _ N _ (fun i => q37 (q40.run i)) q52 (@Rep.reidx _ _ _ N q37 q38 q40) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ q39 _ q41 q56 q42 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q8 q19 N q39) _ q57 :); (Transfer.tr_eq _ _ (ieval M q39) (ieval N q39) _ _ q55 q58 :) :); have q61 := (Transfer.tr_all q8 _ (fun σ => ieval M σ = ieval N σ) (fun i σ => q23 (q36.run i) σ = q37 i σ)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q60 :); have q67 := (fun (q62 : Reidx q36.stage)
        (q63 : ∀ (i : ShelfModel.Sample) (σ : Gal((field u.d).K/ℚ)), q23 (q36.run (q62.run i)) σ = q37 (q62.run i) σ) => have q65 := (fun (q64 : ShelfModel.Sample) => q0 _ _ (q63 q64) :); have q66 := (Transfer.finish _ _
        (@Transfer.tr_eq _ _ _ M N _ _ (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q23 q24 q36) q62) (@Rep.reidx _ _ _ N q37 q38 q62)) q65 :); (Transfer.doneBase q62.stage _ q66 :) :); (Transfer.dischargeProof _ _ _ k _ q61 q67 :) :);
        (Transfer.discharge _ _ (Params.branch (params u)) _ _ q35 q68 :) :); (Transfer.discharge _ _ (Params.branch (params u)) _ _ q21 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
      exact Transfer.doneClose _ _ q76); clear M N h k; intro capture capture M N k); exact funext k

theorem sendB_lift (A : u.d.R) : u.sendB (u.d.lift A) = u.params.vert (u.send A) :=
  u.br_ext (fun _ => by simp)

@[simp] theorem sendB_zero : u.sendB 0 = 0 := by
  apply u.br_ext; intro σ; simp; (suffices q0 : ∀ (capture : Type), ∀ (x4 : Type), @Eq (Matrix (capture × x4) (capture × x4) (field u.d).K) (@OfNat.ofNat (Matrix (capture × x4) (capture × x4) (field u.d).K) (nat_lit 0) (@Zero.toOfNat0
                                    (Matrix (capture × x4) (capture × x4) (field u.d).K) (@Matrix.zero (capture × x4) (capture × x4) ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
                                    (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) (@OfNat.ofNat ((@AlgEquiv ℚ ((field u.d).K)
                                    ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring
                                    ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                    (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x4) (capture × x4)
                                    (field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
                                    ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                    (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                    (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x4) (capture × x4) (field u.d).K) (@Pi.instZero (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
                                    (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
                                    (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
                                    (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x4) (capture × x4) (field u.d).K) (fun
                                    (i : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                    (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
                                    ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) =>
                                    @Matrix.zero (capture × x4) (capture × x4) ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
                                    (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) σ) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q4 := GermKit.U.standard Type
                                     let q7 := (params u).k
                                     let q8 := (params u).L
                                     let q16 := NF.Gal (nf u.d)
                                     let q17 := Params.mat (params u)
                                     let q18 := NF.Gal q7
                                     have q19 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                                     let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q16) q17
                                     have q29 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                     have q30 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
                                     have q31 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => field u.d) q29 q30
                                     have q32 := Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q31
                                     have q33 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => σ) _ q18 _ q29 q32
                                     have q45 := fun (q1 : ShelfModel.Stage) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1)
                                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field u.d)))) :);
                                       have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field u.d)))) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _
                                       (@Transfer.Prog.models_empty q1) :); have q43 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q9 q6 :);
                                       have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i)
                                       (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                       StationField) (fixed StationField) _ q7 _ (fun i => field u.d) q13 (@Transfer.tr_std q1 StationField (field u.d)) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (NF.instZeroElMat._proof_1 q7 q8 q8) _ q14 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q4 _ q17 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q20 q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) q23 q11 :);
                                       have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => field u.d) q24 (@Transfer.tr_std q1 StationField (field u.d)) :);
                                       have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q7 q18 q8) _ q25 :); have q28 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                       (Arr q16 q17) q27 0 (fun i => ⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K⟩) (fun i => 0) q22 q26 :); have q35 := (@Transfer.Prog.models_push q1
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q16 q17) q27 0) (br u σ)
                                       (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K⟩, 0⟩) (fun i => σ) q28 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q16 q17 0
                                       (br u σ)) _ q35 :); have q37 := (Transfer.tr_eq _ _ _ (ieval 0 (br u σ)) _ _ q15 q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q2 q38) (q5 q38) :); (Transfer.doneBase q1 _
                                       (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :)
                                     exact Transfer.doneClose _ _ q45); intro capture capture); rfl

@[simp] theorem sendB_one : u.sendB 1 = 1 := by
  apply u.br_ext; intro σ; simp; (suffices q0 : ∀ (capture : Type), ∀ (x4 : Type), @Eq (Matrix (capture × x4) (capture × x4) (field u.d).K) (@OfNat.ofNat (Matrix (capture × x4) (capture × x4) (field u.d).K) (nat_lit 1) (@One.toOfNat1
                                    (Matrix (capture × x4) (capture × x4) (field u.d).K) (@Matrix.one (capture × x4) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
                                    (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
                                    ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))) (@OfNat.ofNat ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
                                    ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
                                    ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
                                    ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x4) (capture × x4) (field u.d).K) (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ ((field u.d).K)
                                    ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring
                                    ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                    (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x4) (capture × x4)
                                    (field u.d).K) (@Pi.instOne (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
                                    ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                    ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
                                    ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x4) (capture × x4) (field u.d).K) (fun (i : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
                                    (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
                                    (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
                                    (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) => @Matrix.one (capture × x4) ((field u.d).K) (fun a b => Classical.propDecidable
                                    (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
                                    ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))) σ) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q4 := GermKit.U.standard Type
                                     let q7 := (params u).k
                                     let q8 := (params u).L
                                     let q13 := fixed StationField
                                     let q16 := NF.Gal (nf u.d)
                                     let q17 := Params.mat (params u)
                                     let q18 := NF.Gal q7
                                     have q19 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                                     have q30 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                     have q31 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
                                     have q32 := Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q7 _ (fun i => field u.d) q30 q31
                                     have q33 := Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q32
                                     have q34 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => σ) _ q18 _ q30 q33
                                     have q46 := fun (q1 : ShelfModel.Stage) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1)
                                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q13 _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field u.d)))) :);
                                       have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q13 _ q7 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field u.d)))) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _
                                       (@Transfer.Prog.models_empty q1) :); have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q9 q6 :);
                                       have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i)
                                       (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q7 _ (fun i => field u.d) q12 (@Transfer.tr_std q1 StationField (field u.d)) :);
                                       have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q7 q8) _ q14 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) q12 q11 :);
                                       have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q7 _ (fun i => field u.d) q21 (@Transfer.tr_std q1 StationField (field u.d)) :); have q23 := (Transfer.Prog.rep_readType _
                                       (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q20 q23 :);
                                       have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) q25 q11 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ q7 _ (fun i =>
                                       field u.d) q26 (@Transfer.tr_std q1 StationField (field u.d)) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat._proof_1 q7 q18 q8) _ q27 :);
                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q16 q17) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Gal((field u.d).K/ℚ) → Matrix (q2 i × q5 i) (q2 i × q5 i)
                                       (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Gal((field u.d).K/ℚ) → Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) (@Pi.instOne (Gal((field u.d).K/ℚ)) (fun a => Matrix (q2 i × q5 i) (q2 i × q5 i)
                                       (field u.d).K) (fun (x33 : Gal((field u.d).K/ℚ)) => @Matrix.one (q2 i × q5 i) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) q24 q28 :); have q36 := (@Transfer.Prog.models_push q1
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q16 q17) (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q16) q17) 1) (br u σ) (fun (i : ShelfModel.Sample) => @Sigma.mk
                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K⟩) (@OfNat.ofNat (Gal((field u.d).K/ℚ) → Matrix
                                       (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Gal((field u.d).K/ℚ) → Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) (@Pi.instOne (Gal((field u.d).K/ℚ)) (fun a => Matrix
                                       (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) (fun (x40 : Gal((field u.d).K/ℚ)) => @Matrix.one (q2 i × q5 i) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _))))) (fun i => σ) q29 q35 :);
                                       have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q16 q17 1 (br u σ)) _ q36 :); have q38 := (Transfer.tr_eq _ _ _ (ieval 1 (br u σ)) _ _ q15 q37 :); have q40 := (fun
                                       (q39 : ShelfModel.Sample) => q0 (q2 q39) (q5 q39) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
                                     exact Transfer.doneClose _ _ q46); intro capture capture); rfl

theorem sendB_add (A B : u.d.Bop) : u.sendB (A+B) = u.sendB A + u.sendB B := by
  apply u.br_ext; intro σ
  rw [sendB_apply, Pi.add_apply, send_add, ←u.sendB_apply, ←u.sendB_apply]
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 capture_3 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), capture_2 σ + capture_3 σ = (capture_2 + capture_3) σ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := (params u).k
      let q8 := NF.Gal q7
      have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q11 := (params u).L
      let q17 := fixed StationField
      let q20 := Params.mat (params u)
      let q26 := sendB u A
      let q41 := sendB u B
      let q42 := br u σ
      have q43 := NF.instAddElMat._proof_1 q7 q11 q11 (ieval q26 q42) (ieval q41 q42)
      let q54 := Arr q8 q20
      have q56 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q57 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
      have q58 := Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i => field u.d) q56 q57
      have q59 := Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q58
      have q60 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => σ) _ q8 _ q56 q59
      let q64 := NF.mat q7 q11 q11
      let q68 := q26 + q41
      let q69 := Arr q8 q64
      have q91 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q89 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q87 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i)
        (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i) q15 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i =>
        field u.d) q16 (@Transfer.tr_std q1 StationField (field u.d)) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _
        (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q10 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q85 := (fun (q23 : Reidx q1)
        (q24 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q23.run i) × q5 (q23.run i)) (q2 (q23.run i) × q5 (q23.run i)) (field u.d).K) (q25 : Rep q23.stage q26 q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q17 _ q7 _ _ (@Transfer.Prog.models_empty q23.stage)
        (@Transfer.tr_std _ _ _))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q23.run i)) q28 (Rep.reidx q6 q23) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _
        (fun i => q2 (q23.run i) × q5 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q23.run i) × q5 (q23.run i)) q31 q30 :);
        have q33 := (@Transfer.tr_std q23.stage StationField (field u.d) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i => field u.d) q32 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Matrix (q2 (q23.run i) × q5 (q23.run i)) (q2 (q23.run i) × q5 (q23.run i)) (field u.d).K) q27 q35 :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q83 := (fun (q38 : Reidx q23.stage) (q39 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q23.run (q38.run i)) × q5 (q23.run
        (q38.run i))) (q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) (field u.d).K) (q40 : Rep q38.stage q41 q39) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q23.run (q38.run i)))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q3 q23) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q23.run (q38.run i))) q44 (Rep.reidx (Rep.reidx q6 q23) q38) :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i)))
        (@Transfer.Prog.models_empty q38.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) q47 q46 :);
        have q49 := (@Transfer.tr_std q38.stage StationField (field u.d) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i => field u.d) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q17 _ q7 _ _
        (@Transfer.Prog.models_empty q38.stage) q49)) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Matrix (q2
        (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) (q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) (field u.d).K) q51 q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q54 _ q26 _ (fun i => q24
        (q38.run i)) q53 (@Rep.reidx _ _ _ q26 q24 q25 q38) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ q60 _ (@Transfer.Prog.models_empty q38.stage) :); have q62 := (@Transfer.Prog.models_push q38.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q54 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q20) q26) q42 (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) (q2 (q23.run (q38.run i)) × q5
        (q23.run (q38.run i))) (field u.d).K⟩, q24 (q38.run i)⟩) (fun i => σ) q55 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q20 q26 q42) _ q62 :); have q65 := (@Transfer.Prog.models_push q38.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q64 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) q11) q7) (ieval q26 q42) (fun i => ⟨⟨⟨PUnit.unit, q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))⟩, q2 (q23.run (q38.run i)) × q5
        (q23.run (q38.run i))⟩, field u.d⟩) (fun i => q24 (q38.run i) σ) q50 q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q20 q41 q42) _ (@Transfer.Prog.models_push _ _ _ q8 _ q42 _ _
        (@Transfer.Prog.models_push _ _ _ q54 _ q41 _ q39 q53 q40) q61) :); have q67 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q64 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q64 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        StationField) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) q11) q7) (ieval q26 q42)) (ieval q41 q42) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
        (q23.run (q38.run i)) × q5 (q23.run (q38.run i))⟩, q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))⟩, field u.d⟩, q24 (q38.run i) σ⟩) (fun i => q39 i σ) q65 q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q11 _ (fun i => q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) q51 q46 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i => field u.d) q70 q49 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q69 _ q26 _ (fun i => q24 (q38.run i)) q71 (Rep.reidx q25 q38) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q69 _ q41 _ q39 q72 q40 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElArrMat._proof_1 q7 q8 q11 q26 q41) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q54 _ q68 _ (fun i => q24 (q38.run i) + q39 i) q53 q74 :); have q76 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q54 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q20) q68) q42 (fun i =>
        ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) (q2 (q23.run (q38.run i)) × q5 (q23.run (q38.run i))) (field u.d).K⟩, q24 (q38.run i) + q39 i⟩) (fun i => σ) q75 q61 :);
        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q20 q68 q42) _ q76 :); have q78 := (Transfer.tr_eq _ _ _ (ieval q68 q42) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q67) q77 :); have q81 := (fun
        (q79 : ShelfModel.Sample) => q0 (q2 (q23.run (q38.run q79))) (q5 (q23.run (q38.run q79))) (q24 (q38.run q79)) (q39 q79) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q78 q81) :) :); (Transfer.discharge _ _ (Params.branch
        (params u)) _ _ q37 q83 :) :); (Transfer.discharge _ _ (Params.branch (params u)) _ _ q22 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q87 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :)
      exact Transfer.doneClose _ _ q91); intro capture capture capture capture); rfl

theorem sendB_neg (A : u.d.Bop) : u.sendB (-A) = -u.sendB A := by
  apply u.br_ext; intro σ
  rw [sendB_apply, Pi.neg_apply, send_neg, ←u.sendB_apply]
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), -capture_2 σ = (-capture_2) σ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := (params u).k
      let q8 := NF.Gal q7
      have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q14 := (params u).L
      let q17 := fixed StationField
      let q20 := Params.mat (params u)
      let q26 := sendB u A
      let q27 := br u σ
      have q28 := NF.instNegElMat._proof_1 q7 q14 q14 (ieval q26 q27)
      let q39 := Arr q8 q20
      have q41 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q42 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
      have q43 := Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i => field u.d) q41 q42
      have q44 := Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q43
      have q45 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => σ) _ q8 _ q41 q44
      let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q20
      let q50 := NF.mat q7 q14 q14
      let q52 := -q26
      have q68 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q66 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q64 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ q5 q11 q6 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 i × q5 i)
        (@Transfer.Prog.models_empty q1) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 i × q5 i) q15 q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i =>
        field u.d) q16 (@Transfer.tr_std q1 StationField (field u.d)) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _
        (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q10 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q62 := (fun (q23 : Reidx q1)
        (q24 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q23.run i) × q5 (q23.run i)) (q2 (q23.run i) × q5 (q23.run i)) (field u.d).K) (q25 : Rep q23.stage q26 q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q2 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q23.run i)) q29 (Rep.reidx q6 q23) :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 (q23.run i) × q5 (q23.run i))
        (@Transfer.Prog.models_empty q23.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q2 (q23.run i) × q5 (q23.run i)) q32 q31 :); have q34 := (@Transfer.tr_std q23.stage StationField
        (field u.d) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q17 _ q7 _ (fun i => field u.d) q33 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ))
        (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q17 _ q7 _ _ (@Transfer.Prog.models_empty q23.stage) q34)) :); have q37 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Matrix (q2 (q23.run i) × q5 (q23.run i)) (q2 (q23.run i) × q5 (q23.run i)) (field u.d).K) q36 q37 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q39 _ q26 _ q24 q38 q25 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ q45 _ (@Transfer.Prog.models_empty q23.stage) :);
        have q48 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q39 q47 q26) q27
        (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q23.run i) × q5 (q23.run i)) (q2 (q23.run i) × q5 (q23.run i)) (field u.d).K⟩, q24 i⟩) (fun i => σ) q40 q46 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q8 q20 q26 q27) _ q48 :); have q51 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q50 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q14) q14) q7) (ieval q26 q27)
        (fun i => ⟨⟨⟨PUnit.unit, q2 (q23.run i) × q5 (q23.run i)⟩, q2 (q23.run i) × q5 (q23.run i)⟩, field u.d⟩) (fun i => q24 i σ) q35 q49 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElArrMat._proof_1 q7 q8 q14 q26) _
        (@Transfer.Prog.models_push _ _ _ _ _ q26 _ q24 (@Transfer.Prog.models_push _ _ _ q17 _ q7 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q14 _ _ q36 q31) q34) q25) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q39 _ q52 _ (fun i => -q24 i) q38 q53 :); have q55 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q39 q47 q52) q27 (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q23.run i) × q5 (q23.run i)) (q2 (q23.run i) × q5 (q23.run i)) (field u.d).K⟩, -q24 i⟩)
        (fun i => σ) q54 q46 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q20 q52 q27) _ q55 :); have q57 := (Transfer.tr_eq _ _ _ (ieval q52 q27) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q51) q56 :);
        have q60 := (fun (q58 : ShelfModel.Sample) => q0 (q2 (q23.run q58)) (q5 (q23.run q58)) (q24 q58) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q57 q60) :) :); (Transfer.discharge _ _ (Params.branch
        (params u)) _ _ q22 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :)
      exact Transfer.doneClose _ _ q68); intro capture capture capture); rfl

theorem sendB_mul {A B : u.d.Bop}
    (h : ∀ σ, (A σ).FiniteSupport) (k : ∀ σ, (B σ).FiniteSupport) :
    u.sendB (A*B) = u.sendB A * u.sendB B := by
  apply u.br_ext; intro σ
  rw [sendB_apply, Pi.mul_apply, u.send_mul (h σ) (k σ), ←u.sendB_apply, ←u.sendB_apply]
  (suffices q0 : ∀ (capture : Type), ∀ (x8 : Type), ∀ (x9 : Finite (capture × x8)), ∀ (x10 : (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x8) (capture × x8) (field u.d).K), ∀ (x11 : (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x8) (capture × x8) (field u.d).K), @Eq (Matrix (capture × x8) (capture × x8) (field u.d).K) (@HMul.hMul (Matrix (capture × x8) (capture × x8) (field u.d).K) (Matrix (capture × x8)
     (capture × x8) (field u.d).K) (Matrix (capture × x8) (capture × x8) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x8) (capture × x8) (capture × x8) ((field u.d).K) (@Fintype.ofFinite (capture × x8)
     (NF.instHMulElMatOfHFinite._proof_3 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture × x8⟩, capture × x8⟩, field u.d⟩, capture × x8⟩, x9⟩, x10 σ⟩, x11 σ⟩)) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (x10 σ) (x11 σ)) (@HMul.hMul ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
     (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x8) (capture × x8) (field u.d).K) ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x8) (capture × x8) (field u.d).K) ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x8) (capture × x8) (field u.d).K) (@instHMul ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x8) (capture × x8) (field u.d).K) (@Pi.instMul (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x8) (capture × x8) (field u.d).K) (fun (i : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid (capture × x8) ((field u.d).K) (@Fintype.ofFinite (capture × x8) (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
     (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra
     ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)))) (capture × x8)) (field u.d)) x9) x10) x11))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))) x10 x11 σ) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q7 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx u.h.I u.h.idx) (@instHFiniteOfHIdx u.d.S u.d.idx)
      let q8 := (params u).L
      let q16 := (params u).k
      let q17 := NF.Gal q16
      have q18 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q26 := fixed StationField
      let q29 := Params.mat (params u)
      let q35 := sendB u A
      let q50 := sendB u B
      let q51 := br u σ
      have q52 := @NF.instHMulElMatOfHFinite._proof_2 q16 q8 _ q8 q7 (ieval q35 q51) (ieval q50 q51)
      let q67 := Arr q17 q29
      have q69 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q70 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
      have q71 := Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q16 _ (fun i => field u.d) q69 q70
      have q72 := Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q71
      have q73 := Transfer.Prog.fits _ (fun ρ => Script.Br u.d) (fun ρ => σ) _ q17 _ q69 q72
      let q77 := NF.mat q16 q8 q8
      let q81 := q35 * q50
      have q82 := @NF.instMulElArrMatOfHFinite._proof_2 q16 q17 _ q7 q35 q50
      let q83 := Arr q17 q77
      have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q101 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q12 :);
        have q99 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q14.run i) × q5 (q14.run i))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gal((field u.d).K/ℚ))
        (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std _ _ _))) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q5 (q14.run i)) q20 (Rep.reidx q6 q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run i) × q5
        (q14.run i)) (@Transfer.Prog.models_empty q14.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run i) × q5 (q14.run i)) q23 q22 :);
        have q25 := (@Transfer.tr_std q14.stage StationField (field u.d) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q16 _ (fun i => field u.d) q24 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Matrix (q2 (q14.run i) × q5 (q14.run i)) (q2 (q14.run i) × q5 (q14.run i)) (field u.d).K) q19 q28 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q97 := (fun (q32 : Reidx q14.stage) (q33 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run i)) × q5 (q14.run
        (q32.run i))) (q2 (q14.run (q32.run i)) × q5 (q14.run (q32.run i))) (field u.d).K) (q34 : Rep q32.stage q35 q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gal((field u.d).K/ℚ))
        (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q26 _ q16 _ _ (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std _ _ _))) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q14) q32) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q6 q14) q32) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q32.run i)) × q5 (q14.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run
        (q32.run i)) × q5 (q14.run (q32.run i))) q40 q39 :); have q42 := (@Transfer.tr_std q32.stage StationField (field u.d) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q16 _ (fun i => field u.d) q41 q42 :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Matrix (q2 (q14.run (q32.run i)) × q5 (q14.run (q32.run i)))
        (q2 (q14.run (q32.run i)) × q5 (q14.run (q32.run i))) (field u.d).K) q36 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q95 := (fun (q47 : Reidx q32.stage)
        (q48 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K)
        (q49 : Rep q47.stage q50 q48) => have q54 := (fun (q53 : ShelfModel.Sample) => q15 (q32.run (q47.run q53)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run (q32.run (q47.run i))))
        (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q32) q47) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run (q32.run (q47.run i)))) q55 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q14) q32) q47) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run
        (q32.run (q47.run i)))) q58 q57 :); have q60 := (@Transfer.tr_std q47.stage StationField (field u.d) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q16 _ (fun i => field u.d) q59 q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) q61 q57 :); have q63 := (@Transfer.Prog.models_assumeProof q47.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q8) q16) q8) q7 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, field u.d⟩, q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run
        (q32.run (q47.run i)))⟩) q54 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q26 _ q16 _ _ (@Transfer.Prog.models_empty q47.stage) q60)) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q61 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i))))
        (field u.d).K) q64 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q67 _ q35 _ (fun i => q33 (q47.run i)) q66 (@Rep.reidx _ _ _ q35 q33 q34 q47) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ q73 _
        (@Transfer.Prog.models_empty q47.stage) :); have q75 := (@Transfer.Prog.models_push q47.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q17 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q67 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) q29) q35) q51 (fun i =>
        ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K⟩, q33 (q47.run i)⟩)
        (fun i => σ) q68 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 q29 q35 q51) _ q75 :); have q78 := (@Transfer.Prog.models_push q47.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q77 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q8) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q8) q16) q8) q7)
        (ieval q35 q51) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, field u.d⟩, q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, q15 (q32.run (q47.run i))⟩) (fun i => q33 (q47.run i) σ) q63 q76 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 q29 q50 q51) _
        (@Transfer.Prog.models_push _ _ _ q17 _ q51 _ _ (@Transfer.Prog.models_push _ _ _ q67 _ q50 _ q48 q66 q49) q74) :); have q80 := (@Transfer.Prog.models_push q47.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q77
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q77 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q8) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q8) q8) q16) q8) q7) (ieval q35 q51)) (ieval q50 q51) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, field u.d⟩, q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, q15 (q32.run (q47.run i))⟩, q33 (q47.run i) σ⟩) (fun i => q48 i σ) q78 q79 :);
        have q84 := (@Transfer.Prog.models_assumeProof q47.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q26
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) q8) q16) q7 (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))⟩, field u.d⟩) q54 (@Transfer.Prog.models_push _ _ _ q26 _ q16 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q8 _ _ q64 q57) q60) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q83 _ q35 _ (fun i => q33 (q47.run i)) q84 (Rep.reidx q34 q47) :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q83 _ q50 _ q48 q85 q49 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q67 _ q81 _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Gal((field u.d).K/ℚ) → Matrix
        (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run
        (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (@instHMul (Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run
        (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (@Pi.instMul (Gal((field u.d).K/ℚ)) (fun a => Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (fun (x94 : Gal((field u.d).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i))))
        ((field u.d).K) (Fintype.ofFinite (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i))))) _ _))) (q33 (q47.run i)) (q48 i)) q66 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q86) :);
        have q88 := (@Transfer.Prog.models_push q47.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q67
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) q29) q81) q51 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K⟩)
        (@HMul.hMul (Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K)
        (Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (Gal((field u.d).K/ℚ) → Matrix (q2
        (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (@instHMul (Gal((field u.d).K/ℚ) → Matrix (q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (@Pi.instMul (Gal((field u.d).K/ℚ)) (fun a => Matrix (q2 (q14.run (q32.run
        (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) (field u.d).K) (fun (x95 : Gal((field u.d).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q14.run
        (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i)))) ((field u.d).K) (Fintype.ofFinite (q2 (q14.run (q32.run (q47.run i))) × q5 (q14.run (q32.run (q47.run i))))) _ _))) (q33 (q47.run i)) (q48 i))) (fun i => σ) q87 q74 :);
        have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 q29 q81 q51) _ q88 :); have q90 := (Transfer.tr_eq _ _ _ (ieval q81 q51) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q80) q89 :); have q93 := (fun
        (q91 : ShelfModel.Sample) => q0 _ _ (q15 (q32.run (q47.run q91))) (q33 (q47.run q91)) (q48 q91) :); (Transfer.doneBase q47.stage _ (Transfer.finish _ _ q90 q93) :) :); (Transfer.discharge _ _ (Params.branch
        (params u)) _ _ q46 q95 :) :); (Transfer.discharge _ _ (Params.branch (params u)) _ _ q31 q97 :) :); (Transfer.dischargeProof _ _ _ (id q7) _ (Transfer.tr_fact (IsHFinite q8) _ q13) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q103 :)
      exact Transfer.doneClose _ _ q105); intro capture capture capture capture capture); rfl

theorem sendB_ok {A : u.d.Bop} (h : ∀ σ, (A σ).Integral) :
    u.params.OkB (u.sendB A) := by
  intro σ
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  rw [sendB_apply]
  exact u.send_ok (h τ)

theorem sendB_ht {A : u.d.Bop} (h : A.Good) {c : ℝ} (k : A.Costs c) :
    u.params.htB (u.sendB A) ≤ₐ[2] std c := by
  obtain ⟨σ,e⟩ : ∃ σ, u.params.htB (u.sendB A) = u.params.ht (u.sendB A σ) := by
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K) (capture_3 : ℕ), ∃ σ, (⨆ i, rowHt (capture_2 i)) / Nat.cast capture_3 = rowHt
       (capture_2 σ) / Nat.cast capture_3 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q7 := params u
        let q8 := q7.k
        let q9 := NF.Gal q8
        have q10 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
        let q15 := q7.L
        let q18 := fixed StationField
        let q21 := Params.mat q7
        let q27 := sendB u A
        have q34 := Params.htB._proof_1 q7 q27
        let q35 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (Params.branch q7) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q18 Transfer.Prog.empty q8) q15) q27) (fixed ℝ) q34
        let q36 := q7.n
        let q37 : (Hy ℝ) := hnatCast q36
        have q38 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q35 q37
        have q69 := @NumberField.to_charZero _ _ (Script.numberField u.d)
        have q84 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q80 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q13 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ u.d.S _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q2 i × q5 i)
          (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q2 i × q5 i) q16 q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q8 _ (fun i =>
          field u.d) q17 (@Transfer.tr_std q1 StationField (field u.d)) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _
          (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q11 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q78 := (fun (q24 : Reidx q1)
          (q25 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q24.run i) × q5 (q24.run i)) (q2 (q24.run i) × q5 (q24.run i)) (field u.d).K) (q26 : Rep q24.stage q27 q25) => have q76 := (fun (q28 : ShelfModel.Sample → ℕ)
          (q29 : Rep q24.stage u.d.n q28) => have q70 : (∀ (q30 : Obj.El q9) (q31 : Reidx q24.stage) (q32 : ShelfModel.Sample → Gal((field u.d).K/ℚ)), Rep q31.stage (α := fun (i : ShelfModel.Sample) =>
                                               Gal((field u.d).K/ℚ)) q30 q32 → Transfer.Tr q31.stage (Params.htB q7 q27 = Params.ht q7 (ieval q27 q30)) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun
                                               (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (⨆ (i_1 : Gal((field u.d).K/ℚ)), rowHt (ι := q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i))) (q25 (q31.run i) i_1)))
                                               (Nat.cast (q28 (q31.run i)))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (⨆ (i_1 : Gal((field u.d).K/ℚ)), rowHt (ι := q2 (q24.run
                                               (q31.run i)) × q5 (q24.run (q31.run i))) (q25 (q31.run i) i_1))) (Nat.cast (q28 (q31.run i)))).2 = HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                               (ρ : Unit) => ℝ) () (rowHt (ι := q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i))) (q25 (q31.run i) (q32 i)))) (Nat.cast (q28 (q31.run i)))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) =>
                                               ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (rowHt (ι := q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i))) (q25 (q31.run i) (q32 i)))) (Nat.cast (q28 (q31.run i)))).2) := (fun
          (q30 : Obj.El q9) (q31 : Reidx q24.stage) (q32 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q33 : Rep q31.stage q30 q32) => have q39 := (@Transfer.tr_std q31.stage StationField (field u.d) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q7.k _ (fun i => field u.d) (@Transfer.Prog.models_empty q31.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2
          (q24.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q24) q31) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q24.run (q31.run i))) q41 (Rep.reidx
          (Rep.reidx q6 q24) q31) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7.L _ (fun i => q2 (q24.run (q31.run i)) × q5 (q24.run
          (q31.run i))) q40 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (Params.branch q7) _ q27 _ (fun i => q25 (q31.run i)) q44 (@Rep.reidx _ _ _ q27 q25 q26 q31) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q35 _ (fun i => ⨆ i_1, rowHt (q25 (q31.run i) i_1)) (@Transfer.Prog.models_empty q31.stage) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q45) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q36 _ (fun i => q28 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q29 q31) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q36) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q37 _ (fun i => Nat.cast (q28 (q31.run i))) q46 q48 :); let q50 := (ieval q27 q30 :);
          have q51 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht q50) q37 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i)))
          (@Transfer.Prog.models_empty q31.stage) q43 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i))) q52 q43 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField) q18 _ q8 _ (fun i => field u.d) q53 q39 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q54 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q18 _ q8 _ _ (@Transfer.Prog.models_empty q31.stage) q39)) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i))) (q2 (q24.run
          (q31.run i)) × q5 (q24.run (q31.run i))) (field u.d).K) q56 q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q9 q21) _ q27 _ (fun i => q25 (q31.run i)) q57 (@Rep.reidx _ _ _ q27 q25 q26 q31) :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q9 _ q30 _ q32 q58 q33 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q9 q21 q27 q30) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q18 _ q8 _ (fun i => field u.d) (@Transfer.Prog.models_empty q31.stage) q39 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q2 (q24.run (q31.run i)) × q5 (q24.run
          (q31.run i))) q61 q43 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i))) q62 q43 :); have q64 := (@Transfer.Prog.models_push q31.stage
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q8 q15 q15) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q18 Transfer.Prog.empty q8) q15) q15) q50 (fun i => ⟨⟨⟨PUnit.unit, field u.d⟩, q2 (q24.run (q31.run i)) × q5 (q24.run
          (q31.run i))⟩, q2 (q24.run (q31.run i)) × q5 (q24.run (q31.run i))⟩) (fun i => q25 (q31.run i) (q32 i)) q63 q60 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q8 q15 q15 q50) _ q64 :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht q50) _ (fun i => rowHt (q25 (q31.run i) (q32 i))) (@Transfer.Prog.models_empty q31.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q37 _ (fun i => Nat.cast (q28 (q31.run i))) q66 q48 :); (Transfer.tr_eq _ _ (Params.htB q7 q27) (Params.ht q7 q50) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q49) (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q67) :) :);
          have q71 := (@Transfer.tr_ex q24.stage q9 (fun i => Gal((field u.d).K/ℚ)) (fun σ => Params.htB q7 q27 = Params.ht q7 (ieval q27 σ)) (fun i σ => (⨆ i_1, rowHt (q25 i i_1)) / Nat.cast (q28 i) = rowHt (q25 i σ) / Nat.cast (q28 i))
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q8 _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q70 :); have q74 := (fun (q72 : ShelfModel.Sample) => q0 (q2 (q24.run q72))
          (q5 (q24.run q72)) (q25 q72) (q28 q72) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q71 q74) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℕ) q76 :) :); (Transfer.discharge _ _
          (Params.branch q7) _ _ q23 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
        exact Transfer.doneClose _ _ q84); intro capture capture capture capture)
    exact exists_eq_ciSup_of_finite.imp fun σ r => congrArg (· / _) r.symm
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  rw [e, u.sendB_apply]
  exact (u.send_ht (h τ)).trans (((HasSt.of_std _).le (HasSt.of_std _)).mp (k τ))

set_option maxHeartbeats 4000000 in
theorem sendB_price {A : u.d.Bop} (h : A.Rat) :
    u.params.priceB (u.sendB A) ≼ 1 := by
  let := Fintype.ofFinite u.d.Br
  obtain ⟨x,hx,g,k⟩ := Op.rat_common (s := Finset.univ) (fun σ _ => h σ)
  obtain ⟨b,hb⟩ := (Set.finite_range fun σ => (Op.scalar x * A σ).cost u.d.n).bddAbove
  obtain ⟨c,hc⟩ := exists_gt (max b ((Op.scalar x : u.d.R).cost u.d.n))
  rw [max_lt_iff] at hc
  have clear : ∀ σ, u.Clears x (u.sendB A σ) c := by
    intro σ
    obtain ⟨τ,rfl⟩ := u.br_surj σ
    rw [u.sendB_apply]
    exact u.send_clear (h τ).supp hx g (k τ (Finset.mem_univ _)) hc.2
      ((hb (Set.mem_range_self τ)).trans_lt hc.1)
  have le : u.params.priceB (u.sendB A) ≤ std c := by
    unfold Params.priceB
    rw [div_le_iff₀ (Op.cast_pos (OAI.NumberTheory.ShaFiniteness.Fits.large u.d.S))]
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K) (x : u.d.K) (capture_3 : ℕ), (∀ (σ : Gal((field u.d).K/ℚ)), Clear (capture_2 σ) x
       (c * Nat.cast capture_3)) → commonPrice capture_2 ≤ c * Nat.cast capture_3 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
        have q48 := @NF.total._proof_1 ((params u).k) ((params u).L) ((params u).L) (NF.Gal (params u).k) (sendB u A)
        have q59 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul (std c) (hnatCast (params u).n)
        have q61 := @hnatCast._proof_1 ℝ Real.instNatCast ((params u).n)
        have q80 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal (params u).k) _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1)
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q78 := (fun (q2 : ShelfModel.Sample → Type)
          (q3 : Rep q1 u.h.I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q76 := (fun (q4 : ShelfModel.Sample → Type)
          (q5 : Rep q1 u.d.S q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q9 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2 i × q4 i) q11 q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q12
          (@Transfer.tr_std q1 StationField (field u.d)) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (Params.mat (params u)) _ (fun i => Matrix (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) q7 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q74 := (fun (q17 : Reidx q1)
          (q18 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q17.run i) × q4 (q17.run i)) (q2 (q17.run i) × q4 (q17.run i)) (field u.d).K) (q19 : Rep q17.stage (sendB u A) q18) => have q72 := (fun
          (q20 : ShelfModel.Sample → u.d.K) (q21 : Rep q17.stage x q20) => have q70 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q17.stage u.d.n q22) => have q44 := (fun (q24 : Obj.El (NF.Gal (params u).k)) (q25 : Reidx q17.stage)
          (q26 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q17.run (q25.run i)))
          (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q17) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q17.run (q25.run i))) q28 (Rep.reidx
          (Rep.reidx q5 q17) q25) :); have q30 := (@ieval._proof_1 (NF.Gal (params u).k) (Params.mat (params u)) (sendB u A) q24 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal
          (params u).k) _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage)
          (@Transfer.tr_std _ _ _))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2 (q17.run (q25.run i)) × q4 (q17.run (q25.run i)))
          (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
          (Rep.reidx q3 q17) q25)) (Rep.reidx (Rep.reidx q5 q17) q25))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2 (q17.run (q25.run i)) × q4 (q17.run
          (q25.run i))) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q17) q25))
          (Rep.reidx (Rep.reidx q5 q17) q25))) :); have q34 := (@Transfer.tr_std q25.stage StationField (field u.d) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i =>
          field u.d) q33 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (params u)) _
          (fun i => Matrix (q2 (q17.run (q25.run i)) × q4 (q17.run (q25.run i))) (q2 (q17.run (q25.run i)) × q4 (q17.run (q25.run i))) (field u.d).K) q31 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (NF.Gal
          (params u).k) (Params.mat (params u))) _ (sendB u A) _ (fun i => q18 (q25.run i)) q37 (@Rep.reidx _ _ _ _ q18 q19 q25) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (NF.Gal (params u).k) _ q24 _ q26 q38 q27 :);
          have q40 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) (Params.mat (params u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) (ieval (sendB u A) q24) (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q25.run i))⟩, q4 (q17.run
          (q25.run i))⟩) (fun i => q18 (q25.run i) (q26 i)) q29 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q39) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) (fixed u.d.K) _ x _ (fun i => q20 (q25.run i)) q40
          (Rep.reidx q21 q25) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ u.d.n _ (fun i => q22 (q25.run i)) q41 (Rep.reidx q23 q25) :); (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2
          (c * Nat.cast ρ.2)) _ _ q42 :) :); have q45 := (@Transfer.tr_all q17.stage (NF.Gal (params u).k) (fun i => Gal((field u.d).K/ℚ)) (fun σ => Clears u x (ieval (sendB u A) σ) c) (fun i σ => Clear (q18 i σ) (q20 i) (c * Nat.cast
          (q22 i))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q44 :); have q69 := (fun (q46 : Reidx q17.stage)
          (q47 : ∀ (i : ShelfModel.Sample) (σ : Gal((field u.d).K/ℚ)), Clear (q18 (q46.run i) σ) (q20 (q46.run i)) (c * Nat.cast (q22 (q46.run i)))) => have q49 := (@Transfer.tr_std q46.stage StationField (field u.d) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) (@Transfer.Prog.models_empty q46.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (NF.Gal (params u).k) _ (fun i => Gal((field u.d).K/ℚ)) q50 (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _
          (fun i => q2 (q17.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q3 q17) q46) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q17.run
          (q46.run i))) q52 (Rep.reidx (Rep.reidx q5 q17) q46) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          ((params u).L) _ (fun i => q2 (q17.run (q46.run i)) × q4 (q17.run (q46.run i))) q51 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2 (q17.run
          (q46.run i)) × q4 (q17.run (q46.run i))) q55 q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr (NF.Gal (params u).k) (NF.mat (params u).k (params u).L (params u).L)) _
          (sendB u A) _ (fun i => q18 (q46.run i)) q56 (@Rep.reidx _ _ _ _ q18 q19 q46) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.total (sendB u A)) _ (fun i => commonPrice (q18 (q46.run i)))
          (@Transfer.Prog.models_empty q46.stage) (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q57) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) (@Transfer.Prog.models_empty q46.stage)
          (@Transfer.tr_std q46.stage ℝ c) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((params u).n) _ (fun i => q22 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q23 q46) :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (params u).n) _ (fun i => Nat.cast (q22 (q46.run i))) q60 (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q62) :); have q64 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (std c * hnatCast (params u).n) _ (fun i => c * Nat.cast (q22 (q46.run i))) q58 (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q63) :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q64 :);
          have q67 := (fun (q66 : ShelfModel.Sample) => q0 _ _ _ _ _ (q47 q66) :); (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q65 q67) :) :); (Transfer.dischargeProof _ _ _ clear _ q45 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q17.stage Type ℕ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type u.d.K) q72 :) :); (Transfer.discharge _ _ (Params.branch (params u)) _ _ q16 q74 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
        exact Transfer.doneClose _ _ q80); clear x hx g k hb hc clear; intro capture capture capture x capture clear)
    exact commonPrice_le clear
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Params.priceB (params u) (sendB u A)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   let q11 := Tropic.Op.sub q6 q3 (std c)
   let q12 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => std c) fun h => q11) }
   have q14 := @Iff.mp _ (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 q3 (std c)) le
   have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q12 3 q11 7 rfl rfl) q14
   let q20 := Tropic.Step.two q6
   have q28 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q30 := fun (q1 : ¬Grow 2 q3 1) => have q21 := (fun (q18 : Tropic.Good q6 true true q3) => have q19 := (Tropic.Step.sign_zero q6 q3 (Params.priceB_nonneg (params u) (sendB u A)) q18 :); (Tropic.Step.cmp_z q6 q20 q3 q7 q1 q19 :) :);
     have q23 := (fun (q10 : ¬Tropic.Promo q6 true q3 (std c)) => have q13 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 (std c) 7 rfl rfl) q10 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _
     (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q16 :); (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0 (@Tropic.checked q6 q12 _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q23) :); have q25 := (Tropic.Step.cmp_link _ q20 _ _ q24 (Tropic.Step.cmp_z q6 q20 q3 q7 q1) :); have q26 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q6 q12 2 (std c) 7 rfl rfl) _ _
     (Tropic.spot_intro q6 q12 0 q7 7 rfl rfl) (And.left (trop_std c)) q25 (Tropic.Mag.rootMark q6 q20) :); have q27 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q6 q12 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2
     (std c) 7 rfl rfl) q24 (Tropic.Step.cmp_z q6 q20 q3 q7 q1) (Tropic.Mag.rootMark q6 q20) :); have q29 := (Tropic.Mag.forceOut _ _ _ q20 _ _ (Tropic.spot_intro q6 q12 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 7 rfl rfl) q1 q9 _
     (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
   exact Classical.byContradiction q30)

theorem sendB_cheap {A : u.d.Bop} (h : A.Rat) : u.params.CheapB (u.sendB A) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v (params u).sharp) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp _))
   have q5 := Tropic.Step.cmp_link q3 (ScaleSeq.Ej 54) (Scale.v (params u).sharp) (Tropic.Step.one q3) (@And.left _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q4)
   have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Params.priceB (params u) (sendB u A) }) 0 (Tropic.Step.one q3) 5 rfl rfl
   have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Params.priceB (params u) (sendB u A) }) 1 (Params.priceB (params u) (sendB u A)) 5 rfl rfl
   have q9 := Tropic.Mag.twoMark q3 (Scale.v (Params.d (params u)))
   have q11 := Tropic.checked q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Params.priceB (params u) (sendB u A) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
   have q13 := fun (q1 : ¬Params.CheapB (params u) (sendB u A)) => have q8 := (Tropic.Step.cmp_z q3 (Scale.v (Params.d (params u))) (Params.priceB (params u) (sendB u A)) (Tropic.Step.one q3) q1 :); have q10 := (Tropic.Mag.weak _ _ _
     (Tropic.Step.two q3) _ _ q7 _ _ q6 (sendB_price _ h) q8 q9 :); have q12 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q7 q1 q5 _ q10 q11 :); (Tropic.Mag.finish _ _ q12 :)
   exact Classical.byContradiction q13)

theorem send_cheap {A : u.d.R} (h : A.Rat u.d.n) : u.params.Cheap (u.send A) := by
  rw [←u.params.cheapB_vert, ←u.sendB_lift]
  exact u.sendB_cheap (fun _ => h)

end OAI.NumberTheory.ShaFiniteness.Init.Setup
