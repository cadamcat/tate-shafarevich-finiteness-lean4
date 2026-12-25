-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Represent
public import OAI.NumberTheory.ShaFiniteness.Initial.Setup
public import OAI.NumberTheory.ShaFiniteness.FS.Branch
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest
public import OAI.NumberTheory.ShaFiniteness.Op.Rat

/-!
# Sending operators to the initial station
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

open Classical

variable (u : Setup)

def send (A : u.d.R) : u.params.mat :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → (delta% ρ.2) ≃ (delta% ρ.2))) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix
    ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (field u.d).K) (fun ρ => Represent.send (delta% (delta% ρ.1).2)
    (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → (delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra u.d.K Gate))
    (opObj u.d.S u.d.K Gate) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → (delta% ρ.2) ≃ (delta% ρ.2)) (Arr (fixed Gate) (HPerm (delta% u.h.1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.d.5)) (delta% u.h.1)) (delta% u.h.5)) A) (Params.mat (params u)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       let q14 := Arr (fixed Gate) (HPerm u.h.I)
       let q23 := opObj u.d.S u.d.K Gate
       have q40 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q38 := (fun
         (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ u.h.I _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q5 q8 :);
         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q37 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Gate → q2 (q11.run i) ≃ q2 (q11.run i)) (q13 : Rep q11.stage u.h.move q12) =>
         have q35 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q11.stage u.d.S q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q15 (@Transfer.Prog.models_empty q11.stage) q16 :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q18 :); have q34 := (fun
         (q20 : Reidx q11.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q15 (q20.run i)) (q15 (q20.run i)) (MonoidAlgebra u.d.K Gate)) (q22 : Rep q20.stage A q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
         (fun i => q15 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q16 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q11.run (q20.run i))) q24 (Rep.reidx
         (Rep.reidx q3 q11) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q14 _ u.h.move _ (fun i => q12 (q20.run i)) q25 (Rep.reidx q13 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 _ A _ q21 q26 q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((params u).L) _ (fun i => q2 (q11.run (q20.run i)) × q15 (q20.run i))
         (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
         (Rep.reidx q3 q11) q20)) (Rep.reidx q16 q20))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((params u).L) _ (fun i => q2 (q11.run (q20.run i)) × q15 (q20.run i)) q28 (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q11) q20)) (Rep.reidx q16 q20))) :);
         have q30 := (@Transfer.tr_std q20.stage StationField (field u.d) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q29 q30 :);
         have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :); have q33 := (@Transfer.Prog.fits q20.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2
         (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2))
         (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.d.S) u.h.I) u.h.move) A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q15 (q20.run i)⟩, q2 (q11.run (q20.run i))⟩, q12 (q20.run i)⟩, q21 i⟩) q27 q32 :);
         (Transfer.doneBase q20.stage _ q33 :) :); (Transfer.discharge _ _ q23 _ _ q19 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q35 :) :); (Transfer.discharge _ _ q14 _ _ q10 q37 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
       exact Transfer.doneClose _ _ q40))

@[simp] theorem send_zero : u.send 0 = 0 := by
  (suffices q0 : ∀ (capture : Type), ∀ (x3 : Type), ∀ (x4 : Gate → capture ≃ capture), @Eq (Matrix (capture × x3) (capture × x3) (field u.d).K) (@Represent.send x3 capture Gate ((field u.d).K) _ x4 (@OfNat.ofNat (Matrix x3 x3
     (MonoidAlgebra u.d.K Gate)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x3 x3 (MonoidAlgebra u.d.K Gate)) (@Matrix.zero x3 x3 (MonoidAlgebra u.d.K Gate) (@AddZero.toZero (MonoidAlgebra u.d.K Gate) (@AddZeroClass.toAddZero
     (MonoidAlgebra u.d.K Gate) (@AddMonoid.toAddZeroClass (MonoidAlgebra u.d.K Gate) MonoidAlgebra.ring.toAddMonoid))))))) (@OfNat.ofNat (Matrix (capture × x3) (capture × x3) (field u.d).K) (nat_lit 0) (@Zero.toOfNat0 (Matrix
     (capture × x3) (capture × x3) (field u.d).K) (@Matrix.zero (capture × x3) (capture × x3) ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q16 := Arr (fixed Gate) (HPerm u.h.I)
      let q37 := opObj u.d.S u.d.K Gate
      let q42 := (params u).L
      let q46 := (params u).k
      have q56 := fun (q17 : ShelfModel.Stage) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q17) (@Transfer.tr_std q17 Type Gate) :); have q54 := (fun
        (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 u.h.I q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q18 q21 q19 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q18 i ≃ q18 i) q20 q23 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q53 := (fun (q26 : Reidx q17) (q27 : (i : ShelfModel.Sample) → Gate → q18 (q26.run i) ≃ q18 (q26.run i)) (q28 : Rep q26.stage u.h.move q27) =>
        have q51 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q26.stage u.d.S q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q29 (@Transfer.Prog.models_empty q26.stage) q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q32 :); have q50 := (fun
        (q34 : Reidx q26.stage) (q35 : (i : ShelfModel.Sample) → Matrix (q29 (q34.run i)) (q29 (q34.run i)) (MonoidAlgebra u.d.K Gate)) (q36 : @Rep q34.stage q37 (fun i => Matrix (q29 (q34.run i)) (q29 (q34.run i))
        (MonoidAlgebra u.d.K Gate)) 0 q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q29 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q30 q34) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q18 (q26.run (q34.run i))) q38 (Rep.reidx (Rep.reidx q19 q26) q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Gate → ρ.2 ≃ ρ.2) q16 _ u.h.move _ (fun i => q27 (q34.run i)) q39 (Rep.reidx q28 q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q37 _ 0 _ q35 q40 q36 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q18 (q26.run (q34.run i)) × q29 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q19 q26) q34)) (Rep.reidx q30 q34))) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q18 (q26.run (q34.run i)) × q29 (q34.run i)) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q19 q26) q34)) (Rep.reidx q30 q34))) :); have q45 := (@Transfer.tr_std q34.stage StationField (field u.d) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q46 _ (fun i => field u.d) q44 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q47 :);
        have q49 := (@Transfer.Prog.fits q34.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2)
        (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q37 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.d.S) u.h.I) u.h.move) 0)
        (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q34.run i)⟩, q18 (q26.run (q34.run i))⟩, q27 (q34.run i)⟩, q35 i⟩) q41 q48 :); (Transfer.doneBase q34.stage _ q49 :) :); (Transfer.discharge _ _ q37 _ _ q33 q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage (Type 1) Type) q51 :) :); (Transfer.discharge _ _ q16 _ _ q25 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q54 :)
      have q60 := @HMatrix.instZeroEl._proof_1 u.d.S u.d.S (MonoidAlgebra u.d.K Gate) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q78 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q76 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q7 q10 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q74 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q73 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Gate → q2
        (q13.run i) ≃ q2 (q13.run i)) (q15 : Rep q13.stage u.h.move q14) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run i)) q57 (Rep.reidx q3 q13) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q16 _ u.h.move _ q14 q58 q15 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ q60 _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13))
        (Rep.reidx q6 q13)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q37 _ 0 _ (fun i => 0) q59 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q56) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q2 (q13.run i) × q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13)) (Rep.reidx q6 q13))) :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q42 _ (fun i => q2 (q13.run i) × q5 (q13.run i)) q64 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13)) (Rep.reidx q6 q13))) :); have q66 := (@Transfer.tr_std q13.stage StationField (field u.d) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q46 _ (fun i => field u.d) q65 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElMat._proof_1 q46 q42 q42) _ q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => q0 (q2 (q13.run q69)) (q5
        (q13.run q69)) (q14 q69) :); have q72 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (send u 0) _ _ _ q63 q68) q71 :); (Transfer.doneBase q13.stage _ q72 :) :); (Transfer.discharge _ _ q16 _ _ q12 q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :)
      exact Transfer.doneClose _ _ q78); intro capture capture capture); exact Represent.send_zero _

theorem send_add (A B : u.d.R) : u.send (A+B) = u.send A + u.send B := by
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : Type), ∀ (x6 : Gate → capture ≃ capture), ∀ (x7 : Matrix x5 x5 (MonoidAlgebra u.d.K Gate)), ∀ (x8 : Matrix x5 x5 (MonoidAlgebra u.d.K Gate)), @Eq (Matrix (capture × x5) (capture × x5)
     (field u.d).K) (@Represent.send x5 capture Gate ((field u.d).K) _ x6 (@HAdd.hAdd (Matrix x5 x5 (MonoidAlgebra u.d.K Gate)) (Matrix x5 x5 (MonoidAlgebra u.d.K Gate)) (Matrix x5 x5 (MonoidAlgebra u.d.K Gate)) (@instHAdd (Matrix x5 x5
     (MonoidAlgebra u.d.K Gate)) (@Matrix.add x5 x5 (MonoidAlgebra u.d.K Gate) (@AddCommMagma.toAdd (MonoidAlgebra u.d.K Gate) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra u.d.K Gate) (@AddCommMonoid.toAddCommSemigroup
     (MonoidAlgebra u.d.K Gate) MonoidAlgebra.ring.toAddCommMonoid))))) x7 x8)) (@HAdd.hAdd (Matrix (capture × x5) (capture × x5) (field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (Matrix (capture × x5) (capture × x5)
     (field u.d).K) (@instHAdd (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.add (capture × x5) (capture × x5) ((field u.d).K) (@Distrib.toAdd ((field u.d).K) (@instDistribOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))) (Represent.send x6 x7) (Represent.send x6 x8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := u.d.S
      let q8 := fixed Gate
      let q13 := HPerm u.h.I
      let q19 := Arr q8 q13
      let q26 := opObj q7 u.d.K Gate
      let q57 := (params u).L
      let q61 := fixed StationField
      let q62 := (params u).k
      let q65 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q7) u.h.I) u.h.move
      have q73 := fun (q33 : ShelfModel.Stage) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q33) (@Transfer.tr_std q33 Type Gate) :); have q71 := (fun
        (q34 : ShelfModel.Sample → Type) (q35 : Rep q33 u.h.I q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q34 (@Transfer.Prog.models_empty q33) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q34 q37 q35 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q34 i ≃ q34 i) q36 q39 :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q70 := (fun (q42 : Reidx q33) (q43 : (i : ShelfModel.Sample) → Gate → q34 (q42.run i) ≃ q34 (q42.run i)) (q44 : Rep q42.stage u.h.move q43) =>
        have q68 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q42.stage q7 q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q45 (@Transfer.Prog.models_empty q42.stage) q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q45 q47 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q48 :); have q67 := (fun (q50 : Reidx q42.stage)
        (q51 : (i : ShelfModel.Sample) → Matrix (q45 (q50.run i)) (q45 (q50.run i)) (MonoidAlgebra u.d.K Gate)) (q52 : Rep q50.stage (A + B) q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q45
        (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q46 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q34 (q42.run (q50.run i))) q53 (Rep.reidx (Rep.reidx q35 q42) q50) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q19 _ u.h.move _ (fun i => q43 (q50.run i)) q54 (Rep.reidx q44 q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q26 _ (A + B) _ q51 q55 q52 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => q34 (q42.run (q50.run i)) × q45 (q50.run i)) (@Transfer.Prog.models_empty q50.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q35 q42) q50))
        (Rep.reidx q46 q50))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => q34 (q42.run (q50.run i)) × q45 (q50.run i)) q58 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q35 q42) q50)) (Rep.reidx q46 q50))) :);
        have q60 := (@Transfer.tr_std q50.stage StationField (field u.d) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => StationField) q61 _ q62 _ (fun i => field u.d) q59 q60 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q63 :); have q66 := (@Transfer.Prog.fits q50.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix
        (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q26 q65 (A + B)) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q45 (q50.run i)⟩, q34 (q42.run (q50.run i))⟩, q43 (q50.run i)⟩, q51 i⟩) q56 q64 :); (Transfer.doneBase q50.stage _ q66 :) :);
        (Transfer.discharge _ _ q26 _ _ q49 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42.stage (Type 1) Type) q68 :) :); (Transfer.discharge _ _ q19 _ _ q41 q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 1) Type) q71 :)
      have q77 := @HMatrix.instAddEl._proof_1 q7 q7 (MonoidAlgebra u.d.K Gate) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd A B
      let q80 := HMatrix q7 q7 (MonoidAlgebra u.d.K Gate)
      have q85 := NF.instAddElMat._proof_1 q62 q57 q57 (send u A) (send u B)
      have q126 := fun (q90 : ShelfModel.Stage) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q90) (@Transfer.tr_std q90 Type Gate) :); have q124 := (fun
        (q91 : ShelfModel.Sample → Type) (q92 : Rep q90 u.h.I q91) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q91 (@Transfer.Prog.models_empty q90) q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q91 q94 q92 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q91 i ≃ q91 i) q93 q96 :);
        have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q123 := (fun (q99 : Reidx q90) (q100 : (i : ShelfModel.Sample) → Gate → q91 (q99.run i) ≃ q91 (q99.run i)) (q101 : Rep q99.stage u.h.move q100) =>
        have q121 := (fun (q102 : ShelfModel.Sample → Type) (q103 : Rep q99.stage q7 q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q102 (@Transfer.Prog.models_empty q99.stage) q103 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q102 q104 q103 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q105 :); have q120 := (fun
        (q107 : Reidx q99.stage) (q108 : (i : ShelfModel.Sample) → Matrix (q102 (q107.run i)) (q102 (q107.run i)) (MonoidAlgebra u.d.K Gate)) (q109 : Rep q107.stage A q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ (fun i => q102 (q107.run i)) (@Transfer.Prog.models_empty q107.stage) (Rep.reidx q103 q107) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q91 (q99.run (q107.run i))) q110
        (Rep.reidx (Rep.reidx q92 q99) q107) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q19 _ u.h.move _ (fun i => q100 (q107.run i)) q111 (Rep.reidx q101 q107) :); have q113 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q26 _ A _ q108 q112 q109 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => q91 (q99.run (q107.run i)) × q102 (q107.run i))
        (@Transfer.Prog.models_empty q107.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q107.stage) (Rep.reidx
        (Rep.reidx q92 q99) q107)) (Rep.reidx q103 q107))) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => q91 (q99.run (q107.run i)) × q102 (q107.run i)) q114 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q92 q99) q107)) (Rep.reidx q103 q107))) :);
        have q116 := (@Transfer.tr_std q107.stage StationField (field u.d) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => StationField) q61 _ q62 _ (fun i => field u.d) q115 q116 :); have q118 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q117 :); have q119 := (@Transfer.Prog.fits q107.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ =>
        Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q26 q65 A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q102 (q107.run i)⟩, q91 (q99.run (q107.run i))⟩, q100 (q107.run i)⟩, q108 i⟩) q113 q118 :); (Transfer.doneBase q107.stage _ q119 :) :);
        (Transfer.discharge _ _ q26 _ _ q106 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99.stage (Type 1) Type) q121 :) :); (Transfer.discharge _ _ q19 _ _ q98 q123 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q90 (Type 1) Type) q124 :)
      let q128 := NF.mat q62 q57 q57
      let q129 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q61 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q57) q57) q62
      have q167 := fun (q131 : ShelfModel.Stage) => have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q131) (@Transfer.tr_std q131 Type Gate) :); have q165 := (fun
        (q132 : ShelfModel.Sample → Type) (q133 : Rep q131 u.h.I q132) => have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q132 (@Transfer.Prog.models_empty q131) q133 :); have q136 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ q132 q135 q133 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i =>
        q132 i ≃ q132 i) q134 q137 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q138 :); have q164 := (fun (q140 : Reidx q131) (q141 : (i : ShelfModel.Sample) → Gate → q132 (q140.run i) ≃ q132 (q140.run i))
        (q142 : Rep q140.stage u.h.move q141) => have q162 := (fun (q143 : ShelfModel.Sample → Type) (q144 : Rep q140.stage q7 q143) => have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q143
        (@Transfer.Prog.models_empty q140.stage) q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q143 q145 q144 :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) _ _ q146 :); have q161 := (fun (q148 : Reidx q140.stage) (q149 : (i : ShelfModel.Sample) → Matrix (q143 (q148.run i)) (q143 (q148.run i)) (MonoidAlgebra u.d.K Gate)) (q150 : Rep q148.stage B q149) =>
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q143 (q148.run i)) (@Transfer.Prog.models_empty q148.stage) (Rep.reidx q144 q148) :); have q152 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q132 (q140.run (q148.run i))) q151 (Rep.reidx (Rep.reidx q133 q140) q148) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q19 _ u.h.move _ (fun i => q141 (q148.run i)) q152
        (Rep.reidx q142 q148) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q26 _ B _ q149 q153 q150 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _
        (fun i => q132 (q140.run (q148.run i)) × q143 (q148.run i)) (@Transfer.Prog.models_empty q148.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q148.stage) (Rep.reidx (Rep.reidx q133 q140) q148)) (Rep.reidx q144 q148))) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => q132 (q140.run
        (q148.run i)) × q143 (q148.run i)) q155 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q148.stage) (Rep.reidx
        (Rep.reidx q133 q140) q148)) (Rep.reidx q144 q148))) :); have q157 := (@Transfer.tr_std q148.stage StationField (field u.d) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => StationField) q61 _ q62 _ (fun i =>
        field u.d) q156 q157 :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q158 :); have q160 := (@Transfer.Prog.fits q148.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ =>
        Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q26 q65 B) (Params.mat (params u)) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q143 (q148.run i)⟩, q132 (q140.run (q148.run i))⟩, q141 (q148.run i)⟩, q149 i⟩) q154 q159 :); (Transfer.doneBase q148.stage _ q160 :) :); (Transfer.discharge _ _ q26 _ _ q147 q161 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140.stage (Type 1) Type) q162 :) :); (Transfer.discharge _ _ q19 _ _ q139 q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131 (Type 1) Type) q165 :)
      have q182 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q180 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 i ≃ q2 i) q9 q12 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q178 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q177 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Gate → q2
        (q16.run i) ≃ q2 (q16.run i)) (q18 : Rep q16.stage u.h.move q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q6 q16) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q16.run i)) q20 (Rep.reidx q6 q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q21 :);
        have q176 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q5 (q16.run (q23.run i))) (q5 (q16.run (q23.run i))) (MonoidAlgebra u.d.K Gate)) (q25 : Rep q23.stage A q24) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q16.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q16) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q7 _ (fun i => q5 (q16.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q6 q16) q23) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q28 :); have q175 := (fun
        (q30 : Reidx q23.stage) (q31 : (i : ShelfModel.Sample) → Matrix (q5 (q16.run (q23.run (q30.run i)))) (q5 (q16.run (q23.run (q30.run i)))) (MonoidAlgebra u.d.K Gate)) (q32 : Rep q30.stage B q31) =>
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q16.run (q23.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q23) q30) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q16.run (q23.run (q30.run i)))) q74 (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q23) q30) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Gate → ρ.2 ≃ ρ.2) q19 _ u.h.move _ (fun i => q17 (q23.run (q30.run i))) q75 (@Rep.reidx _ q19 _ _ _ (@Rep.reidx _ q19 _ _ q17 q18 q23) q30) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q16.run
        (q23.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q23) q30) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q16.run (q23.run
        (q30.run i)))) q78 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q23) q30) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q80 _ A _ (fun i => q24 (q30.run i)) q79
        (Rep.reidx q25 q30) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra u.d.K Gate)) q80 _ B _ q31 q81 q32 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q26 _ (A + B) _ (fun i => q24 (q30.run i) + q31 i) q76 (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q82) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q83 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => q2 (q16.run (q23.run (q30.run i))) × q5 (q16.run (q23.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q23) q30)) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q16) q23) q30))) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => q2 (q16.run (q23.run (q30.run i))) × q5 (q16.run (q23.run (q30.run i)))) q86 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q23) q30)) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q16) q23) q30))) :); have q88 := (@Transfer.tr_std q30.stage StationField (field u.d) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) q61 _ q62 _ (fun i => field u.d) q87 q88 :);
        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q126) _ (@Transfer.Prog.models_push _ _ _ q26 q65 A _ _ q76 (Rep.reidx q25 q30)) :); have q130 := (@Transfer.Prog.models_push q30.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q128 q129 (send u A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run (q23.run (q30.run i))) × q5 (q16.run (q23.run (q30.run i)))⟩, q2 (q16.run
        (q23.run (q30.run i))) × q5 (q16.run (q23.run (q30.run i)))⟩, field u.d⟩) (fun i => Represent.send (q17 (q23.run (q30.run i))) (q24 (q30.run i))) q89 q127 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q167) _ (@Transfer.Prog.models_push _ _ _ q26 q65 B _ q31 q76 q32) :); have q169 := (@Transfer.Prog.models_push q30.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q128 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q128 q129 (send u A)) (send u B) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q23.run (q30.run i))) × q5 (q16.run (q23.run (q30.run i)))⟩, q2 (q16.run (q23.run (q30.run i))) × q5 (q16.run (q23.run
        (q30.run i)))⟩, field u.d⟩, Represent.send (q17 (q23.run (q30.run i))) (q24 (q30.run i))⟩) (fun i => Represent.send (q17 (q23.run (q30.run i))) (q31 i)) q130 q168 :); have q170 := (Transfer.tr_eq _ _ (send u (A + B)) _ _ _ q84
        (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q169) :); have q173 := (fun (q171 : ShelfModel.Sample) => q0 (q2 (q16.run (q23.run (q30.run q171)))) (q5 (q16.run (q23.run (q30.run q171)))) (q17 (q23.run (q30.run q171))) (q24 (q30.run q171))
        (q31 q171) :); (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q170 q173) :) :); (Transfer.discharge _ _ q26 _ _ q29 q175 :) :); (Transfer.discharge _ _ q26 _ _ q22 q176 :) :); (Transfer.discharge _ _ q19 _ _ q15 q177 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q180 :)
      exact Transfer.doneClose _ _ q182); clear A B; intro capture capture capture A B); exact Represent.send_add ..

theorem send_neg (A : u.d.R) : u.send (-A) = -u.send A := by
  have h := u.send_add (-A) A
  rw [neg_add_cancel, u.send_zero] at h
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gate → capture ≃ capture) (A : Matrix capture_1 capture_1 (MonoidAlgebra u.d.K Gate)), 0 = Represent.send capture_2 (-A) + Represent.send capture_2 A → Represent.send capture_2
     (-A) = -Represent.send capture_2 A from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := u.d.S
      let q8 := fixed Gate
      let q18 := Arr q8 (HPerm u.h.I)
      let q25 := opObj q7 u.d.K Gate
      let q26 := (params u).k
      let q27 := (params u).L
      let q34 := fixed StationField
      let q37 := send u (-A)
      have q38 := NF.instAddElMat._proof_1 q26 q27 q27 q37 (send u A)
      let q68 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q7) u.h.I) u.h.move
      have q76 := fun (q39 : ShelfModel.Stage) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q39) (@Transfer.tr_std q39 Type Gate) :); have q74 := (fun
        (q40 : ShelfModel.Sample → Type) (q41 : Rep q39 u.h.I q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q40 (@Transfer.Prog.models_empty q39) q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q40 q43 q41 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q40 i ≃ q40 i) q42 q45 :);
        have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q73 := (fun (q48 : Reidx q39) (q49 : (i : ShelfModel.Sample) → Gate → q40 (q48.run i) ≃ q40 (q48.run i)) (q50 : Rep q48.stage u.h.move q49) =>
        have q71 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q48.stage q7 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q51 (@Transfer.Prog.models_empty q48.stage) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q51 q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q54 :); have q70 := (fun (q56 : Reidx q48.stage)
        (q57 : (i : ShelfModel.Sample) → Matrix (q51 (q56.run i)) (q51 (q56.run i)) (MonoidAlgebra u.d.K Gate)) (q58 : Rep q56.stage (-A) q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q51
        (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q52 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q40 (q48.run (q56.run i))) q59 (Rep.reidx (Rep.reidx q41 q48) q56) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q18 _ u.h.move _ (fun i => q49 (q56.run i)) q60 (Rep.reidx q50 q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q25 _ (-A) _ q57 q61 q58 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q40 (q48.run (q56.run i)) × q51 (q56.run i)) (@Transfer.Prog.models_empty q56.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q41 q48) q56))
        (Rep.reidx q52 q56))) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q40 (q48.run (q56.run i)) × q51 (q56.run i)) q63 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q41 q48) q56)) (Rep.reidx q52 q56))) :);
        have q65 := (@Transfer.tr_std q56.stage StationField (field u.d) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ q26 _ (fun i => field u.d) q64 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q66 :); have q69 := (@Transfer.Prog.fits q56.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix
        (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q25 q68 (-A)) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q51 (q56.run i)⟩, q40 (q48.run (q56.run i))⟩, q49 (q56.run i)⟩, q57 i⟩) q62 q67 :); (Transfer.doneBase q56.stage _ q69 :) :);
        (Transfer.discharge _ _ q25 _ _ q55 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48.stage (Type 1) Type) q71 :) :); (Transfer.discharge _ _ q18 _ _ q47 q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 1) Type) q74 :)
      have q77 := @HMatrix.instNegEl._proof_1 q7 q7 (MonoidAlgebra u.d.K Gate) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg A
      let q84 := NF.mat q26 q27 q27
      let q85 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q27) q27) q26
      have q123 := fun (q87 : ShelfModel.Stage) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q87) (@Transfer.tr_std q87 Type Gate) :); have q121 := (fun
        (q88 : ShelfModel.Sample → Type) (q89 : Rep q87 u.h.I q88) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q88 (@Transfer.Prog.models_empty q87) q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q88 q91 q89 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q88 i ≃ q88 i) q90 q93 :);
        have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q120 := (fun (q96 : Reidx q87) (q97 : (i : ShelfModel.Sample) → Gate → q88 (q96.run i) ≃ q88 (q96.run i)) (q98 : Rep q96.stage u.h.move q97) =>
        have q118 := (fun (q99 : ShelfModel.Sample → Type) (q100 : Rep q96.stage q7 q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q99 (@Transfer.Prog.models_empty q96.stage) q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q99 q101 q100 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q102 :); have q117 := (fun
        (q104 : Reidx q96.stage) (q105 : (i : ShelfModel.Sample) → Matrix (q99 (q104.run i)) (q99 (q104.run i)) (MonoidAlgebra u.d.K Gate)) (q106 : Rep q104.stage A q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ (fun i => q99 (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q100 q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q88 (q96.run (q104.run i))) q107
        (Rep.reidx (Rep.reidx q89 q96) q104) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q18 _ u.h.move _ (fun i => q97 (q104.run i)) q108 (Rep.reidx q98 q104) :); have q110 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q25 _ A _ q105 q109 q106 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q88 (q96.run (q104.run i)) × q99 (q104.run i))
        (@Transfer.Prog.models_empty q104.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q104.stage) (Rep.reidx
        (Rep.reidx q89 q96) q104)) (Rep.reidx q100 q104))) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q88 (q96.run (q104.run i)) × q99 (q104.run i)) q111 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q104.stage) (Rep.reidx (Rep.reidx q89 q96) q104)) (Rep.reidx q100 q104))) :);
        have q113 := (@Transfer.tr_std q104.stage StationField (field u.d) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ q26 _ (fun i => field u.d) q112 q113 :); have q115 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q114 :); have q116 := (@Transfer.Prog.fits q104.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ =>
        Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q25 q68 A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q99 (q104.run i)⟩, q88 (q96.run (q104.run i))⟩, q97 (q104.run i)⟩, q105 i⟩) q110 q115 :); (Transfer.doneBase q104.stage _ q116 :) :);
        (Transfer.discharge _ _ q25 _ _ q103 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96.stage (Type 1) Type) q118 :) :); (Transfer.discharge _ _ q18 _ _ q95 q120 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q121 :)
      have q154 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q152 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q9 q12 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q150 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q149 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Gate → q2
        (q15.run i) ≃ q2 (q15.run i)) (q17 : Rep q15.stage u.h.move q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q6 q15) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run i)) q19 (Rep.reidx q6 q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q20 :);
        have q148 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Matrix (q5 (q15.run (q22.run i))) (q5 (q15.run (q22.run i))) (MonoidAlgebra u.d.K Gate)) (q24 : Rep q22.stage A q23) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q22.run i))) q28 (Rep.reidx (Rep.reidx q6 q15) q22) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q27 _ (fun i => q2 (q15.run (q22.run i)) × q5 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q2 (q15.run
        (q22.run i)) × q5 (q15.run (q22.run i))) q31 q30 :); have q33 := (@Transfer.tr_std q22.stage StationField (field u.d) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ q26 _ (fun i => field u.d) q32 q33 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElMat._proof_1 q26 q27 q27) _ q35 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ q77 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q23
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q6 q15) q22)) (Rep.reidx (Rep.reidx q6 q15) q22)) q24) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q6 q15) q22) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q22.run i))) q79 (Rep.reidx (Rep.reidx q3 q15) q22) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q18 _ u.h.move _ (fun i => q16 (q22.run i)) q80
        (Rep.reidx q17 q22) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q25 _ (-A) _ (fun i => -q23 i) q81 q78 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q76) _ q82 :); have q86 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q84 q85 q37 (fun i => ⟨⟨⟨PUnit.unit, q2
        (q15.run (q22.run i)) × q5 (q15.run (q22.run i))⟩, q2 (q15.run (q22.run i)) × q5 (q15.run (q22.run i))⟩, field u.d⟩) (fun i => Represent.send (q16 (q22.run i)) (-q23 i)) q35 q83 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q123) _ (@Transfer.Prog.models_push _ _ _ q25 q68 A _ q23 q81 q24) :); have q125 := (@Transfer.Prog.models_push q22.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q84 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q84 q85 q37) (send u A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q22.run i)) × q5 (q15.run (q22.run i))⟩, q2 (q15.run (q22.run i)) × q5 (q15.run (q22.run i))⟩, field u.d⟩, Represent.send (q16 (q22.run i))
        (-q23 i)⟩) (fun i => Represent.send (q16 (q22.run i)) (q23 i)) q86 q124 :); have q126 := (Transfer.tr_eq _ _ _ _ _ _ q36 (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q125) :); have q147 := (fun (q127 : Reidx q22.stage)
        (q128 : ∀ (i : ShelfModel.Sample), 0 = Represent.send (q16 (q22.run (q127.run i))) (-q23 (q127.run i)) + Represent.send (q16 (q22.run (q127.run i))) (q23 (q127.run i))) => have q129 := (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q15) q22) q127 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q15.run (q22.run (q127.run i)))) (@Transfer.Prog.models_empty q127.stage) q129 :); have q131 := (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q15) q22) q127 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q22.run (q127.run i)))) q130 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
        Gate → ρ.2 ≃ ρ.2) q18 _ u.h.move _ (fun i => q16 (q22.run (q127.run i))) q132 (Rep.reidx (Rep.reidx q17 q22) q127) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ q77 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q127.stage) q129) q129) (@Rep.reidx _ q25 _ A q23 q24 q127)) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q25 _ (-A) _ (fun i => -q23 (q127.run i)) q133 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q76) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q2 (q15.run (q22.run (q127.run i))) × q5 (q15.run (q22.run (q127.run i))))
        (@Transfer.Prog.models_empty q127.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q127.stage) q131) q129)) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q2 (q15.run (q22.run (q127.run i))) × q5 (q15.run (q22.run (q127.run i)))) q137
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q127.stage) q131) q129)) :);
        have q139 := (@Transfer.tr_std q127.stage StationField (field u.d) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ q26 _ (fun i => field u.d) q138 q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q123) _ (@Transfer.Prog.models_push _ _ _ q25 q68 A _ _ q133 (@Rep.reidx _ q25 _ A q23 q24 q127)) :); have q142 := (@Transfer.Prog.models_push q127.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q84 q85 (send u A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q22.run (q127.run i))) × q5 (q15.run (q22.run (q127.run i)))⟩, q2 (q15.run
        (q22.run (q127.run i))) × q5 (q15.run (q22.run (q127.run i)))⟩, field u.d⟩) (fun i => Represent.send (q16 (q22.run (q127.run i))) (q23 (q127.run i))) q140 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instNegElMat._proof_1 q26 q27 q27 (send u A)) _ q142 :); have q145 := (fun (q144 : ShelfModel.Sample) => q0 _ _ _ _ (q128 q144) :); have q146 := (Transfer.finish _ _ (Transfer.tr_eq _ _ q37 _ _ _ q136 q143) q145 :);
        (Transfer.doneBase q127.stage _ q146 :) :); (Transfer.dischargeProof _ _ _ h _ q126 q147 :) :); (Transfer.discharge _ _ q25 _ _ q21 q148 :) :); (Transfer.discharge _ _ q18 _ _ q14 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q152 :)
      exact Transfer.doneClose _ _ q154); clear A h; intro capture capture capture A h)
  exact eq_neg_of_add_eq_zero_left h.symm

theorem send_scalar (x : Hy u.d.K) :
    u.send (Op.scalar x) = u.params.scalar (Transfer.Prog.read ((_ : PUnit.{1}) × u.d.K) (fun ρ => u.d.K) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => u.d.K) (fixed u.d.K) Transfer.Prog.empty x) (NF.K (params u).k) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → u.d.K) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) (fixed u.d.K) _ x _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => u.d.K) (fun ρ => ρ.2) _ (NF.K (params u).k) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); (Transfer.doneBase q1 _ q5 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type u.d.K) q6 :)
                                                exact Transfer.doneClose _ _ q8))) := by
  have e := u.h.move_one
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : Gate → capture ≃ capture), (x5 1 = Equiv.refl capture) → ∀ (x7 : Type), ∀ (x8 : DecidableEq x7), ∀ (x9 : u.d.K), @Eq (Matrix (capture × x7) (capture × x7) (field u.d).K)
     (@Represent.send x7 capture Gate ((field u.d).K) _ x5 (@Matrix.diagonal x7 (MonoidAlgebra u.d.K Gate) _ _ (fun (x10 : x7) => @MonoidAlgebra.single u.d.K Gate _ (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)) x9))) (@HSMul.hSMul ((field u.d).K) (Matrix (capture × x7) (capture × x7) (field u.d).K) (Matrix (capture × x7) (capture × x7) (field u.d).K) (@instHSMul
     ((field u.d).K) (Matrix (capture × x7) (capture × x7) (field u.d).K) (@Matrix.smul (capture × x7) (capture × x7) ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) x9 (@OfNat.ofNat (Matrix (capture × x7) (capture × x7)
     (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x7) (capture × x7) (field u.d).K) (@Matrix.one (capture × x7) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.h.I
      let q6 := fixed Gate
      let q16 := Arr q6 (HPerm q5)
      let q31 := u.d.S
      let q37 := fixed u.d.K
      let q58 := opObj q31 u.d.K Gate
      let q63 := (params u).L
      let q67 := fixed StationField
      let q68 := (params u).k
      let q71 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q31) q5) u.h.move
      have q79 := fun (q38 : ShelfModel.Stage) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Gate) (@Transfer.Prog.models_empty q38) (@Transfer.tr_std q38 Type Gate) :); have q77 := (fun
        (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 q5 q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q39 q42 q40 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q5) _ (fun i => q39 i ≃ q39 i) q41 q44 :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q76 := (fun (q47 : Reidx q38) (q48 : (i : ShelfModel.Sample) → Gate → q39 (q47.run i) ≃ q39 (q47.run i)) (q49 : Rep q47.stage u.h.move q48) =>
        have q74 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q47.stage q31 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ q50 (@Transfer.Prog.models_empty q47.stage) q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ q50 q52 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q53 :); have q73 := (fun
        (q55 : Reidx q47.stage) (q56 : (i : ShelfModel.Sample) → Matrix (q50 (q55.run i)) (q50 (q55.run i)) (MonoidAlgebra u.d.K Gate)) (q57 : Rep q55.stage (I := q58) (α := fun (i : ShelfModel.Sample) => Matrix (q50 (q55.run i)) (q50
        (q55.run i)) (MonoidAlgebra u.d.K Gate)) (Op.scalar x) q56) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q51 q55) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q39 (q47.run (q55.run i))) q59 (Rep.reidx (Rep.reidx q40 q47) q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Gate → ρ.2 ≃ ρ.2) q16 _ u.h.move _ (fun i => q48 (q55.run i)) q60 (Rep.reidx q49 q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q58 _ (Op.scalar x) _ q56 q61 q57 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => q39 (q47.run (q55.run i)) × q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q31 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q40 q47) q55)) (Rep.reidx q51 q55))) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => q39 (q47.run (q55.run i)) × q50 (q55.run i)) q64 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q31 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q40 q47) q55)) (Rep.reidx q51 q55))) :); have q66 := (@Transfer.tr_std q55.stage StationField (field u.d) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q67 _ q68 _ (fun i => field u.d) q65 q66 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q69 :);
        have q72 := (@Transfer.Prog.fits q55.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2)
        (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q58 q71 (Op.scalar x)) (Params.mat
        (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q50 (q55.run i)⟩, q39 (q47.run (q55.run i))⟩, q48 (q55.run i)⟩, q56 i⟩) q62 q70 :); (Transfer.doneBase q55.stage _ q72 :) :); (Transfer.discharge _ _ q58 _ _ q54 q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47.stage (Type 1) Type) q74 :) :); (Transfer.discharge _ _ q16 _ _ q46 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q77 :)
      have q83 := @Op.scalar._proof_1 q31 u.d.K Gate u.d.field Gate.instGroup u.d.idx x
      let q89 := Transfer.Prog.push PUnit.{1} (fun ρ => u.d.K) q37 Transfer.Prog.empty x
      let q90 := NF.K q68
      have q100 := fun (q91 : ShelfModel.Stage) => have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) q67 _ q68 _ (fun i => field u.d) (@Transfer.Prog.models_empty q91) (@Transfer.tr_std q91 StationField (field u.d)) :);
        have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q95 :); have q98 := (fun (q92 : ShelfModel.Sample → u.d.K) (q93 : Rep q91 x q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) q37 _ x _ q92
        (@Transfer.Prog.models_empty q91) q93 :); have q97 := (Transfer.Prog.fits _ (fun ρ => u.d.K) (fun ρ => ρ.2) _ q90 _ q94 q96 :); (Transfer.doneBase q91 _ q97 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 Type u.d.K) q98 :)
      have q101 := Transfer.doneClose _ _ q100
      let q102 := Transfer.Prog.read ((_ : PUnit.{1}) × u.d.K) (fun ρ => u.d.K) (fun ρ => ρ.2) q89 q90 q101
      have q129 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q127 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q5) _ (fun i => q2 i ≃ q2 i) q7 q10 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q126 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Gate → q2 (q13.run i) ≃ q2 (q13.run i)) (q15 : Rep q13.stage u.h.move q14) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Gate) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Gate) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q13.run i)) q18 (Rep.reidx q3 q13) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q5) _ (fun i => q2 (q13.run i) ≃ q2 (q13.run i)) q17 q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 (HPerm q5)) _ u.h.move _ q14 q21 q15 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ (std 1) _ (fun i => 1) q22
        (@Transfer.tr_std q13.stage Gate 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 (HPerm q5) u.h.move (std 1)) _ q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 q5) _ q18 :);
        have q26 := (Transfer.tr_eq _ _ (ieval u.h.move (std 1)) _ _ _ q24 q25 :); have q125 := (fun (q27 : Reidx q13.stage) (q28 : ∀ (i : ShelfModel.Sample), q14 (q27.run i) 1 = Equiv.refl (q2 (q13.run (q27.run i)))) => have q123 := (fun
        (q29 : ShelfModel.Sample → Type) (q30 : Rep q27.stage q31 q29) => have q121 := (fun (q32 : Reidx q27.stage) (q33 : (i : ShelfModel.Sample) → DecidableEq (q29 (q32.run i))) (q34 : Rep q32.stage (I := DecEqObj q31) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q29 (q32.run i))) idxDec q33) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q29 (q32.run i)) (@Transfer.Prog.models_empty q32.stage)
        (Rep.reidx q30 q32) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run (q27.run (q32.run i)))) q80 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q27) q32) :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q16 _ u.h.move _ (fun i => q14 (q27.run (q32.run i))) q81 (Rep.reidx (@Rep.reidx _ q16 _ _ q14 q15 q27) q32) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q31 _ (fun i => q29 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q30 q32) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q31) _ idxDec _ q33 q84 q34 :);
        have q103 := (@Transfer.tr_std q32.stage StationField (field u.d) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) q67 _ q68 _ (fun i => field u.d) (@Transfer.Prog.models_empty q32.stage) q103 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => q2 (q13.run (q27.run (q32.run i))) × q29 (q32.run i)) q104 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q31 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q27) q32)) (Rep.reidx q30 q32))) :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q63 _ (fun i => q2 (q13.run (q27.run (q32.run i))) × q29 (q32.run i)) q105 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q31 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q27) q32)) (Rep.reidx q30 q32))) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => q2 (q13.run (q27.run
        (q32.run i))) × q29 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q31 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q27) q32)) (Rep.reidx q30 q32))) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q67 _ q68 _ (fun i => field u.d) q109 q103 :);
        have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q68 q63) _ q110 :); have q119 := (fun (q35 : ShelfModel.Sample → u.d.K) (q36 : Rep q32.stage x q35) => have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        u.d.K) q37 _ x _ q35 q85 q36 :); have q87 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q58 q71 (Op.scalar x)
        (fun i => ⟨⟨⟨PUnit.unit, q29 (q32.run i)⟩, q2 (q13.run (q27.run (q32.run i)))⟩, q14 (q27.run (q32.run i))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q35 i)) q82 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q86) :);
        have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q87 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) q37 _ x _ q35 (@Transfer.Prog.models_empty q32.stage) q36 :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q90 _ q102 _ (fun i => q35 i) q106 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q107) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (NF.mat q68 q63 q63) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 (q13.run (q27.run (q32.run i))) × q29 (q32.run i)) (q2 (q13.run (q27.run (q32.run i))) × q29 (q32.run i))
        (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q13.run (q27.run (q32.run i))) × q29 (q32.run i)) (q2 (q13.run (q27.run (q32.run i))) × q29 (q32.run i)) (field u.d).K) (@Matrix.one (q2 (q13.run (q27.run (q32.run i))) × q29
        (q32.run i)) ((field u.d).K) (fun a b => propDecidable (a = b)) _ _))) q108 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q68 q63 q63 q102 1) _ q112 :); have q114 := (Transfer.tr_eq _ _ (send u
        (Op.scalar x)) (Params.scalar (params u) q102) _ _ q88 q113 :); have q117 := (fun (q115 : ShelfModel.Sample) => q0 _ _ (q28 (q32.run q115)) (q29 (q32.run q115)) (q33 q115) (q35 q115) :); (Transfer.doneBase q32.stage _
        (Transfer.finish _ _ q114 q117) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32.stage Type u.d.K) q119 :) :); (Transfer.discharge _ _ (DecEqObj q31) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ q29 (@Transfer.Prog.models_empty _) q30)) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage (Type 1) Type) q123 :) :);
        (Transfer.dischargeProof _ _ _ e _ q26 q125 :) :); (Transfer.discharge _ _ q16 _ _ q12 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q127 :)
      exact Transfer.doneClose _ _ q129); clear x e; intro capture capture e capture capture x)
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> simp [Matrix.one_apply, h, e]

@[simp] theorem send_one : u.send 1 = 1 := by
  rw [← Op.scalar_one, send_scalar]
  (suffices q0 : ∀ (capture : Type), ∀ (x3 : Type), @Eq (Matrix (capture × x3) (capture × x3) (field u.d).K) (@HSMul.hSMul ((field u.d).K) (Matrix (capture × x3) (capture × x3) (field u.d).K) (Matrix (capture × x3) (capture × x3)
     (field u.d).K) (@instHSMul ((field u.d).K) (Matrix (capture × x3) (capture × x3) (field u.d).K) (@Matrix.smul (capture × x3) (capture × x3) ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul ((field u.d).K)
     (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) 1 (@OfNat.ofNat (Matrix (capture × x3)
     (capture × x3) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x3) (capture × x3) (field u.d).K) (@Matrix.one (capture × x3) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) (@OfNat.ofNat (Matrix (capture × x3) (capture × x3) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x3) (capture × x3) (field u.d).K) (@Matrix.one
     (capture × x3) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := (params u).k
      let q7 := (params u).L
      let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => u.d.K) (fixed u.d.K) Transfer.Prog.empty 1
      let q9 := NF.K q6
      have q19 := fun (q10 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q6 _ (fun i => field u.d) (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 StationField
        (field u.d)) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q14 :); have q17 := (fun (q11 : ShelfModel.Sample → u.d.K) (q12 : @Rep q10 (fixed u.d.K) (fun i => u.d.K) 1 q11) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) (fixed u.d.K) _ 1 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => u.d.K) (fun ρ => ρ.2) _ q9 _ q13 q15 :);
        (Transfer.doneBase q10 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type u.d.K) q17 :)
      have q20 := Transfer.doneClose _ _ q19
      let q21 := Transfer.Prog.read ((_ : PUnit.{1}) × u.d.K) (fun ρ => u.d.K) (fun ρ => ρ.2) q8 q9 q20
      have q41 := fun (q1 : ShelfModel.Stage) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q6 _ (fun i => field u.d) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField
        (field u.d)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) (fixed u.d.K) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 u.d.K 1) :); have q39 := (fun (q2 : ShelfModel.Sample → Type)
        (q3 : Rep q1 u.h.I q2) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q37 := (fun (q4 : ShelfModel.Sample → Type)
        (q5 : Rep q1 u.d.S q4) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q4 q23 q5 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q2 i × q4 i) q22 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i =>
        q2 i × q4 i) q26 q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q9 _ q21 _ (fun i => 1) q27 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instOneElMat._proof_1 q6 q7) _ (@Transfer.Prog.models_push q1 _ _ _ _ q6 _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty q1) q25) (@Transfer.tr_std q1 StationField (field u.d))) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (NF.mat q6 q7 q7) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) (nat_lit 1) (@One.toOfNat1
        (Matrix (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) (@Matrix.one (q2 i × q4 i) ((field u.d).K) (fun a b => propDecidable (a = b)) _ _))) q29 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instSMulElKMat._proof_1 q6 q7 q7 q21 1) _ q31 :); have q33 := (Transfer.tr_eq _ _ (Params.scalar (params u) q21) _ _ _ q32 q30 :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 (q2 q34) (q4 q34) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :)
      exact Transfer.doneClose _ _ q41); intro capture capture); simp

theorem send_pow (p : Nat.Primes) (d : ℝ) :
    u.send (u.d.pow p d) = u.params.powMat (std p) (qExponent u.d.n p d) := by
  unfold Script.pow Op.qpow qScalar
  rw [send_scalar]
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : Type), ∀ (x6 : ℤ), @Eq (Matrix (capture × x5) (capture × x5) (field u.d).K) (@HSMul.hSMul ((field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (Matrix (capture × x5)
     (capture × x5) (field u.d).K) (@instHSMul ((field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.smul (capture × x5) (capture × x5) ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul
     ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) (Nat.cast p.val ^ x6)
     (@OfNat.ofNat (Matrix (capture × x5) (capture × x5) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.one (capture × x5) ((field u.d).K) (fun a b => propDecidable (a = b))
     (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) (@HSMul.hSMul ((field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (@instHSMul
     ((field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.smul (capture × x5) (capture × x5) ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) (@HPow.hPow ((field u.d).K) ℤ ((field u.d).K) (@instHPow
     ((field u.d).K) ℤ (@ZPow.toPow ((field u.d).K) ((field u.d).field.toDivisionRing.toDivInvMonoid.toZPow))) (@Nat.cast ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toNatCast) p.val) x6) (@OfNat.ofNat (Matrix
     (capture × x5) (capture × x5) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.one (capture × x5) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero
     ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := (qExponent u.d.n p).toFun d
      let q9 := (params u).k
      let q10 := (params u).L
      have q11 := @qScalar._proof_1 u.d.K u.d.field u.d.n p d
      let q12 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => u.d.K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty q8) (fixed u.d.K) q11
      let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => u.d.K) (fixed u.d.K) Transfer.Prog.empty q12
      let q14 := NF.K q9
      have q24 := fun (q15 : ShelfModel.Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q9 _ (fun i => field u.d) (@Transfer.Prog.models_empty q15) (@Transfer.tr_std q15 StationField
        (field u.d)) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q19 :); have q22 := (fun (q16 : ShelfModel.Sample → u.d.K) (q17 : Rep q15 q12 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => u.d.K)
        (fixed u.d.K) _ q12 _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q21 := (Transfer.Prog.fits _ (fun ρ => u.d.K) (fun ρ => ρ.2) _ q14 _ q18 q20 :); (Transfer.doneBase q15 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type u.d.K) q22 :)
      have q25 := Transfer.doneClose _ _ q24
      let q26 := Transfer.Prog.read ((_ : PUnit.{1}) × u.d.K) (fun ρ => u.d.K) (fun ρ => ρ.2) q13 q14 q25
      let q36 := NF.mat q9 q10 q10
      let q39 := DFunLike.coe (qExponent u.d.n p) d
      have q40 := Params.powMat._proof_1 (params u) (std p) q39
      let q41 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ => Nat.cast ρ.1.2.val ^ ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ)
        (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q9) (std p)) q39) q14 q40
      have q56 := fun (q1 : ShelfModel.Stage) => have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q9 _ (fun i => field u.d) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField
        (field u.d)) :); have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q52 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q4 q28 q5 :); have q30 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => q2 i × q4 i) q27 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q10 _ (fun i => q2 i × q4 i) q31 q30 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q9 q10) _ (@Transfer.Prog.models_push q1 _ _ _ _ q9 _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q10 _ _ (@Transfer.Prog.models_empty q1) q30) (@Transfer.tr_std q1 StationField (field u.d))) :); have q50 := (fun (q6 : ShelfModel.Sample → ℤ) (q7 : Rep q1 q8 q6) => have q33 := (Transfer.Prog.models_push _
        (fun ρ => u.d.K) (fixed u.d.K) _ q12 _ ((fun i => Nat.cast p.val ^ q6 i : (ShelfModel.Sample → u.d.K)) :) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q11 _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q14 _ q26 _ ((fun i => Nat.cast p.val ^ q6 i : (ShelfModel.Sample → u.d.K)) :) q32
        (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q36 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 i × q4 i) (q2 i × q4 i)
        (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) (@Matrix.one (q2 i × q4 i) ((field u.d).K) (fun a b => propDecidable (a = b)) _ _))) q34 q35 :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q9 q10 q10 q26 1) _ q37 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ q40 _ (@Transfer.Prog.models_push q1 _ _ _ _ q39 _ q6
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field u.d))) (@Transfer.tr_std q1 _ p)) q7) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q14 _ q41 _ ((fun i => Nat.cast p.val ^ q6 i : (ShelfModel.Sample → (field u.d).K)) :) q32 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q36 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) (@Matrix.one
        (q2 i × q4 i) ((field u.d).K) (fun a b => propDecidable (a = b)) _ _))) q43 q35 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q9 q10 q10 q41 1) _ q44 :); have q46 := (Transfer.tr_eq _ _ (Params.scalar
        (params u) q26) (Params.powMat (params u) (std p) q39) _ _ q38 q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => q0 (q2 q47) (q4 q47) (q6 q47) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q46 q48) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
      exact Transfer.doneClose _ _ q56); intro capture capture capture); rfl

theorem standard_of_mem {X : Type} {s : Set X} (hs : s.Finite) {x : Hy X} (h : (Transfer.Prog.readProp ((_ : PUnit.{1}) × X) (fun ρ => (delta% ρ.2) ∈ s) (Transfer.Prog.push PUnit.{1} (fun ρ => X) (fixed X) Transfer.Prog.empty x))) :
    ∃ y : X, x = std y := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact False.elim (by (suffices q0 : ∀ {x : X}, Membership.mem (γ := Set X) ∅ x → False from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → X) (q3 : Rep q1 x q2) => have q8 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Membership.mem
                                        (γ := Set X) ∅ (q2 (q4.run i))) => have q7 := (Transfer.finish _ _ (@Transfer.tr_const q4.stage False) (fun (q6 : ShelfModel.Sample) => q0 (q5 q6)) :); (Transfer.doneBase q4.stage _ q7 :) :);
                                        (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ x _ q2 (@Transfer.Prog.models_empty q1) q3)) q8 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type X) q10 :)
                                      exact Transfer.doneClose _ _ q12); clear x h; intro x h); exact h)
  | @insert y s _ _ ih =>
    have : x = std y ∨ (Transfer.Prog.readProp ((_ : PUnit.{1}) × X) (fun ρ => (delta% ρ.2) ∈ s) (Transfer.Prog.push PUnit.{1} (fun ρ => X) (fixed X) Transfer.Prog.empty x)) := by 
                                      (suffices q0 : ∀ {x : X}, x ∈ insert y s → x = y ∨ x ∈ s from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → X) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => X) (fixed X) _ x _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ insert y s) _ _ q4 :); have q13 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2
                                            (q6.run i) ∈ insert y s) => have q8 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q6) (@Transfer.tr_std q6.stage X y) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => X) (fixed X) _ x _
                                            (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ s) _ _ q9 :); have q12 := (Transfer.finish _ _
                                            (Transfer.tr_or _ _ _ _ q8 q10) (fun (q11 : ShelfModel.Sample) => q0 (q7 q11)) :); (Transfer.doneBase q6.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ h _ q5 q13 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type X) q14 :)
                                          exact Transfer.doneClose _ _ q16); clear x ih h; intro x h); exact h
    exact this.elim (fun e => ⟨_,e⟩) ih

private theorem send_mul_aux {S I G K : Type} [Field K] (m : G → Equiv.Perm I)
    [Group G] [Finite I] [Fintype S] (A B : Matrix S S (MonoidAlgebra K G))
    (hm : ∀ i j k, ∀ g ∈ (A i k).coeff.support, ∀ h ∈ (B k j).coeff.support,
      m (g*h) = m g * m h) :
    letI := Fintype.ofFinite (I × S)
    Represent.send m (A*B) = Represent.send m A * Represent.send m B := by
  let := Fintype.ofFinite I
  change _ = _
  rw [Subsingleton.elim (Fintype.ofFinite (I × S)) (inferInstance : Fintype (I × S))]
  exact Represent.send_mul _ _ _ hm

set_option maxHeartbeats 4000000 in
theorem send_mul {A B : u.d.R} (hA : A.FiniteSupport) (hB : B.FiniteSupport) :
    u.send (A*B) = u.send A * u.send B := by
  obtain ⟨s,hs,a⟩ := hA
  obtain ⟨t,ht,b⟩ := hB
  have mul : ∀ g h : Hy Gate, (Transfer.Prog.readProp ((_ : PUnit.{1}) × Gate) (fun ρ => (delta% ρ.2) ∈ s) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) (fixed Gate) Transfer.Prog.empty g)) → 
                                         (Transfer.Prog.readProp ((_ : PUnit.{1}) × Gate) (fun ρ => (delta% ρ.2) ∈ t) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) (fixed Gate) Transfer.Prog.empty h)) →
      u.h.move (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => (delta% (delta% ρ.1).2) * (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) (fixed Gate)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) (fixed Gate) Transfer.Prog.empty g) h) (fixed Gate) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Gate) (q3 : Rep q1 g q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ g _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → Gate) (q5 : Rep q1 h q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ h _ q4 q6 q5 :);
                      have q8 := (Transfer.Prog.fits _ (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) _ (fixed Gate) _ q7 (@Transfer.tr_std q1 Type Gate) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                      (@Transfer.tr_std q1 Type Gate) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate) q11 :)
                    exact Transfer.doneClose _ _ q13))) = u.h.move g * u.h.move h := by
    intro g h hg hh
    obtain ⟨g,rfl⟩ := standard_of_mem hs hg
    obtain ⟨h,rfl⟩ := standard_of_mem ht hh
    have k := u.h.move_mul g h
    (suffices q0 : ∀ (capture : Type) (capture_1 : Gate → capture ≃ capture), capture_1 (g * h) = Equiv.trans (capture_1 h) (capture_1 g) → capture_1 (g * h) = Equiv.trans (capture_1 h) (capture_1 g) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := u.h.I
        let q6 := fixed Gate
        let q16 := u.h.move
        let q17 := HPerm q5
        let q26 := ieval q16 (std h)
        let q27 := ieval q16 (std g)
        let q30 := HEquiv q5 q5
        let q31 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q5) q5
        let q34 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q30 q31 q26
        let q37 := q27 * q26
        let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q6 Transfer.Prog.empty (std g)) (std h)
        have q54 := fun (q42 : ShelfModel.Stage) => have q52 := (fun (q43 : ShelfModel.Sample → Gate) (q44 : Rep q42 (std g) q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Gate) q6 _ (std g) _ q43
          (@Transfer.Prog.models_empty q42) q44 :); have q50 := (fun (q45 : ShelfModel.Sample → Gate) (q46 : Rep q42 (std h) q45) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Gate) q6 _ (std h) _ q45 q47 q46 :);
          have q49 := (Transfer.Prog.fits _ (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) _ q6 _ q48 (@Transfer.tr_std q42 Type Gate) :); (Transfer.doneBase q42 _ q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q42 Type Gate) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Gate) q52 :)
        have q55 := Transfer.doneClose _ _ q54
        let q56 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) q41 q6 q55
        have q81 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q79 := (fun
          (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ u.h.I _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q5) _ (fun i => q2 i ≃ q2 i) q7 q10 :);
          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q77 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Gate → q2 (q13.run i) ≃ q2 (q13.run i)) (q15 : Rep q13.stage q16 q14) =>
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Gate) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Gate) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q5 _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q13.run i)) q19 (Rep.reidx q3 q13) :);
          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => q2 (q13.run i) ≃ q2 (q13.run i)) q18 q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q17) _ q16 _ q14 q22 q15 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ (std (g * h)) _ (fun i => g * h) q23
          (@Transfer.tr_std q13.stage Gate (g * h)) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q17 q16 (std (g * h))) _ q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q17 q16 (std h)) _
          (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q23 (@Transfer.tr_std _ _ h)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q13.run i)) q20 (Rep.reidx q3 q13) :);
          have q32 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q30 q31 q26 (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run i)⟩, q2 (q13.run i)⟩, q2 (q13.run i)⟩) (fun i =>
          q14 i h) q29 q28 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q17 q16 (std g)) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q23 (@Transfer.tr_std _ _ g)) :);
          have q35 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q30 q34 q27 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q13.run i)⟩, q2 (q13.run i)⟩, q2
          (q13.run i)⟩, q14 i h⟩) (fun i => q14 i g) q32 q33 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q5 q5 q5 q26 q27) _ q35 :); have q38 := (Transfer.tr_eq _ _ (ieval q16 (std (g * h))) q37 _ _ q25 q36 :);
          have q76 := (fun (q39 : Reidx q13.stage) (q40 : ∀ (i : ShelfModel.Sample), q14 (q39.run i) (g * h) = Equiv.trans (q14 (q39.run i) h) (q14 (q39.run i) g)) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _
          (fun i => Gate) (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type Gate) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q13.run (q39.run i)))
          (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q3 q13) q39) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q13.run (q39.run i))) q58 (Rep.reidx (Rep.reidx q3 q13) q39) :);
          have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => q2 (q13.run (q39.run i)) ≃ q2 (q13.run (q39.run i))) q57 q60 :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 q17) _ q16 _ (fun i => q14 (q39.run i)) q61 (@Rep.reidx _ _ _ _ q14 q15 q39) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ q55 _
          (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std _ _ g)) (@Transfer.tr_std _ _ h)) :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q56 _ (fun i => g * h) q62 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q17 q16 q56) _ q64 :); have q66 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q13.run (q39.run i))) q59 (Rep.reidx (Rep.reidx q3 q13) q39) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q17 q16 (std h)) _
          (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q62 (@Transfer.tr_std _ _ h)) :); have q68 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q30 q31 q26 (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q13.run (q39.run i))⟩, q2 (q13.run (q39.run i))⟩, q2 (q13.run (q39.run i))⟩) (fun i => q14 (q39.run i) h) q66 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 q17 q16 (std g)) _
          (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q62 (@Transfer.tr_std _ _ g)) :); have q70 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ =>
          ρ.1.1.2 ≃ ρ.1.2) q30 q34 q27 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q13.run (q39.run i))⟩, q2 (q13.run (q39.run i))⟩, q2 (q13.run (q39.run i))⟩, q14 (q39.run i) h⟩) (fun i => q14 (q39.run i) g) q68 q69 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q5 q5 q5 q26 q27) _ q70 :); have q72 := (Transfer.tr_eq _ _ (ieval q16 q56) q37 _ _ q65 q71 :); have q74 := (fun (q73 : ShelfModel.Sample) => q0 _ _ (q40 q73) :);
          (Transfer.doneBase q39.stage _ (Transfer.finish _ _ q72 q74) :) :); (Transfer.dischargeProof _ _ _ k _ q38 q76 :) :); (Transfer.discharge _ _ (Arr q6 (HPerm q5)) _ _ q12 q77 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
        exact Transfer.doneClose _ _ q81); clear k; intro capture capture k); exact k
  have f : HFinite u.h.I := inferInstance
  (suffices q0 : ∀ (capture : Type), ∀ {x15 : Matrix capture capture (MonoidAlgebra u.d.K Gate)}, (∀ (i j : capture) (g : Gate), DFunLike.coe
     (x15 i j).coeff g ≠ 0 → g ∈ s) → ∀ {x17 : Matrix capture capture (MonoidAlgebra u.d.K Gate)}, (∀ (i j : capture) (g : Gate), DFunLike.coe
     (x17 i j).coeff g ≠ 0 → g ∈ t) → ∀ (x19 : Type), ∀ (x20 : Gate → x19 ≃ x19), (∀ (g h : Gate), g ∈ s → h ∈ t → x20 (g * h) = Equiv.trans (x20 h) (x20 g)) → (Finite x19) → ∀ (x23 : Fintype capture), ∀ (x24 : Finite (x19 × capture)), @Eq
     (Matrix (x19 × capture) (x19 × capture) (field u.d).K) (@Represent.send capture x19 Gate ((field u.d).K) _ x20 (@HMul.hMul (Matrix capture capture (MonoidAlgebra u.d.K Gate)) (Matrix capture capture (MonoidAlgebra u.d.K Gate))
     (Matrix capture capture (MonoidAlgebra u.d.K Gate)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture (MonoidAlgebra u.d.K Gate) _ (@Distrib.toMul (MonoidAlgebra u.d.K Gate) (@instDistribOfSemiring
     (MonoidAlgebra u.d.K Gate) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x15 x17)) (@HMul.hMul (Matrix (x19 × capture) (x19 × capture) (field u.d).K) (Matrix (x19 × capture) (x19 × capture) (field u.d).K) (Matrix
     (x19 × capture) (x19 × capture) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (x19 × capture) (x19 × capture) (x19 × capture) ((field u.d).K) (@Fintype.ofFinite (x19 × capture) (NF.instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x19 × capture⟩, x19 × capture⟩, field u.d⟩, x19 × capture⟩, x24⟩, Represent.send x20 x15⟩, Represent.send x20 x17⟩)) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (Represent.send x20 x15) (Represent.send x20 x17)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.d.S
      let q12 := opObj q5 u.d.K Gate
      let q31 := u.h.I
      let q32 := fixed Gate
      let q37 := HPerm q31
      let q43 := Arr q32 q37
      let q44 := u.h.move
      let q53 := HPerm q31
      let q84 := HEquiv q31 q31
      let q85 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) q31
      have q110 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx q31 u.h.idx) (@instHFiniteOfHIdx q5 u.d.idx)
      let q115 := (params u).L
      let q147 := fixed StationField
      let q148 := (params u).k
      let q151 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) q31) q44
      have q159 := fun (q120 : ShelfModel.Stage) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Gate) (@Transfer.Prog.models_empty q120) (@Transfer.tr_std q120 Type Gate) :); have q157 := (fun
        (q121 : ShelfModel.Sample → Type) (q122 : Rep q120 q31 q121) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q121 (@Transfer.Prog.models_empty q120) q122 :); have q125 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ q121 q124 q122 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i =>
        q121 i ≃ q121 i) q123 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q127 :); have q156 := (fun (q129 : Reidx q120) (q130 : (i : ShelfModel.Sample) → Gate → q121 (q129.run i) ≃ q121 (q129.run i))
        (q131 : Rep q129.stage q44 q130) => have q154 := (fun (q132 : ShelfModel.Sample → Type) (q133 : Rep q129.stage q5 q132) => have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q132
        (@Transfer.Prog.models_empty q129.stage) q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q132 q134 q133 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) _ _ q135 :); have q153 := (fun (q137 : Reidx q129.stage) (q138 : (i : ShelfModel.Sample) → Matrix (q132 (q137.run i)) (q132 (q137.run i)) (MonoidAlgebra u.d.K Gate)) (q139 : Rep q137.stage
        (A * B) q138) => have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q132 (q137.run i)) (@Transfer.Prog.models_empty q137.stage) (Rep.reidx q133 q137) :); have q141 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ (fun i => q121 (q129.run (q137.run i))) q140 (Rep.reidx (Rep.reidx q122 q129) q137) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q43 _ u.h.move _ (fun i => q130
        (q137.run i)) q141 (Rep.reidx q131 q137) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 _ (A * B) _ q138 q142 q139 :); have q144 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q115 _ (fun i => q121 (q129.run (q137.run i)) × q132 (q137.run i)) (@Transfer.Prog.models_empty q137.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _ (@Transfer.Prog.models_empty q137.stage) (Rep.reidx (Rep.reidx q122 q129) q137)) (Rep.reidx q133 q137))) :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q115 _ (fun i => q121 (q129.run (q137.run i)) × q132 (q137.run i)) q144 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _
        (@Transfer.Prog.models_empty q137.stage) (Rep.reidx (Rep.reidx q122 q129) q137)) (Rep.reidx q133 q137))) :); have q146 := (@Transfer.tr_std q137.stage StationField (field u.d) :); have q149 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q147 _ q148 _ (fun i => field u.d) q145 q146 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q149 :); have q152 := (@Transfer.Prog.fits q137.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ =>
        Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 q151 (A * B)) (Params.mat (params u)) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q132 (q137.run i)⟩, q121 (q129.run (q137.run i))⟩, q130 (q137.run i)⟩, q138 i⟩) q143 q150 :); (Transfer.doneBase q137.stage _ q152 :) :); (Transfer.discharge _ _ q12 _ _ q136 q153 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q129.stage (Type 1) Type) q154 :) :); (Transfer.discharge _ _ q43 _ _ q128 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 (Type 1) Type) q157 :)
      have q164 := @HMatrix.mul._proof_1 q5 q5 q5 (MonoidAlgebra u.d.K Gate) MonoidAlgebra.ring.toSemiring u.d.idx A B
      let q171 := HMatrix q5 q5 (MonoidAlgebra u.d.K Gate)
      have q177 := @NF.instHMulElMatOfHFinite._proof_2 q148 q115 _ q115 q110 (send u A) (send u B)
      let q183 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q147 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q115) q115) q148) q115
      have q221 := fun (q185 : ShelfModel.Stage) => have q188 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Gate) (@Transfer.Prog.models_empty q185) (@Transfer.tr_std q185 Type Gate) :); have q219 := (fun
        (q186 : ShelfModel.Sample → Type) (q187 : Rep q185 q31 q186) => have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q186 (@Transfer.Prog.models_empty q185) q187 :); have q190 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ q186 q189 q187 :); have q191 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i =>
        q186 i ≃ q186 i) q188 q191 :); have q193 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q192 :); have q218 := (fun (q194 : Reidx q185) (q195 : (i : ShelfModel.Sample) → Gate → q186 (q194.run i) ≃ q186 (q194.run i))
        (q196 : Rep q194.stage q44 q195) => have q216 := (fun (q197 : ShelfModel.Sample → Type) (q198 : Rep q194.stage q5 q197) => have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q197
        (@Transfer.Prog.models_empty q194.stage) q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q197 q199 q198 :); have q201 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) _ _ q200 :); have q215 := (fun (q202 : Reidx q194.stage) (q203 : (i : ShelfModel.Sample) → Matrix (q197 (q202.run i)) (q197 (q202.run i)) (MonoidAlgebra u.d.K Gate)) (q204 : Rep q202.stage A q203) =>
        have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q197 (q202.run i)) (@Transfer.Prog.models_empty q202.stage) (Rep.reidx q198 q202) :); have q206 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q186 (q194.run (q202.run i))) q205 (Rep.reidx (Rep.reidx q187 q194) q202) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q43 _ u.h.move _ (fun i => q195 (q202.run i)) q206
        (Rep.reidx q196 q202) :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 _ A _ q203 q207 q204 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _
        (fun i => q186 (q194.run (q202.run i)) × q197 (q202.run i)) (@Transfer.Prog.models_empty q202.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q31 _ _ (@Transfer.Prog.models_empty q202.stage) (Rep.reidx (Rep.reidx q187 q194) q202)) (Rep.reidx q198 q202))) :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _ (fun i => q186 (q194.run
        (q202.run i)) × q197 (q202.run i)) q209 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _ (@Transfer.Prog.models_empty q202.stage)
        (Rep.reidx (Rep.reidx q187 q194) q202)) (Rep.reidx q198 q202))) :); have q211 := (@Transfer.tr_std q202.stage StationField (field u.d) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => StationField) q147 _ q148 _ (fun i =>
        field u.d) q210 q211 :); have q213 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q212 :); have q214 := (@Transfer.Prog.fits q202.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ =>
        Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 q151 A) (Params.mat (params u)) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q197 (q202.run i)⟩, q186 (q194.run (q202.run i))⟩, q195 (q202.run i)⟩, q203 i⟩) q208 q213 :); (Transfer.doneBase q202.stage _ q214 :) :); (Transfer.discharge _ _ q12 _ _ q201 q215 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q194.stage (Type 1) Type) q216 :) :); (Transfer.discharge _ _ q43 _ _ q193 q218 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185 (Type 1) Type) q219 :)
      let q223 := NF.mat q148 q115 q115
      let q224 := Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q115) q183 q110
      have q262 := fun (q226 : ShelfModel.Stage) => have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Gate) (@Transfer.Prog.models_empty q226) (@Transfer.tr_std q226 Type Gate) :); have q260 := (fun
        (q227 : ShelfModel.Sample → Type) (q228 : Rep q226 q31 q227) => have q230 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q227 (@Transfer.Prog.models_empty q226) q228 :); have q231 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ q227 q230 q228 :); have q232 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q231 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i =>
        q227 i ≃ q227 i) q229 q232 :); have q234 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q233 :); have q259 := (fun (q235 : Reidx q226) (q236 : (i : ShelfModel.Sample) → Gate → q227 (q235.run i) ≃ q227 (q235.run i))
        (q237 : Rep q235.stage q44 q236) => have q257 := (fun (q238 : ShelfModel.Sample → Type) (q239 : Rep q235.stage q5 q238) => have q240 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q238
        (@Transfer.Prog.models_empty q235.stage) q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q238 q240 q239 :); have q242 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) _ _ q241 :); have q256 := (fun (q243 : Reidx q235.stage) (q244 : (i : ShelfModel.Sample) → Matrix (q238 (q243.run i)) (q238 (q243.run i)) (MonoidAlgebra u.d.K Gate)) (q245 : Rep q243.stage B q244) =>
        have q246 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q238 (q243.run i)) (@Transfer.Prog.models_empty q243.stage) (Rep.reidx q239 q243) :); have q247 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q227 (q235.run (q243.run i))) q246 (Rep.reidx (Rep.reidx q228 q235) q243) :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q43 _ u.h.move _ (fun i => q236 (q243.run i)) q247
        (Rep.reidx q237 q243) :); have q249 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 _ B _ q244 q248 q245 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _
        (fun i => q227 (q235.run (q243.run i)) × q238 (q243.run i)) (@Transfer.Prog.models_empty q243.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q31 _ _ (@Transfer.Prog.models_empty q243.stage) (Rep.reidx (Rep.reidx q228 q235) q243)) (Rep.reidx q239 q243))) :); have q251 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _ (fun i => q227 (q235.run
        (q243.run i)) × q238 (q243.run i)) q250 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _ (@Transfer.Prog.models_empty q243.stage)
        (Rep.reidx (Rep.reidx q228 q235) q243)) (Rep.reidx q239 q243))) :); have q252 := (@Transfer.tr_std q243.stage StationField (field u.d) :); have q253 := (Transfer.Prog.models_push _ (fun ρ => StationField) q147 _ q148 _ (fun i =>
        field u.d) q251 q252 :); have q254 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q253 :); have q255 := (@Transfer.Prog.fits q243.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ =>
        Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 q151 B) (Params.mat (params u)) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q238 (q243.run i)⟩, q227 (q235.run (q243.run i))⟩, q236 (q243.run i)⟩, q244 i⟩) q249 q254 :); (Transfer.doneBase q243.stage _ q255 :) :); (Transfer.discharge _ _ q12 _ _ q242 q256 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q235.stage (Type 1) Type) q257 :) :); (Transfer.discharge _ _ q43 _ _ q234 q259 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q226 (Type 1) Type) q260 :)
      have q286 := fun (q1 : ShelfModel.Stage) => have q284 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q7 :); have q283 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run i)) (q2 (q9.run i)) (MonoidAlgebra u.d.K Gate)) (q11 : Rep q9.stage A q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q12 _ A _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : Gate), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q14 :); have q282 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q9.run (q16.run i))) (g : Gate), DFunLike.coe (q10
        (q16.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run i))) q18 (Rep.reidx (Rep.reidx q3 q9) q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) _ _ q19 :); have q281 := (fun (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run (q16.run (q21.run i)))) (q2 (q9.run (q16.run (q21.run i)))) (MonoidAlgebra u.d.K Gate))
        (q23 : Rep q21.stage B q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q16) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q12 _ B _ q22 q24 q23 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : Gate), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ t) _ _ q25 :); have q280 := (fun (q27 : Reidx q21.stage) (q28 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q9.run (q16.run (q21.run (q27.run i))))) (g : Gate), DFunLike.coe (q22
        (q27.run i) i_1 j).coeff g ≠ 0 → g ∈ t) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => Gate) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type Gate) :); have q278 := (fun
        (q29 : ShelfModel.Sample → Type) (q30 : Rep q27.stage q31 q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q29 (@Transfer.Prog.models_empty q27.stage) q30 :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ q29 q34 q30 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => q29 i ≃ q29 i) q33 q36 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q277 := (fun (q40 : Reidx q27.stage) (q41 : (i : ShelfModel.Sample) → Gate → q29 (q40.run i) ≃ q29 (q40.run i)) (q42 : Rep q40.stage q44 q41) =>
        have q97 := (fun (q45 : Hy Gate) (q46 : Reidx q40.stage) (q47 : ShelfModel.Sample → Gate) (q48 : Rep q46.stage q45 q47) =>
        have q95 : (∀ (q49 : Hy Gate) (q50 : Reidx q46.stage) (q51 : ShelfModel.Sample → Gate), Rep q50.stage (α := fun (i : ShelfModel.Sample) => Gate) q49 q51 → Transfer.Tr q50.stage (Transfer.Prog.readProp ((_ : Unit) × Gate) (fun
          (ρ : (_ : Unit) × Gate) => ρ.snd (β := fun (ρ : Unit) => Gate) ∈ s) (Transfer.Prog.push Unit (fun (ρ : Unit) => Gate) q32 Transfer.Prog.empty q45) → Transfer.Prog.readProp ((_ : Unit) × Gate) (fun (ρ : (_ : Unit) × Gate) => ρ.snd
          (β := fun (ρ : Unit) => Gate) ∈ t) (Transfer.Prog.push Unit (fun (ρ : Unit) => Gate) q32 Transfer.Prog.empty q49) → ieval q44 (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun
          (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => HMul.hMul (α := Gate) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun (ρ : (_ : PUnit.{1}) × Gate) => Gate) q32
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Gate) q32 Transfer.Prog.empty q45) q49) q32 (Transfer.doneClose (Transfer.charge (Transfer.charge ShelfModel.Stage.first q32 q49) q32 q45) (Transfer.Prog.Fits
          ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => HMul.hMul (α := Gate) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun
          (ρ : (_ : PUnit.{1}) × Gate) => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Gate) q32 Transfer.Prog.empty q45) q49) q32) fun (j : ShelfModel.Stage) => Transfer.dischargeFixed
          (Transfer.charge ShelfModel.Stage.first q32 q49) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => HMul.hMul
          (α := Gate) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun (ρ : (_ : PUnit.{1}) × Gate) => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Gate) q32 Transfer.Prog.empty q45) q49) q32) q32 q45 Gate
          (Transfer.tr_std Type Gate) fun (y : ShelfModel.Sample → Gate) (h : Rep j (α := fun (i : ShelfModel.Sample) => Gate) q45 y) => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
          ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => HMul.hMul (α := Gate) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun
          (ρ : (_ : PUnit.{1}) × Gate) => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Gate) q32 Transfer.Prog.empty q45) q49) q32) q32 q49 Gate (Transfer.tr_std Type Gate) fun (y_1 : ShelfModel.Sample → Gate)
          (h_1 : Rep j (α := fun (i : ShelfModel.Sample) => Gate) q49 y_1) => Transfer.doneBase j (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => Gate) (fun
          (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => HMul.hMul (α := Gate) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun (ρ : (_ : PUnit.{1}) × Gate) => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Gate) q32 Transfer.Prog.empty q45) q49) q32) (Transfer.Prog.fits (j := j) ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => Gate) (fun (ρ : (_ : (_ : PUnit.{1}) × Gate) × Gate) => HMul.hMul
          (α := Gate) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun (ρ : (_ : PUnit.{1}) × Gate) => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Gate) q32 Transfer.Prog.empty q45) q49) q32 (fun
          (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Gate) => Gate) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Gate) PUnit.unit (y i)) (y_1 i)) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Gate) (fun
          (ρ : (_ : PUnit.{1}) × Gate) => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Gate) q32 Transfer.Prog.empty q45) q49 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Gate) PUnit.unit
          (y i)) y_1 (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Gate) q32 Transfer.Prog.empty q45 (fun (i : ShelfModel.Sample) => PUnit.unit) y Transfer.Prog.models_empty h) h_1)
          (Transfer.tr_std Type Gate)))) = ieval q44 q45 * ieval q44 q49) fun (i : ShelfModel.Sample) => Membership.mem (α := Gate) s (Sigma.snd (β := fun (ρ : Unit) => Gate) (Sigma.mk (β := fun (ρ : Unit) => Gate) () (q47
          (q50.run i))) : Gate) → Membership.mem (α := Gate) t (Sigma.snd (β := fun (ρ : Unit) => Gate) (Sigma.mk (β := fun (ρ : Unit) => Gate) () (q51 i)) : Gate) → Eq (α := (Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
          (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
          (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
          (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () Gate) (q29 (q40.run (q46.run (q50.run i))) ≃ q29 (q40.run (q46.run (q50.run i))))) (q41 (q46.run (q50.run i)))) (q47
          (q50.run i) * q51 i)).1.1.2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
          Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun
          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
          (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () Gate) (q29 (q40.run (q46.run (q50.run i))) ≃ q29 (q40.run (q46.run (q50.run i))))) (q41 (q46.run
          (q50.run i)))) (q47 (q50.run i) * q51 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
          Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun
          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
          (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
          (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
          (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () Gate) (q29 (q40.run (q46.run (q50.run i))) ≃ q29
          (q40.run (q46.run (q50.run i))))) (q41 (q46.run (q50.run i)))) (q47 (q50.run i) * q51 i)).2) (Equiv.trans (β := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.fst (β := fun
          (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
          Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) =>
          Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) ≃ ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).snd (β := fun
          (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
          (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q29 (q40.run (q46.run (q50.run i))))) (q29 (q40.run (q46.run
          (q50.run i))))) (q29 (q40.run (q46.run (q50.run i))))) (q41 (q46.run (q50.run i)) (q51 i))) (q41 (q46.run (q50.run i)) (q47 (q50.run i)))).1.1.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst
          (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) ≃ ρ.fst (β := fun
          (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst
          (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst
          (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q29 (q40.run (q46.run (q50.run i))))) (q29 (q40.run (q46.run (q50.run i))))) (q29 (q40.run (q46.run (q50.run i))))) (q41 (q46.run
          (q50.run i)) (q51 i))) (q41 (q46.run (q50.run i)) (q47 (q50.run i)))).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
          (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.fst
          (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
          Type) ≃ ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
          (x : PUnit.{1}) => Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type)) (Sigma.mk
          (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) ≃ ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q29 (q40.run (q46.run (q50.run i))))) (q29 (q40.run (q46.run (q50.run i))))) (q29 (q40.run (q46.run (q50.run i))))) (q41 (q46.run
          (q50.run i)) (q51 i))) (q41 (q46.run (q50.run i)) (q47 (q50.run i)))).2)) := (fun (q49 : Hy Gate) (q50 : Reidx q46.stage) (q51 : ShelfModel.Sample → Gate) (q52 : Rep q50.stage q49 q51) => let q54 := (Transfer.Prog.push
        ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) q49 :); have q67 := (fun (q55 : ShelfModel.Stage) => have q65 := (fun (q56 : ShelfModel.Sample → Gate)
        (q57 : Rep q55 q45 q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Gate) q32 _ q45 _ q56 (@Transfer.Prog.models_empty q55) q57 :); have q63 := (fun (q58 : ShelfModel.Sample → Gate) (q59 : Rep q55 q49 q58) =>
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Gate) q32 _ q49 _ q58 q60 q59 :); have q62 := (Transfer.Prog.fits _ (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) _ q32 _ q61 (@Transfer.tr_std q55 Type Gate) :);
        (Transfer.doneBase q55 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type Gate) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type Gate) q65 :) :);
        have q68 := (Transfer.doneClose _ _ q67 :); let q69 := (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) q54 q32 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q32 _ (fun i => Gate) (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std q50.stage Type Gate) :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q40) q46) q50 :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q31 _ (fun i => q29 (q40.run (q46.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q29 (q40.run (q46.run
        (q50.run i)))) q72 q71 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q29 (q40.run (q46.run (q50.run i))) ≃ q29 (q40.run
        (q46.run (q50.run i)))) q70 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q32 q53) _ q44 _ (fun i => q41 (q46.run (q50.run i))) q75 (@Rep.reidx _ q43 _ _ _ (@Rep.reidx _ q43 _ _ q41 q42 q46) q50) :);
        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ q68 _ (@Transfer.Prog.models_push _ _ _ q32 _ q49 _ q51 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q32 _ q45 _ _ (@Transfer.Prog.models_empty q50.stage)
        (@Rep.reidx _ q32 _ q45 q47 q48 q50)) q52) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q32 _ q69 _ (fun i => q47 (q50.run i) * q51 i) q76 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q32 q53 q44 q69) _ q78 :); let q80 := (ieval q44 q49 :); have q81 := (@hetrans._proof_1 q31 q31 q31 q80 (ieval q44 q45) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q32 q53 q44 q49) _
        (@Transfer.Prog.models_push _ _ _ q32 _ q49 _ q51 q76 q52) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q29 (q40.run (q46.run (q50.run i)))) q73 q71 :);
        have q86 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q84 q85 q80 (fun i => ⟨⟨⟨PUnit.unit, q29 (q40.run (q46.run (q50.run i)))⟩, q29 (q40.run (q46.run
        (q50.run i)))⟩, q29 (q40.run (q46.run (q50.run i)))⟩) (fun i => q41 (q46.run (q50.run i)) (q51 i)) q83 q82 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q32 q53 q44 q45) _
        (@Transfer.Prog.models_push _ _ _ q32 _ q45 _ _ q76 (@Rep.reidx _ q32 _ q45 q47 q48 q50)) :); have q88 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ =>
        ρ.1.1.2 ≃ ρ.1.2) q84 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q84 q85 q80) (ieval q44 q45) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q40.run (q46.run (q50.run i)))⟩, q29 (q40.run
        (q46.run (q50.run i)))⟩, q29 (q40.run (q46.run (q50.run i)))⟩, q41 (q46.run (q50.run i)) (q51 i)⟩) (fun i => q41 (q46.run (q50.run i)) (q47 (q50.run i))) q86 q87 :); have q89 := (Transfer.tr_eq _ _ (ieval q44 q69)
        (ieval q44 q45 * q80) _ _ q79 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q88) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Gate) q32 _ q49 _ q51 (@Transfer.Prog.models_empty q50.stage) q52 :);
        have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ t) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Gate) q32 _ q45 _ (fun i => q47 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q48 q50) :);
        have q93 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ s) _ _ q92 :); (Transfer.tr_arrow _ _ _ _ q93 (Transfer.tr_arrow _ _ _ _ q91 q89) :) :); (Transfer.tr_all _ _ (fun h => Transfer.Prog.readProp ((_ : PUnit.{1}) × Gate)
        (fun ρ => ρ.2 ∈ s) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) → Transfer.Prog.readProp ((_ : PUnit.{1}) × Gate) (fun ρ => ρ.2 ∈ t) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate) q32 Transfer.Prog.empty h) → ieval q44 (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) h) q32 (Transfer.doneClose (Transfer.charge (Transfer.charge ShelfModel.Stage.first q32 h) q32 q45) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate)
        (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) h) q32) fun j => Transfer.dischargeFixed
        (Transfer.charge ShelfModel.Stage.first q32 h) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) h) q32) q32 q45 Gate (Transfer.tr_std Type Gate) fun y h_1 => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate) q32 Transfer.Prog.empty q45) h) q32) q32 h Gate (Transfer.tr_std Type Gate) fun y_1 h_2 => Transfer.doneBase j (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) h) q32) (Transfer.Prog.fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ =>
        ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) h) q32 (fun i => ⟨⟨PUnit.unit, y i⟩, y_1 i⟩) (Transfer.Prog.models_push
        ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty q45) h (fun i => ⟨PUnit.unit, y i⟩) y_1 (Transfer.Prog.models_push PUnit.{1} (fun ρ =>
        Gate) q32 Transfer.Prog.empty q45 (fun i => PUnit.unit) y Transfer.Prog.models_empty h_1) h_2) (Transfer.tr_std Type Gate)))) = ieval q44 q45 * ieval q44 h) (fun i h => q47 i ∈ s → h ∈ t → q41 (q46.run i) (q47 i * h) = Equiv.trans
        (q41 (q46.run i) h) (q41 (q46.run i) (q47 i))) (@Transfer.tr_std q46.stage Type Gate) q95 :) :); have q98 := (Transfer.tr_all _ _ (fun g => ∀ (h : Hy Gate), Transfer.Prog.readProp ((_ : PUnit.{1}) × Gate) (fun ρ => ρ.2 ∈ s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty g) → Transfer.Prog.readProp ((_ : PUnit.{1}) × Gate) (fun ρ => ρ.2 ∈ t) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty h) → ieval q44
        (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate) q32 Transfer.Prog.empty g) h) q32 (Transfer.doneClose (Transfer.charge (Transfer.charge ShelfModel.Stage.first q32 h) q32 g) (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty g) h) q32) fun j => Transfer.dischargeFixed (Transfer.charge ShelfModel.Stage.first q32 h)
        (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate) q32 Transfer.Prog.empty g) h) q32) q32 g Gate (Transfer.tr_std Type Gate) fun y h_1 => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ =>
        ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty g) h) q32) q32 h Gate (Transfer.tr_std Type Gate) fun y_1 h_2 => Transfer.doneBase j
        (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate) q32 Transfer.Prog.empty g) h) q32) (Transfer.Prog.fits ((_ : (_ : PUnit.{1}) × Gate) × Gate) (fun ρ => Gate) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty g) h) q32 (fun i => ⟨⟨PUnit.unit, y i⟩, y_1 i⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Gate) (fun ρ => Gate) q32 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate) q32 Transfer.Prog.empty g) h (fun i => ⟨PUnit.unit, y i⟩) y_1 (Transfer.Prog.models_push PUnit.{1} (fun ρ => Gate) q32 Transfer.Prog.empty g (fun i => PUnit.unit) y Transfer.Prog.models_empty h_1) h_2)
        (Transfer.tr_std Type Gate)))) = ieval q44 g * ieval q44 h) (fun i g => ∀ (h : Gate), g ∈ s → h ∈ t → q41 i (g * h) = Equiv.trans (q41 i h) (q41 i g)) (@Transfer.tr_std q40.stage Type Gate) q97 :); have q169 := (Rep.reidx
        (@Rep.reidx _ q12 _ A _ (@Rep.reidx _ q12 _ A _ (@Rep.reidx _ q12 _ A q10 q11 q16) q21) q27) q40 :); have q276 := (fun (q99 : Reidx q40.stage) (q100 : ∀ (i : ShelfModel.Sample) (g h : Gate), g ∈ s → h ∈ t → q41 (q99.run i)
        (g * h) = Equiv.trans (q41 (q99.run i) h) (q41 (q99.run i) g)) => have q101 := (Transfer.tr_fact (IsHFinite q31) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q30 q40) q99))) :); have q275 := (fun (q102 : Reidx q99.stage) (q103 : ∀ (i : ShelfModel.Sample), Finite (q29 (q40.run (q99.run (q102.run i))))) =>
        have q104 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q21) q27) q40) q99) q102 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run i)))))))) (@Transfer.Prog.models_empty q102.stage) q104 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q105 :);
        have q111 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q40) q99) q102 :); have q173 := (Rep.reidx (@Rep.reidx _ q12 _ B _ (@Rep.reidx _ q12 _ B _ (@Rep.reidx _ q12 _ B q22 q23 q27) q40) q99) q102 :); have q273 := (fun
        (q107 : Reidx q102.stage) (q108 : (i : ShelfModel.Sample) → Fintype (q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run i)))))))))) (q109 : Rep q107.stage (I := FintObj q5) (α := fun
        (i : ShelfModel.Sample) => Fintype (q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run i)))))))))) idxFin q108) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q29 (q40.run
        (q99.run (q102.run (q107.run i))))) (@Transfer.Prog.models_empty q107.stage) (Rep.reidx q111 q107) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run (q21.run (q27.run (q40.run
        (q99.run (q102.run (q107.run i))))))))) q112 (@Rep.reidx _ q4 _ _ _ q104 q107) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q113 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _
        (fun i => q29 (q40.run (q99.run (q102.run (q107.run i)))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run i))))))))) (@Transfer.Prog.models_empty q107.stage) q114 :);
        have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q116 :); have q170 := (Rep.reidx (Rep.reidx (Rep.reidx q169 q99) q102) q107 :); have q271 := (fun (q118 : Reidx q107.stage)
        (q119 : ∀ (i : ShelfModel.Sample), Finite (q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i))))))))))) =>
        have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))) (@Transfer.Prog.models_empty q118.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q104 q107) q118) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q29 (q40.run (q99.run (q102.run (q107.run (q118.run i)))))) q160 (Rep.reidx
        (Rep.reidx q111 q107) q118) :); have q162 := (Rep.reidx (@Rep.reidx _ q43 _ _ _ (@Rep.reidx _ q43 _ _ _ (@Rep.reidx _ q43 _ _ q41 q42 q99) q102) q107) q118 :); have q163 := (Transfer.Prog.models_push _ (fun ρ =>
        Gate → ρ.2 ≃ ρ.2) q43 _ u.h.move _ (fun i => q41 (q99.run (q102.run (q107.run (q118.run i))))) q161 q162 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run (q21.run (q27.run
        (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))) (@Transfer.Prog.models_empty q118.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q104 q107) q118) :); have q166 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))) q165 (Rep.reidx (@Rep.reidx _ q4 _ _ _ q104 q107) q118) :); have q167 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))) q166 (Rep.reidx (@Rep.reidx _ q4 _ _ _ q104 q107) q118) :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q5) _ idxFin _ (fun i => q108 (q118.run i)) q167 (@Rep.reidx _ _ _ _ q108 q109 q118) :); have q172 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q171 _ A _ (fun i => q10 (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i))))))))) q168 (Rep.reidx q170 q118) :);
        have q174 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q171 _ B _ (fun i => q22 (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i))))))) q172 (Rep.reidx
        (Rep.reidx q173 q107) q118) :); have q175 := (@Transfer.Prog.models_push q118.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 q151 (A * B)
        (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, q29 (q40.run (q99.run (q102.run (q107.run (q118.run i)))))⟩, q41 (q99.run (q102.run (q107.run
        (q118.run i))))⟩) (fun i => q10 (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))) * q22 (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i))))))) q163
        (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q174) :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q159) _ q175 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _ (fun i => q29 (q40.run
        (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))) (@Transfer.Prog.models_empty q118.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _ (@Transfer.Prog.models_empty q118.stage) (Rep.reidx (Rep.reidx q111 q107) q118)) (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ q104 q107) q118))) :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _ (fun i => q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run
        (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))) q178 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _
        (@Transfer.Prog.models_empty q118.stage) (Rep.reidx (Rep.reidx q111 q107) q118)) (Rep.reidx (@Rep.reidx _ q4 _ _ _ q104 q107) q118))) :); have q180 := (@Transfer.tr_std q118.stage StationField (field u.d) :);
        have q181 := (Transfer.Prog.models_push _ (fun ρ => StationField) q147 _ q148 _ (fun i => field u.d) q179 q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q115 _ (fun i => q29 (q40.run (q99.run (q102.run
        (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))) q181 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q31 _ _ (@Transfer.Prog.models_empty q118.stage) (Rep.reidx (Rep.reidx q111 q107) q118)) (Rep.reidx (@Rep.reidx _ q4 _ _ _ q104 q107) q118))) :);
        have q184 := (@Transfer.Prog.models_assumeProof q118.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ q183 q110 (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q40.run (q99.run (q102.run
        (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run
        (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, field u.d⟩, q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run
        (q118.run i)))))))))⟩) q119 q182 :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q221) _ (@Transfer.Prog.models_push _ _ _ q12 q151 A _ _ q163 (Rep.reidx q170 q118)) :);
        have q225 := (@Transfer.Prog.models_push q118.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q223 q224 (send u A) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, q29 (q40.run (q99.run (q102.run (q107.run
        (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, field u.d⟩, q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run
        (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, q119 i⟩) (fun i => Represent.send (q41 (q99.run (q102.run (q107.run (q118.run i))))) (q10 (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run
        (q118.run i)))))))))) q184 q222 :); have q263 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q262) _ (@Transfer.Prog.models_push _ _ _ q12 q151 B _ _ q163 (Rep.reidx (Rep.reidx q173 q107) q118)) :);
        have q264 := (@Transfer.Prog.models_push q118.stage ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q223 (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun
        (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q223 q224 (send u A)) (send u B) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q29 (q40.run (q99.run
        (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run
        (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩, field u.d⟩, q29 (q40.run (q99.run (q102.run (q107.run (q118.run i))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run
        (q118.run i)))))))))⟩, q119 i⟩, Represent.send (q41 (q99.run (q102.run (q107.run (q118.run i))))) (q10 (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))))⟩) (fun i => Represent.send (q41 (q99.run
        (q102.run (q107.run (q118.run i))))) (q22 (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run i)))))))) q225 q263 :); have q265 := (Transfer.tr_eq _ _ (send u (A * B)) _ _ _ q176
        (Transfer.Prog.rep_read _ _ _ _ _ q177 _ q264) :); have q269 : (∀ (q266 : ShelfModel.Sample), @Eq (Matrix (q29 (q40.run (q99.run (q102.run (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run
                                                             (q102.run (q107.run (q118.run q266)))))))))) (q29 (q40.run (q99.run (q102.run (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run
                                                             (q107.run (q118.run q266)))))))))) (field u.d).K) (Represent.send (q41 (q99.run (q102.run (q107.run (q118.run q266))))) (q10 (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run
                                                             (q107.run (q118.run q266)))))))) * q22 (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run q266)))))))) (@HMul.hMul (Matrix (q29 (q40.run (q99.run (q102.run (q107.run
                                                             (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run q266)))))))))) (q29 (q40.run (q99.run (q102.run (q107.run
                                                             (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run q266)))))))))) (field u.d).K) (Matrix (q29 (q40.run (q99.run (q102.run
                                                             (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run q266)))))))))) (q29 (q40.run (q99.run (q102.run (q107.run
                                                             (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run q266)))))))))) (field u.d).K) (Matrix (q29 (q40.run (q99.run (q102.run
                                                             (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run q266)))))))))) (q29 (q40.run (q99.run (q102.run (q107.run
                                                             (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run (q118.run q266)))))))))) (field u.d).K)
                                                             (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q29 (q40.run (q99.run (q102.run (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run
                                                             (q107.run (q118.run q266)))))))))) (q29 (q40.run (q99.run (q102.run (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run
                                                             (q118.run q266)))))))))) (q29 (q40.run (q99.run (q102.run (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run (q102.run (q107.run
                                                             (q118.run q266)))))))))) ((field u.d).K) (Fintype.ofFinite (q29 (q40.run (q99.run (q102.run (q107.run (q118.run q266))))) × q2 (q9.run (q16.run (q21.run (q27.run (q40.run (q99.run
                                                             (q102.run (q107.run (q118.run q266))))))))))) _ _) (Represent.send (q41 (q99.run (q102.run (q107.run (q118.run q266))))) (q10 (q16.run (q21.run (q27.run (q40.run (q99.run
                                                             (q102.run (q107.run (q118.run q266)))))))))) (Represent.send (q41 (q99.run (q102.run (q107.run (q118.run q266))))) (q22 (q27.run (q40.run (q99.run (q102.run (q107.run
                                                             (q118.run q266)))))))))) := (fun (q266 : ShelfModel.Sample) => let q267 := (q40.run (q99.run (q102.run (q107.run (q118.run q266)))) :); (q0 _ (q17 (q21.run (q27.run q267)))
        (q28 q267) _ _ (q100 (q102.run (q107.run (q118.run q266)))) (q103 (q107.run (q118.run q266))) (q108 (q118.run q266)) (q119 q266) :) :); (Transfer.doneBase q118.stage _ (Transfer.finish _ _ q265 q269) :) :);
        (Transfer.dischargeProof _ _ _ (id q110) _ (Transfer.tr_fact (IsHFinite q115) _ q117) q271 :) :); (Transfer.discharge _ _ (FintObj q5) _ _ q106 q273 :) :); (Transfer.dischargeProof _ _ _ f _ q101 q275 :) :);
        (Transfer.dischargeProof _ _ _ mul _ q98 q276 :) :); (Transfer.discharge _ _ q43 _ _ q39 q277 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage (Type 1) Type) q278 :) :);
        (Transfer.dischargeProof _ _ _ b _ q26 q280 :) :); (Transfer.discharge _ _ q12 _ _ q20 q281 :) :); (Transfer.dischargeProof _ _ _ a _ q15 q282 :) :); (Transfer.discharge _ _ q12 _ _ q8 q283 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q284 :)
      exact Transfer.doneClose _ _ q286); clear A B a b mul f; intro capture A a B b capture capture mul f capture capture)
  refine send_mul_aux _ _ _ ?_
  exact fun i j k g hg h hh => mul g h (a _ _ _ (Finsupp.mem_support_iff.mp hg))
    (b _ _ _ (Finsupp.mem_support_iff.mp hh))

theorem send_ok {A : u.d.R} (h : A.Integral) : u.params.OK (u.send A) := by
  (suffices q0 : ∀ (capture : Type), ∀ {x5 : Matrix capture capture (MonoidAlgebra u.d.K Gate)}, (∀ (i j : capture) (g : Gate), IsIntegral ℤ (DFunLike.coe (x5 i j).coeff g)) → ∀ (x7 : Type), ∀ (x8 : Gate → x7 ≃ x7), @Integral
     ((field u.d).K) (x7 × capture) (x7 × capture) ((field u.d).field) (Represent.send x8 x5) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.d.S
      let q12 := opObj q5 u.d.K Gate
      let q29 := Arr (fixed Gate) (HPerm u.h.I)
      let q31 := (params u).k
      let q36 := (params u).L
      have q75 := fun (q39 : ShelfModel.Stage) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q39) (@Transfer.tr_std q39 Type Gate) :); have q73 := (fun
        (q40 : ShelfModel.Sample → Type) (q41 : Rep q39 u.h.I q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q40 (@Transfer.Prog.models_empty q39) q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q40 q43 q41 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q40 i ≃ q40 i) q42 q45 :);
        have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q72 := (fun (q48 : Reidx q39) (q49 : (i : ShelfModel.Sample) → Gate → q40 (q48.run i) ≃ q40 (q48.run i)) (q50 : Rep q48.stage u.h.move q49) =>
        have q70 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q48.stage q5 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q51 (@Transfer.Prog.models_empty q48.stage) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q51 q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q54 :); have q69 := (fun (q56 : Reidx q48.stage)
        (q57 : (i : ShelfModel.Sample) → Matrix (q51 (q56.run i)) (q51 (q56.run i)) (MonoidAlgebra u.d.K Gate)) (q58 : Rep q56.stage A q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q51 (q56.run i))
        (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q52 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q40 (q48.run (q56.run i))) q59 (Rep.reidx (Rep.reidx q41 q48) q56) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q29 _ u.h.move _ (fun i => q49 (q56.run i)) q60 (Rep.reidx q50 q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q12 _ A _ q57 q61 q58 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q40 (q48.run (q56.run i)) × q51 (q56.run i)) (@Transfer.Prog.models_empty q56.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q41 q48) q56))
        (Rep.reidx q52 q56))) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q40 (q48.run (q56.run i)) × q51 (q56.run i)) q63 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q41 q48) q56)) (Rep.reidx q52 q56))) :);
        have q65 := (@Transfer.tr_std q56.stage StationField (field u.d) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q31 _ (fun i => field u.d) q64 q65 :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q66 :); have q68 := (@Transfer.Prog.fits q56.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2))
        (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) u.h.I) u.h.move) A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q51 (q56.run i)⟩, q40 (q48.run (q56.run i))⟩, q49 (q56.run i)⟩, q57 i⟩) q62 q67 :);
        (Transfer.doneBase q56.stage _ q68 :) :); (Transfer.discharge _ _ q12 _ _ q55 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48.stage (Type 1) Type) q70 :) :); (Transfer.discharge _ _ q29 _ _ q47 q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 1) Type) q73 :)
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q7 :); have q91 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run i)) (q2 (q9.run i)) (MonoidAlgebra u.d.K Gate)) (q11 : Rep q9.stage A q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q12 _ A _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : Gate), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q14 :); have q90 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q9.run (q16.run i))) (g : Gate), IsIntegral ℤ (DFunLike.coe
        (q10 (q16.run i) i_1 j).coeff g)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type Gate) :); have q88 := (fun
        (q18 : ShelfModel.Sample → Type) (q19 : Rep q16.stage u.h.I q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q18 (@Transfer.Prog.models_empty q16.stage) q19 :); have q22 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ q18 q21 q19 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i =>
        q18 i ≃ q18 i) q20 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q87 := (fun (q26 : Reidx q16.stage) (q27 : (i : ShelfModel.Sample) → Gate → q18 (q26.run i) ≃ q18 (q26.run i))
        (q28 : Rep q26.stage u.h.move q27) => have q30 := (@Transfer.tr_std q26.stage StationField (field u.d) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q31 _ (fun i => field u.d)
        (@Transfer.Prog.models_empty q26.stage) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q18 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q19 q26) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q16.run (q26.run i)))) q33 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q26) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q18 (q26.run i) × q2 (q9.run (q16.run (q26.run i)))) q32 q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q36 _ (fun i => q18 (q26.run i) × q2 (q9.run (q16.run (q26.run i)))) q37 q35 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q2 (q9.run (q16.run (q26.run i))))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q26) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q18 (q26.run i)) q76 (Rep.reidx q19 q26) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q29 _ u.h.move _ q27 q77 q28 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 _ A _ (fun i => q10
        (q16.run (q26.run i))) q78 (Rep.reidx (@Rep.reidx _ q12 _ A q10 q11 q16) q26) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q79 :); have q81 := (@Transfer.Prog.models_push q26.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q31 q36 q36) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q31) q36) q36) (send u A) (fun i => ⟨⟨⟨PUnit.unit, field u.d⟩, q18 (q26.run i) × q2
        (q9.run (q16.run (q26.run i)))⟩, q18 (q26.run i) × q2 (q9.run (q16.run (q26.run i)))⟩) (fun i => Represent.send (q27 i) (q10 (q16.run (q26.run i)))) q38 q80 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q81 :); have q85 := (fun (q83 : ShelfModel.Sample) => q0 _ (q17 (q26.run q83)) (q18 (q26.run q83)) (q27 q83) :); have q86 := (Transfer.finish (Params.OK (params u) (send u A)) _ q82 q85 :);
        (Transfer.doneBase q26.stage _ q86 :) :); (Transfer.discharge _ _ q29 _ _ q25 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q88 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q90 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :)
      exact Transfer.doneClose _ _ q94); clear A h; intro capture A h capture capture); exact Represent.send_ok _ _ h

def At {p : Nat.Primes} (v : FinEmb u.d.K p) (M : u.params.mat) :=
  Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) (fun ρ =>
    ∀ (i j : (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)), ‖DFunLike.coe v ((delta% ρ.2) i j)‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2))
    ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) (Params.mat (params u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) M)

theorem send_at {A : u.d.R} {p : Nat.Primes} {v : FinEmb u.d.K p} (h : A.IntegralAt v) :
    u.At v (u.send A) := by
  (suffices q0 : ∀ (capture : Type) {A : Matrix capture capture (MonoidAlgebra u.d.K Gate)}, (∀ (i j : capture) (g : Gate), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ 1) → ∀ (capture_1 : Type)
     (capture_2 : Gate → capture_1 ≃ capture_1) (i j : capture_1 × capture), ‖DFunLike.coe v (Represent.send capture_2 A i j)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.d.S
      let q12 := opObj q5 u.d.K Gate
      have q15 := primeFact p
      have q16 := FinEmb._proof_1 p
      have q17 := FinEmb._proof_2 p
      have q18 := FinEmb._proof_3 p
      let q33 := Arr (fixed Gate) (HPerm u.h.I)
      have q70 := fun (q34 : ShelfModel.Stage) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q34) (@Transfer.tr_std q34 Type Gate) :); have q68 := (fun
        (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 u.h.I q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q35 q38 q36 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q35 i ≃ q35 i) q37 q40 :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q67 := (fun (q43 : Reidx q34) (q44 : (i : ShelfModel.Sample) → Gate → q35 (q43.run i) ≃ q35 (q43.run i)) (q45 : Rep q43.stage u.h.move q44) =>
        have q65 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q43.stage q5 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q46 (@Transfer.Prog.models_empty q43.stage) q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q46 q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q49 :); have q64 := (fun (q51 : Reidx q43.stage)
        (q52 : (i : ShelfModel.Sample) → Matrix (q46 (q51.run i)) (q46 (q51.run i)) (MonoidAlgebra u.d.K Gate)) (q53 : Rep q51.stage A q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q46 (q51.run i))
        (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q47 q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q35 (q43.run (q51.run i))) q54 (Rep.reidx (Rep.reidx q36 q43) q51) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q33 _ u.h.move _ (fun i => q44 (q51.run i)) q55 (Rep.reidx q45 q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q12 _ A _ q52 q56 q53 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((params u).L) _ (fun i => q35 (q43.run (q51.run i)) × q46 (q51.run i)) (@Transfer.Prog.models_empty q51.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q36 q43) q51))
        (Rep.reidx q47 q51))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((params u).L) _ (fun i => q35 (q43.run (q51.run i)) × q46 (q51.run i)) q58 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q36 q43) q51)) (Rep.reidx q47 q51))) :);
        have q60 := (@Transfer.tr_std q51.stage StationField (field u.d) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q59 q60 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q61 :); have q63 := (@Transfer.Prog.fits q51.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2))
        (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q33 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) u.h.I) u.h.move) A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q46 (q51.run i)⟩, q35 (q43.run (q51.run i))⟩, q44 (q51.run i)⟩, q52 i⟩) q57 q62 :);
        (Transfer.doneBase q51.stage _ q63 :) :); (Transfer.discharge _ _ q12 _ _ q50 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43.stage (Type 1) Type) q65 :) :); (Transfer.discharge _ _ q33 _ _ q42 q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q68 :)
      have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q7 :); have q88 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run i)) (q2 (q9.run i)) (MonoidAlgebra u.d.K Gate)) (q11 : Rep q9.stage A q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q12 _ A _ q10 q13 q11 :); have q19 := (@Transfer.Prog.tr_readProp q9.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) A) (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q10 i⟩) q14 :); have q87 := (fun (q20 : Reidx q9.stage)
        (q21 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q9.run (q20.run i))) (g : Gate), ‖DFunLike.coe v (DFunLike.coe (q10 (q20.run i) i_1 j).coeff g)‖ ≤ 1) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _
        (fun i => Gate) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type Gate) :); have q85 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q20.stage u.h.I q22) => have q25 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ q22 (@Transfer.Prog.models_empty q20.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q22 q25 q23 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q22 i ≃ q22 i) q24 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :);
        have q84 := (fun (q30 : Reidx q20.stage) (q31 : (i : ShelfModel.Sample) → Gate → q22 (q30.run i) ≃ q22 (q30.run i)) (q32 : Rep q30.stage u.h.move q31) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q2 (q9.run (q20.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q20) q30) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q22
        (q30.run i)) q71 (Rep.reidx q23 q30) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q33 _ u.h.move _ q31 q72 q32 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q12 _ A _ (fun i => q10 (q20.run (q30.run i))) q73 (@Rep.reidx _ q12 _ A _ (@Rep.reidx _ q12 _ A q10 q11 q20) q30) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q74 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q22 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q23 q30) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q2 (q9.run (q20.run (q30.run i)))) q76 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q20) q30) :); have q78 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix (ρ.1.2 × ρ.2)
        (ρ.1.2 × ρ.2) (field u.d).K) (Params.mat (params u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) q5) (send u A) (fun i =>
        ⟨⟨PUnit.unit, q22 (q30.run i)⟩, q2 (q9.run (q20.run (q30.run i)))⟩) (fun i => Represent.send (q31 i) (q10 (q20.run (q30.run i)))) q77 q75 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2 × ρ.1.2), ‖DFunLike.coe v (ρ.2 i j)‖ ≤ 1) _ _ q78 :); have q82 := (fun (q80 : ShelfModel.Sample) => q0 _ (q21 (q30.run q80)) (q22 (q30.run q80)) (q31 q80) :); (Transfer.doneBase q30.stage _ (Transfer.finish (At u v
        (send u A)) _ q79 q82) :) :); (Transfer.discharge _ _ q33 _ _ q29 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage (Type 1) Type) q85 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q87 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :)
      exact Transfer.doneClose _ _ q91); clear A h; intro capture A h capture capture); exact Represent.send_local _ _ _ h

theorem std_fin (p : Nat.Primes) (v : u.params.k.fin (std p)) :
    ∃ w : FinEmb u.d.K p, v = fin u.d p w := by
  let x : Hy (FinEmb u.d.K p) := @Transfer.Prog.read (@Sigma (PUnit.{1}) (fun (ρ : PUnit.{1}) => @FinEmb ((field u.d).K) ((field u.d).field) p)) (fun (ρ : @Sigma (PUnit.{1}) (fun (ρ : PUnit.{1}) => @FinEmb ((field u.d).K)
    ((field u.d).field) p)) => @FinEmb ((field u.d).K) ((field u.d).field) p) (fun ρ => (delta% ρ.2)) (@Transfer.Prog.push (PUnit.{1}) (fun (ρ : PUnit.{1}) => @FinEmb ((field u.d).K) ((field u.d).field) p) (NF.fin (params u).k
    (std p)) Transfer.Prog.empty v) (fixed (FinEmb u.d.K p)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q11 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) (@Transfer.Prog.models_empty q1)
                                        (@Transfer.tr_std q1 StationField (field u.d)) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q2 (@Transfer.tr_std q1 Nat.Primes p) :);
                                        have q4 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q3 :); have q9 := (fun (q5 : ShelfModel.Sample → FinEmb (field u.d).K p) (q6 : Rep q1 v q5) =>
                                        have q7 := (Transfer.Prog.models_push _ (fun ρ => FinEmb (field u.d).K p) (NF.fin (params u).k (std p)) _ v _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ =>
                                        FinEmb (field u.d).K p) (fun ρ => ρ.2) _ (fixed (FinEmb u.d.K p)) _ q7 (@Transfer.tr_std q1 Type (FinEmb u.d.K p)) :); (Transfer.doneBase q1 _ q8 :) :);
                                        (Transfer.dischargeFixed _ _ (NF.fin (params u).k (std p)) _ _ q4 q9 :)
                                      exact Transfer.doneClose _ _ q11))
  obtain ⟨w,e⟩ := standard_of_mem Set.finite_univ (x := x) (by (suffices q0 : ∀ (x5 : @FinEmb ((field u.d).K) ((field u.d).field) p), @Membership.mem (FinEmb u.d.K p) (Set (FinEmb u.d.K p)) _ Set.univ x5 from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q17 := fun (q7 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d)
                                                                     (@Transfer.Prog.models_empty q7) (@Transfer.tr_std q7 StationField (field u.d)) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _
                                                                     (std p) _ (fun i => p) q8 (@Transfer.tr_std q7 Nat.Primes p) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q9 :); have q15 := (fun
                                                                     (q11 : ShelfModel.Sample → FinEmb (field u.d).K p) (q12 : Rep q7 v q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => FinEmb (field u.d).K p) (NF.fin (params u).k
                                                                     (std p)) _ v _ q11 (@Transfer.Prog.models_empty q7) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => FinEmb (field u.d).K p) (fun ρ => ρ.2) _ (fixed
                                                                     (FinEmb u.d.K p)) _ q13 (@Transfer.tr_std q7 Type (FinEmb u.d.K p)) :); (Transfer.doneBase q7 _ q14 :) :);
                                                                     (Transfer.dischargeFixed _ _ (NF.fin (params u).k (std p)) _ _ q10 q15 :)
                                                                   have q25 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d)
                                                                     (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field u.d)) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _
                                                                     (std p) _ (fun i => p) q2 (@Transfer.tr_std q1 Nat.Primes p) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q3 :); have q23 := (fun
                                                                     (q5 : ShelfModel.Sample → FinEmb (field u.d).K p) (q6 : Rep q1 v q5) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _
                                                                     (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ v _ q5 (@Transfer.Prog.models_empty q1) q6) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => FinEmb u.d.K p) (fixed
                                                                     (FinEmb u.d.K p)) _ x _ (fun i => q5 i) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ Set.univ) _ _ q19 :);
                                                                     have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q5 q21)) :); (Transfer.doneBase q1 _ q22 :) :);
                                                                     (Transfer.dischargeFixed _ _ (NF.fin (params u).k (std p)) _ _ q4 q23 :)
                                                                   exact Transfer.doneClose _ _ q25); clear v x; intro v); trivial)
  refine ⟨w, ?_⟩
  dsimp [x] at e; (suffices q0 : ∀ (x7 : @FinEmb ((field u.d).K) ((field u.d).field) p), (@Eq (FinEmb u.d.K p) x7 w) → x7 = w from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q17 := fun (q7 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) (@Transfer.Prog.models_empty q7)
                        (@Transfer.tr_std q7 StationField (field u.d)) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q8 (@Transfer.tr_std q7 Nat.Primes p) :);
                        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q9 :); have q15 := (fun (q11 : ShelfModel.Sample → FinEmb (field u.d).K p) (q12 : Rep q7 v q11) => have q13 := (Transfer.Prog.models_push _
                        (fun ρ => FinEmb (field u.d).K p) (NF.fin (params u).k (std p)) _ v _ q11 (@Transfer.Prog.models_empty q7) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => FinEmb (field u.d).K p) (fun ρ => ρ.2) _ (fixed
                        (FinEmb u.d.K p)) _ q13 (@Transfer.tr_std q7 Type (FinEmb u.d.K p)) :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ (NF.fin (params u).k (std p)) _ _ q10 q15 :)
                      have q30 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) (@Transfer.Prog.models_empty q1)
                        (@Transfer.tr_std q1 StationField (field u.d)) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q2 (@Transfer.tr_std q1 Nat.Primes p) :);
                        have q4 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q3 :); have q28 := (fun (q5 : ShelfModel.Sample → FinEmb (field u.d).K p) (q6 : Rep q1 v q5) => have q18 := (Transfer.Prog.models_push _
                        (fun ρ => FinEmb u.d.K p) (NF.fin (nf u.d) (std p)) _ v _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q18 :);
                        have q20 := (Transfer.tr_eq _ _ _ _ _ _ q19 (@Transfer.tr_std q1 (FinEmb u.d.K p) w) :); have q27 := (fun (q21 : Reidx q1) (q22 : ∀ (i : ShelfModel.Sample), q5 (q21.run i) = w) =>
                        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (fin._proof_1 u.d p w) _ (@Transfer.Prog.models_empty q21.stage) :); have q24 := (Transfer.tr_eq _ _ _ (fin u.d p w) _ _ (@Rep.reidx q1 _ _ v q5 q6 q21) q23 :);
                        have q26 := (Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0 _ (q22 q25)) :); (Transfer.doneBase q21.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ e _ q20 q27 :) :);
                        (Transfer.dischargeFixed _ _ (NF.fin (params u).k (std p)) _ _ q4 q28 :)
                      exact Transfer.doneClose _ _ q30); clear v x e; intro v e); exact e

theorem send_integralAt {A : u.d.R} {p : Nat.Primes}
    (h : ∀ v : FinEmb u.d.K p, A.IntegralAt v) :
    NF.IntegralAt u.params.k (std p) (u.send A) := by
  have k : ∀ v : u.params.k.fin (std p), (Transfer.Prog.readProp ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × (Gate → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) × Matrix
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra u.d.K Gate)) (fun ρ =>
    ∀ (i j : (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)), ‖DFunLike.coe (delta% (delta% (delta% ρ.1).1).2) (Represent.send (delta% (delta% ρ.1).2) (delta% ρ.2) i j)‖ ≤ 1)
    (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × (Gate → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra u.d.K Gate)) (opObj u.d.S u.d.K Gate) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) (fun ρ =>
    Gate → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (Arr (fixed Gate) (HPerm (delta% u.h.1))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FinEmb (field u.d).K p) (NF.fin (params u).k
    (std p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) v)
    (delta% u.h.5)) A)) := by
    intro v
    obtain ⟨w,rfl⟩ := u.std_fin p v
    have a := u.send_at (h w)
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gate → capture ≃ capture) {A : Matrix capture_1 capture_1 (MonoidAlgebra u.d.K Gate)}, (∀ (i j : capture × capture_1), ‖DFunLike.coe w
       (Represent.send capture_2 A i j)‖ ≤ 1) → ∀ (i j : capture × capture_1), ‖DFunLike.coe w (Represent.send capture_2 A i j)‖ ≤ 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q16 := Arr (fixed Gate) (HPerm u.h.I)
        let q23 := opObj u.d.S u.d.K Gate
        have q62 := fun (q26 : ShelfModel.Stage) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q26) (@Transfer.tr_std q26 Type Gate) :); have q60 := (fun
          (q27 : ShelfModel.Sample → Type) (q28 : Rep q26 u.h.I q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ u.h.I _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q27 i ≃ q27 i) q29 q32 :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q59 := (fun (q35 : Reidx q26) (q36 : (i : ShelfModel.Sample) → Gate → q27 (q35.run i) ≃ q27 (q35.run i)) (q37 : Rep q35.stage u.h.move q36) =>
          have q57 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q35.stage u.d.S q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q38 (@Transfer.Prog.models_empty q35.stage) q39 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q41 :); have q56 := (fun
          (q43 : Reidx q35.stage) (q44 : (i : ShelfModel.Sample) → Matrix (q38 (q43.run i)) (q38 (q43.run i)) (MonoidAlgebra u.d.K Gate)) (q45 : Rep q43.stage A q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
          (fun i => q38 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q39 q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q27 (q35.run (q43.run i))) q46 (Rep.reidx
          (Rep.reidx q28 q35) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q16 _ u.h.move _ (fun i => q36 (q43.run i)) q47 (Rep.reidx q37 q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 _ A _ q44 q48 q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((params u).L) _ (fun i => q27 (q35.run (q43.run i)) × q38 (q43.run i))
          (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (Rep.reidx
          (Rep.reidx q28 q35) q43)) (Rep.reidx q39 q43))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((params u).L) _ (fun i => q27 (q35.run (q43.run i)) × q38 (q43.run i)) q50 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q28 q35) q43)) (Rep.reidx q39 q43))) :);
          have q52 := (@Transfer.tr_std q43.stage StationField (field u.d) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q51 q52 :);
          have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q53 :); have q55 := (@Transfer.Prog.fits q43.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2
          (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2))
          (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.d.S) u.h.I) u.h.move) A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q38 (q43.run i)⟩, q27 (q35.run (q43.run i))⟩, q36 (q43.run i)⟩, q44 i⟩) q49 q54 :);
          (Transfer.doneBase q43.stage _ q55 :) :); (Transfer.discharge _ _ q23 _ _ q42 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage (Type 1) Type) q57 :) :); (Transfer.discharge _ _ q16 _ _ q34 q59 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q60 :)
        have q69 := primeFact p
        have q70 := FinEmb._proof_1 p
        have q71 := FinEmb._proof_2 p
        have q72 := FinEmb._proof_3 p
        have q93 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q91 := (fun
          (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ u.h.I _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q7 q10 :);
          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q89 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q88 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Gate → q2
          (q13.run i) ≃ q2 (q13.run i)) (q15 : Rep q13.stage u.h.move q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q13.run i)) q17 (Rep.reidx q6 q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
          (MonoidAlgebra u.d.K Gate)) _ _ q18 :); have q87 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q5 (q13.run (q20.run i))) (q5 (q13.run (q20.run i))) (MonoidAlgebra u.d.K Gate))
          (q22 : Rep q20.stage A q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q13) q20) :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q13.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q6 q13) q20) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i =>
          q5 (q13.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q6 q13) q20) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run (q20.run i))) q63 (Rep.reidx
          (Rep.reidx q3 q13) q20) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q16 _ u.h.move _ (fun i => q14 (q20.run i)) q64 (Rep.reidx q15 q20) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 _ A _ q21 q65 q22 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q66 :); have q68 := (@Transfer.Prog.models_push q20.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) (Params.mat (params u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty u.h.I) u.d.S) (send u A) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q20.run i))⟩, q5 (q13.run (q20.run i))⟩) (fun i => Represent.send (q14 (q20.run i)) (q21 i)) q25 q67 :);
          have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2 × ρ.1.2), ‖DFunLike.coe w (ρ.2 i j)‖ ≤ 1) _ _ q68 :); have q86 := (fun (q74 : Reidx q20.stage) (q75 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q13.run (q20.run
          (q74.run i))) × q5 (q13.run (q20.run (q74.run i)))), ‖DFunLike.coe w (Represent.send (q14 (q20.run (q74.run i))) (q21 (q74.run i)) i_1 j)‖ ≤ 1) => have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (fin._proof_1 u.d p w) _
          (@Transfer.Prog.models_empty q74.stage) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run (q20.run (q74.run i)))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q13) q20) q74) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q13.run (q20.run (q74.run i)))) q77 (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q20) q74) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => FinEmb (field u.d).K p) (NF.fin (params u).k (std p)) _ (fin u.d p w) _ (fun i => w) q78 q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
          Gate → ρ.1.1.2 ≃ ρ.1.1.2) q16 _ u.h.move _ (fun i => q14 (q20.run (q74.run i))) q79 (@Rep.reidx _ q16 _ _ _ (Rep.reidx q15 q20) q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
          (MonoidAlgebra u.d.K Gate)) q23 _ A _ (fun i => q21 (q74.run i)) q80 (@Rep.reidx _ q23 _ A q21 q22 q74) :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.1.1.2 × ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2
          (Represent.send ρ.1.2 ρ.2 i j)‖ ≤ 1) _ _ q81 :); have q84 := (fun (q83 : ShelfModel.Sample) => q0 _ _ _ (q75 q83) :); (Transfer.doneBase q74.stage _ (Transfer.finish _ _ q82 q84) :) :);
          (Transfer.dischargeProof _ _ _ a _ q73 q86 :) :); (Transfer.discharge _ _ q23 _ _ q19 q87 :) :); (Transfer.discharge _ _ q16 _ _ q12 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
        exact Transfer.doneClose _ _ q93); clear A h a; intro capture capture capture A a); exact a
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gate → capture ≃ capture) {A : Matrix capture_1 capture_1 (MonoidAlgebra u.d.K Gate)}, (∀ (v : FinEmb (field u.d).K p) (i j : capture × capture_1), ‖DFunLike.coe v
     (Represent.send capture_2 A i j)‖ ≤ 1) → ∀ (v : FinEmb (field u.d).K p) (i j : capture × capture_1), ‖DFunLike.coe v (Represent.send capture_2 A i j)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := u.d.S
      let q17 := Arr (fixed Gate) (HPerm u.h.I)
      let q24 := opObj q7 u.d.K Gate
      let q26 := fixed StationField
      let q27 := (params u).k
      let q32 := NF.fin q27 (std p)
      have q41 := primeFact p
      have q42 := FinEmb._proof_1 p
      have q43 := FinEmb._proof_2 p
      have q44 := FinEmb._proof_3 p
      let q56 := (params u).L
      have q95 := fun (q59 : ShelfModel.Stage) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q59) (@Transfer.tr_std q59 Type Gate) :); have q93 := (fun
        (q60 : ShelfModel.Sample → Type) (q61 : Rep q59 u.h.I q60) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q60 q63 q61 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q60 i ≃ q60 i) q62 q65 :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q92 := (fun (q68 : Reidx q59) (q69 : (i : ShelfModel.Sample) → Gate → q60 (q68.run i) ≃ q60 (q68.run i)) (q70 : Rep q68.stage u.h.move q69) =>
        have q90 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q68.stage q7 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q71 (@Transfer.Prog.models_empty q68.stage) q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q71 q73 q72 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q74 :); have q89 := (fun (q76 : Reidx q68.stage)
        (q77 : (i : ShelfModel.Sample) → Matrix (q71 (q76.run i)) (q71 (q76.run i)) (MonoidAlgebra u.d.K Gate)) (q78 : Rep q76.stage A q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q71 (q76.run i))
        (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q72 q76) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q60 (q68.run (q76.run i))) q79 (Rep.reidx (Rep.reidx q61 q68) q76) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q17 _ u.h.move _ (fun i => q69 (q76.run i)) q80 (Rep.reidx q70 q76) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q24 _ A _ q77 q81 q78 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => q60 (q68.run (q76.run i)) × q71 (q76.run i)) (@Transfer.Prog.models_empty q76.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q61 q68) q76))
        (Rep.reidx q72 q76))) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => q60 (q68.run (q76.run i)) × q71 (q76.run i)) q83 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q61 q68) q76)) (Rep.reidx q72 q76))) :);
        have q85 := (@Transfer.tr_std q76.stage StationField (field u.d) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q27 _ (fun i => field u.d) q84 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q86 :); have q88 := (@Transfer.Prog.fits q76.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix
        (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q7) u.h.I) u.h.move) A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q71 (q76.run i)⟩, q60 (q68.run (q76.run i))⟩, q69 (q76.run i)⟩, q77 i⟩) q82 q87 :); (Transfer.doneBase q76.stage _ q88 :) :);
        (Transfer.discharge _ _ q24 _ _ q75 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68.stage (Type 1) Type) q90 :) :); (Transfer.discharge _ _ q17 _ _ q67 q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q93 :)
      have q113 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q111 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q8 q11 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q109 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q108 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Gate → q2
        (q14.run i) ≃ q2 (q14.run i)) (q16 : Rep q14.stage u.h.move q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q6 q14) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q14.run i)) q18 (Rep.reidx q6 q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q19 :);
        have q107 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q5 (q14.run (q21.run i))) (q5 (q14.run (q21.run i))) (MonoidAlgebra u.d.K Gate)) (q23 : Rep q21.stage A q22) =>
        have q25 := (@Transfer.tr_std q21.stage StationField (field u.d) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q27 _ (fun i => field u.d) (@Transfer.Prog.models_empty q21.stage) q25 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q28 (@Transfer.tr_std q21.stage Nat.Primes p) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        FinEmb ρ.1.2.K ρ.2) _ _ q29 :); have q46 := (fun (q31 : Obj.El q32) (q33 : Reidx q21.stage) (q34 : ShelfModel.Sample → FinEmb (field u.d).K p) (q35 : Rep q33.stage q31 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q2 (q14.run (q21.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q21) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q5 (q14.run (q21.run (q33.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q21) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => FinEmb (field u.d).K p) q32 _ q31 _ q34 q37 q35 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q17 _ u.h.move _ (fun i => q15 (q21.run (q33.run i))) q38 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q21) q33) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q24 _ A _ (fun i => q22 (q33.run i)) q39 (@Rep.reidx _ q24 _ A q22 q23 q33) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.1.1.2 × ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2 (Represent.send ρ.1.2 ρ.2 i j)‖ ≤ 1) _ _ q40 :) :); have q47 := (Transfer.tr_all q32 _ (fun v => Transfer.Prog.readProp
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => ∀ (i j : ρ.1.1.1.1.2 × ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2
        (Represent.send ρ.1.2 ρ.2 i j)‖ ≤ 1) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × (Gate → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q24
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) (fun ρ => Gate → ρ.1.1.2 ≃ ρ.1.1.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FinEmb (field u.d).K p) q32
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) q7) v) u.h.move) A)) (fun i v => ∀ (i_1 j : q2 (q14.run (q21.run i)) × q5 (q14.run
        (q21.run i))), ‖DFunLike.coe v (Represent.send (q15 (q21.run i)) (q22 i) i_1 j)‖ ≤ 1) q30 q46 :); have q106 := (fun (q48 : Reidx q21.stage) (q49 : ∀ (i : ShelfModel.Sample) (v : FinEmb (field u.d).K p) (i_1 j : q2 (q14.run (q21.run
        (q48.run i))) × q5 (q14.run (q21.run (q48.run i)))), ‖DFunLike.coe v (Represent.send (q15 (q21.run (q48.run i))) (q22 (q48.run i)) i_1 j)‖ ≤ 1) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2
        (q14.run (q21.run (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q21) q48) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q14.run (q21.run
        (q48.run i)))) q50 (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q21) q48) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :); have q53 := (@Transfer.tr_std q48.stage StationField (field u.d) :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q27 _ (fun i => field u.d) (@Transfer.Prog.models_empty q48.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _
        (fun i => p) q54 (@Transfer.tr_std q48.stage Nat.Primes p) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => q2 (q14.run (q21.run (q48.run i))) × q5 (q14.run (q21.run (q48.run i)))) q55 q52 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => q2 (q14.run (q21.run (q48.run i))) × q5 (q14.run (q21.run (q48.run i)))) q57 q52 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q5 (q14.run (q21.run (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q21) q48) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run
        (q21.run (q48.run i)))) q96 (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q21) q48) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q17 _ u.h.move _ (fun i => q15 (q21.run (q48.run i))) q97 (Rep.reidx
        (@Rep.reidx _ q17 _ _ q15 q16 q21) q48) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q24 _ A _ (fun i => q22 (q48.run i)) q98 (Rep.reidx q23 q48) :);
        have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _ q99 :); have q101 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (NF.mat q27 q56 q56) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes)
        (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q26 Transfer.Prog.empty q27) (std p)) q56) q56) (send u A) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, q2 (q14.run (q21.run (q48.run i))) × q5 (q14.run (q21.run (q48.run i)))⟩, q2 (q14.run (q21.run (q48.run i))) × q5 (q14.run (q21.run (q48.run i)))⟩) (fun i => Represent.send (q15 (q21.run (q48.run i)))
        (q22 (q48.run i))) q58 q100 :); have q102 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) (i : ρ.1.1.2) (j : ρ.1.2), ‖DFunLike.coe v (ρ.2 i j)‖ ≤ 1) _ _ q101 :); have q104 := (fun
        (q103 : ShelfModel.Sample) => q0 _ _ _ (q49 q103) :); have q105 := (Transfer.finish (NF.IntegralAt q27 (std p) (send u A)) _ q102 q104 :); (Transfer.doneBase q48.stage _ q105 :) :); (Transfer.dischargeProof _ _ _ k _ q47 q106 :) :);
        (Transfer.discharge _ _ q24 _ _ q20 q107 :) :); (Transfer.discharge _ _ q17 _ _ q13 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q111 :)
      exact Transfer.doneClose _ _ q113); clear A h k; intro capture capture capture A k); exact k

theorem send_gate (g : Gate) :
    u.send (Op.gate g) = ((Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ => Matrix ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2))
      ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K) (fun ρ => DFunLike.coe Matrix.of fun i j => if i.1 = DFunLike.coe ((delta% ρ.2) g) j.1 ∧ i.2 = j.2 then 1 else 0) (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (Arr (fixed Gate) (HPerm (delta% u.h.1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) (delta% u.h.5)) (Params.mat (params u)) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q33 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q1)
                                 (@Transfer.tr_std q1 Type Gate) :); have q31 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 ≃ ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q4 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 → ρ.2) _ _ q8 :); have q29 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Gate → q2 (q10.run i) ≃ q2 (q10.run i)) (q12 : Rep q10.stage u.h.move q11) =>
                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
                                 have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
                                 have q23 := (@Transfer.tr_std q10.stage StationField (field u.d) :); have q27 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q10.stage u.d.S q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Type) (GermKit.U.standard Type) _ u.d.S _ q13 q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.2 ≃ ρ.1.2) (Arr (fixed Gate) (HPerm u.h.I)) _ u.h.move _ q11 q16 q12 :);
                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q13 q18 q14 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :);
                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2 (q10.run i) × q13 i) (@Transfer.Prog.models_empty q10.stage) q20 :);
                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2 (q10.run i) × q13 i) q21 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                 StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q22 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :);
                                 have q26 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ =>
                                 DFunLike.coe Matrix.of fun i j => if i.1 = DFunLike.coe (ρ.2 g) j.1 ∧ i.2 = j.2 then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.1.2 ≃ ρ.1.2) (Arr (fixed Gate)
                                 (HPerm u.h.I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                 (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) u.h.move) (Params.mat (params u)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run i)⟩, q13 i⟩, q11 i⟩) q17 q25 :); (Transfer.doneBase q10.stage _ q26 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q27 :) :); (Transfer.discharge _ _ (Arr (fixed Gate) (HPerm u.h.I)) _ _ q9 q29 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :)
                               exact Transfer.doneClose _ _ q33))) : u.params.mat) := by
  (suffices q0 : ∀ (capture : Type), ∀ (x4 : Type), ∀ (x5 : Gate → capture ≃ capture), ∀ (x6 : DecidableEq x4), @Eq (Matrix (capture × x4) (capture × x4) (field u.d).K) (@Represent.send x4 capture Gate ((field u.d).K) _ x5 (Matrix.diagonal
     fun x => MonoidAlgebra.single g 1)) (@DFunLike.coe ((capture × x4 → capture × x4 → (field u.d).K) ≃ Matrix (capture × x4) (capture × x4) (field u.d).K) (capture × x4 → capture × x4 → (field u.d).K) (fun x => Matrix (capture × x4)
     (capture × x4) (field u.d).K) _ Matrix.of (fun (i : capture × x4) => fun (j : capture × x4) => @ite ((field u.d).K) (i.1 = DFunLike.coe (x5 g) j.1 ∧ i.2 = j.2) (@instDecidableAnd (i.1 = DFunLike.coe (x5 g) j.1) (i.2 = j.2) _
     (propDecidable (i.2 = j.2))) 1 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := u.d.S
      let q8 := fixed Gate
      let q18 := Arr q8 (HPerm u.h.I)
      let q42 := opObj q7 u.d.K Gate
      let q47 := (params u).L
      let q53 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q7) u.h.I) u.h.move
      have q61 := fun (q22 : ShelfModel.Stage) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q22) (@Transfer.tr_std q22 Type Gate) :); have q59 := (fun
        (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 u.h.I q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q23 i ≃ q23 i) q25 q28 :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q58 := (fun (q31 : Reidx q22) (q32 : (i : ShelfModel.Sample) → Gate → q23 (q31.run i) ≃ q23 (q31.run i)) (q33 : Rep q31.stage u.h.move q32) =>
        have q56 := (fun (q34 : ShelfModel.Sample → Type) (q35 : Rep q31.stage q7 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q34 (@Transfer.Prog.models_empty q31.stage) q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q37 :); have q55 := (fun (q39 : Reidx q31.stage)
        (q40 : (i : ShelfModel.Sample) → Matrix (q34 (q39.run i)) (q34 (q39.run i)) (MonoidAlgebra u.d.K Gate)) (q41 : Rep q39.stage (I := q42) (α := fun (i : ShelfModel.Sample) => Matrix (q34 (q39.run i)) (q34 (q39.run i))
        (MonoidAlgebra u.d.K Gate)) (Op.gate g) q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q34 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q35 q39) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q23 (q31.run (q39.run i))) q43 (Rep.reidx (Rep.reidx q24 q31) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Gate → ρ.2 ≃ ρ.2) q18 _ u.h.move _ (fun i => q32 (q39.run i)) q44 (Rep.reidx q33 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q42 _ (Op.gate g) _ q40 q45 q41 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => q23 (q31.run (q39.run i)) × q34 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q24 q31) q39)) (Rep.reidx q35 q39))) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => q23 (q31.run (q39.run i)) × q34 (q39.run i)) q48 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q7 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q24 q31) q39)) (Rep.reidx q35 q39))) :); have q50 := (@Transfer.tr_std q39.stage StationField (field u.d) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q49 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q51 :);
        have q54 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2)
        (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q42 q53 (Op.gate g)) (Params.mat
        (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q34 (q39.run i)⟩, q23 (q31.run (q39.run i))⟩, q32 (q39.run i)⟩, q40 i⟩) q46 q52 :); (Transfer.doneBase q39.stage _ q54 :) :); (Transfer.discharge _ _ q42 _ _ q38 q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage (Type 1) Type) q56 :) :); (Transfer.discharge _ _ q18 _ _ q30 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q59 :)
      have q65 := @Op.gate._proof_1 q7 u.d.K Gate u.d.field Gate.instGroup u.d.idx g
      have q101 := fun (q70 : ShelfModel.Stage) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q70) (@Transfer.tr_std q70 Type Gate) :); have q99 := (fun
        (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 u.h.I q71) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q71 (@Transfer.Prog.models_empty q70) q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q71 q74 q72 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q71 i ≃ q71 i) q73 q76 :);
        have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q98 := (fun (q79 : Reidx q70) (q80 : (i : ShelfModel.Sample) → Gate → q71 (q79.run i) ≃ q71 (q79.run i)) (q81 : Rep q79.stage u.h.move q80) =>
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q71 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q72 q79) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _
        (fun i => q71 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q72 q79) :); have q92 := (@Transfer.tr_std q79.stage StationField (field u.d) :); have q96 := (fun (q82 : ShelfModel.Sample → Type)
        (q83 : Rep q79.stage q7 q82) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q82 q84 q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.2 ≃ ρ.1.2) q18 _ u.h.move _ q80 q85 q81 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q82 q87 q83 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _
        (fun i => q71 (q79.run i) × q82 i) (@Transfer.Prog.models_empty q79.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => q71 (q79.run i) × q82 i) q90 q89 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q91 q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q93 :);
        have q95 := (@Transfer.Prog.fits q79.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ => DFunLike.coe Matrix.of fun i j =>
        if i.1 = DFunLike.coe (ρ.2 g) j.1 ∧ i.2 = j.2 then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.1.2 ≃ ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) q7) u.h.move) (Params.mat (params u)) (fun i => ⟨⟨⟨PUnit.unit, q71 (q79.run i)⟩, q82 i⟩, q80 i⟩) q86 q94 :); (Transfer.doneBase q79.stage _ q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79.stage (Type 1) Type) q96 :) :); (Transfer.discharge _ _ q18 _ _ q78 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q99 :)
      have q115 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q113 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q9 q12 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q111 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q110 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Gate → q2
        (q15.run i) ≃ q2 (q15.run i)) (q17 : Rep q15.stage u.h.move q16) => have q108 := (fun (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → DecidableEq (q5 (q15.run (q19.run i)))) (q21 : Rep q19.stage (I := DecEqObj q7) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q5 (q15.run (q19.run i)))) idxDec q20) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q15.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage)
        (Rep.reidx (Rep.reidx q6 q15) q19) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q19.run i))) q62 (Rep.reidx (Rep.reidx q3 q15) q19) :); have q64 := (Transfer.Prog.models_push _
        (fun ρ => Gate → ρ.2 ≃ ρ.2) q18 _ u.h.move _ (fun i => q16 (q19.run i)) q63 (@Rep.reidx _ q18 _ _ q16 q17 q19) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q19.run i)))
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q6 q15) q19) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q7) _ idxDec _ q20 q66 q21 :);
        have q68 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q42 q53 (Op.gate g) (fun i => ⟨⟨⟨PUnit.unit, q5 (q15.run
        (q19.run i))⟩, q2 (q15.run (q19.run i))⟩, q16 (q19.run i)⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single g 1) q64 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q67) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q61) _ q68 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ (@Transfer.Prog.models_push _ _ _ q18 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q15) q19)) (Rep.reidx (Rep.reidx q6 q15) q19)) (@Rep.reidx _ q18 _ _ q16 q17 q19)) :);
        have q103 := (Transfer.tr_eq _ _ (send u (Op.gate g)) _ _ _ q69 q102 :); have q106 := (fun (q104 : ShelfModel.Sample) => q0 (q2 (q15.run (q19.run q104))) (q5 (q15.run (q19.run q104))) (q16 (q19.run q104)) (q20 q104) :);
        (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q103 q106) :) :); (Transfer.discharge _ _ (DecEqObj q7) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q5 q6 q15))) q108 :) :); (Transfer.discharge _ _ q18 _ _ q14 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q111 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q113 :)
      exact Transfer.doneClose _ _ q115); intro capture capture capture capture)
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> simp [h]

theorem send_pure {A : u.d.R} (h : A.Pure) :
    u.send A = ((@Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2))
      ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra u.d.K Gate)) => @DFunLike.coe
      (((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) → (field u.d).K) ≃ Matrix ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2))
      ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) → (field u.d).K) (fun x =>
      Matrix ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K) _ Matrix.of (fun (i : (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) =>
      fun (j : (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) => @ite ((field u.d).K) ((delta% i.1) = (delta% j.1)) _ (@Matrix.map (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra u.d.K Gate) u.d.K (delta% ρ.2)
      (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) (delta% i.2)
      (delta% j.2)) 0)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra u.d.K Gate)) (opObj u.d.S u.d.K Gate) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) A) (Params.mat (params u)) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     let q10 := opObj u.d.S u.d.K Gate
                     have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.d.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                       (MonoidAlgebra u.d.K Gate)) _ _ q5 :); have q27 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra u.d.K Gate)) (q9 : Rep q7.stage A q8) =>
                       have q21 := (@Transfer.tr_std q7.stage StationField (field u.d) :); have q25 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q7.stage u.h.I q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                       (GermKit.U.standard Type) _ u.h.I _ q11 (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q7.run i)) q13
                       (Rep.reidx q3 q7) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q10 _ A _ q8 q14 q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                       (GermKit.U.standard Type) _ u.h.I _ q11 (@Transfer.Prog.models_empty q7.stage) q12 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q7.run i)) q16
                       (Rep.reidx q3 q7) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i =>
                       q11 i × q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q11 i × q2 (q7.run i)) q19 q18 :);
                       have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q20 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q22 :); have q24 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2)
                       (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ => DFunLike.coe Matrix.of fun i j => if i.1 = j.1 then Matrix.map ρ.2 (fun a => DFunLike.coe a.coeff 1) i.2 j.2 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                       (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                       (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) A) (Params.mat (params u)) (fun i => ⟨⟨⟨PUnit.unit, q11 i⟩, q2 (q7.run i)⟩, q8 i⟩) q15 q23 :); (Transfer.doneBase q7.stage _ q24 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q25 :) :); (Transfer.discharge _ _ q10 _ _ q6 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
                     exact Transfer.doneClose _ _ q30))) : u.params.mat) := by
  have e : Op.ofMatrix A.matrix = A := h.ofMatrix_matrix
  have one := u.h.move_one
  (suffices q0 : ∀ (capture : Type), ∀ {x7 : Matrix capture capture (MonoidAlgebra u.d.K Gate)}, (@Eq (Matrix capture capture (MonoidAlgebra u.d.K Gate)) (@Matrix.map capture capture u.d.K (MonoidAlgebra u.d.K Gate)
     (@Matrix.map capture capture (MonoidAlgebra u.d.K Gate) u.d.K x7 (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (@MonoidAlgebra.single u.d.K Gate _ (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) x7) → ∀ (x9 : Type), ∀ (x10 : Gate → x9 ≃ x9), (x10 1 = Equiv.refl x9) → @Eq (Matrix (x9 × capture) (x9 × capture) (field u.d).K) (Represent.send x10 x7)
     (@DFunLike.coe ((x9 × capture → x9 × capture → (field u.d).K) ≃ Matrix (x9 × capture) (x9 × capture) (field u.d).K) (x9 × capture → x9 × capture → (field u.d).K) (fun x => Matrix (x9 × capture) (x9 × capture) (field u.d).K) _ Matrix.of
     (fun (i : x9 × capture) => fun (j : x9 × capture) => @ite ((field u.d).K) (i.1 = j.1) _ (@Matrix.map capture capture (MonoidAlgebra u.d.K Gate) u.d.K x7 (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate
     (fun x => u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) i.2 j.2) 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.d.S
      let q12 := opObj q5 u.d.K Gate
      have q13 := @Op.ofMatrix._proof_1 q5 u.d.K Gate u.d.field Gate.instGroup (Op.matrix A)
      have q15 := @Op.matrix._proof_1 q5 u.d.K Gate u.d.field Gate.instGroup A
      let q23 := u.h.I
      let q24 := fixed Gate
      let q34 := Arr q24 (HPerm q23)
      let q71 := (params u).L
      have q84 := fun (q47 : ShelfModel.Stage) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Gate) (@Transfer.Prog.models_empty q47) (@Transfer.tr_std q47 Type Gate) :); have q82 := (fun
        (q48 : ShelfModel.Sample → Type) (q49 : Rep q47 q23 q48) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q48 (@Transfer.Prog.models_empty q47) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q48 q51 q49 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q23) _ (fun i => q48 i ≃ q48 i) q50 q53 :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q81 := (fun (q56 : Reidx q47) (q57 : (i : ShelfModel.Sample) → Gate → q48 (q56.run i) ≃ q48 (q56.run i)) (q58 : Rep q56.stage u.h.move q57) =>
        have q79 := (fun (q59 : ShelfModel.Sample → Type) (q60 : Rep q56.stage q5 q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q59 (@Transfer.Prog.models_empty q56.stage) q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q59 q61 q60 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q62 :); have q78 := (fun (q64 : Reidx q56.stage)
        (q65 : (i : ShelfModel.Sample) → Matrix (q59 (q64.run i)) (q59 (q64.run i)) (MonoidAlgebra u.d.K Gate)) (q66 : Rep q64.stage A q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q59 (q64.run i))
        (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q60 q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q48 (q56.run (q64.run i))) q67 (Rep.reidx (Rep.reidx q49 q56) q64) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q34 _ u.h.move _ (fun i => q57 (q64.run i)) q68 (Rep.reidx q58 q64) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) q12 _ A _ q65 q69 q66 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q71 _ (fun i => q48 (q56.run (q64.run i)) × q59 (q64.run i)) (@Transfer.Prog.models_empty q64.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q23 _ _ (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q49 q56) q64))
        (Rep.reidx q60 q64))) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q71 _ (fun i => q48 (q56.run (q64.run i)) × q59 (q64.run i)) q72 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q23 _ _ (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q49 q56) q64)) (Rep.reidx q60 q64))) :);
        have q74 := (@Transfer.tr_std q64.stage StationField (field u.d) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q73 q74 :);
        have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q75 :); have q77 := (@Transfer.Prog.fits q64.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2)) × Matrix ρ.1.1.2 ρ.1.1.2
        (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.1.1.2) (ρ.1.1.2 × ρ.1.1.1.2) (field u.d).K) (fun ρ => Represent.send ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.2 ≃ ρ.2))
        (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.2 ≃ ρ.2) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q23) u.h.move) A) (Params.mat (params u)) (fun i => ⟨⟨⟨⟨PUnit.unit, q59 (q64.run i)⟩, q48 (q56.run (q64.run i))⟩, q57 (q64.run i)⟩, q65 i⟩) q70 q76 :);
        (Transfer.doneBase q64.stage _ q77 :) :); (Transfer.discharge _ _ q12 _ _ q63 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage (Type 1) Type) q79 :) :); (Transfer.discharge _ _ q34 _ _ q55 q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) Type) q82 :)
      have q119 := fun (q91 : ShelfModel.Stage) => have q117 := (fun (q92 : ShelfModel.Sample → Type) (q93 : Rep q91 q5 q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q92 (@Transfer.Prog.models_empty q91) q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q92 q94 q93 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q95 :); have q116 := (fun (q97 : Reidx q91)
        (q98 : (i : ShelfModel.Sample) → Matrix (q92 (q97.run i)) (q92 (q97.run i)) (MonoidAlgebra u.d.K Gate)) (q99 : Rep q97.stage A q98) => have q110 := (@Transfer.tr_std q97.stage StationField (field u.d) :); have q114 := (fun
        (q100 : ShelfModel.Sample → Type) (q101 : Rep q97.stage q23 q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q100 (@Transfer.Prog.models_empty q97.stage) q101 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q92 (q97.run i)) q102 (Rep.reidx q93 q97) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) q12 _ A _ q98 q103 q99 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ q100 (@Transfer.Prog.models_empty q97.stage) q101 :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q92 (q97.run i)) q105 (Rep.reidx q93 q97) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q71 _ (fun i =>
        q100 i × q92 (q97.run i)) (@Transfer.Prog.models_empty q97.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q71 _ (fun i => q100 i × q92 (q97.run i)) q108 q107 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q109 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q111 :); have q113 := (@Transfer.Prog.fits q97.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2)
        (field u.d).K) (fun ρ => DFunLike.coe Matrix.of fun i j => if i.1 = j.1 then Matrix.map ρ.2 (fun a => DFunLike.coe a.coeff 1) i.2 j.2 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q23) q5) A) (Params.mat (params u)) (fun i =>
        ⟨⟨⟨PUnit.unit, q100 i⟩, q92 (q97.run i)⟩, q98 i⟩) q104 q112 :); (Transfer.doneBase q97.stage _ q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97.stage (Type 1) Type) q114 :) :);
        (Transfer.discharge _ _ q12 _ _ q96 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type 1) Type) q117 :)
      have q137 := fun (q1 : ShelfModel.Stage) => have q135 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q7 :); have q134 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run i)) (q2 (q9.run i)) (MonoidAlgebra u.d.K Gate)) (q11 : Rep q9.stage A q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ q15 _ (@Transfer.Prog.models_push _ _ _ q12 _ A _ q10 q14 q11) :); have q17 := (@Transfer.Prog.models_push q9.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 u.d.K) (HMatrix q5 q5 u.d.K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) (Op.matrix A) (fun i => ⟨PUnit.unit, q2 (q9.run i)⟩) (fun i => Matrix.map
        (q10 i) fun a => DFunLike.coe a.coeff 1) q14 q16 :); have q18 := (Transfer.tr_eq _ _ (Op.ofMatrix (Op.matrix A)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q17) q11 :); have q133 := (fun (q19 : Reidx q9.stage)
        (q20 : ∀ (i : ShelfModel.Sample), Matrix.map (Matrix.map (q10 (q19.run i)) fun a => DFunLike.coe a.coeff 1) (MonoidAlgebra.single 1) = q10 (q19.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i =>
        Gate) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type Gate) :); have q131 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q19.stage q23 q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q21 (@Transfer.Prog.models_empty q19.stage) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q21 q26 q22 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q23) _ (fun i => q21 i ≃ q21 i) q25 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q130 := (fun
        (q31 : Reidx q19.stage) (q32 : (i : ShelfModel.Sample) → Gate → q21 (q31.run i) ≃ q21 (q31.run i)) (q33 : Rep q31.stage u.h.move q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Gate)
        (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type Gate) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => q21 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx q22 q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q23 _ (fun i => q21 (q31.run i)) q36 (Rep.reidx q22 q31) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q23) _ (fun i => q21 (q31.run i) ≃ q21 (q31.run i)) q35 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q24
        (HPerm q23)) _ u.h.move _ q32 q39 q33 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q24 _ (std 1) _ (fun i => 1) q40 (@Transfer.tr_std q31.stage Gate 1) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q24 (HPerm q23) u.h.move (std 1)) _ q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 q23) _ q36 :); have q44 := (Transfer.tr_eq _ _ (ieval u.h.move (std 1)) _ _ _ q42 q43 :);
        have q129 := (fun (q45 : Reidx q31.stage) (q46 : ∀ (i : ShelfModel.Sample), q32 (q45.run i) 1 = Equiv.refl (q21 (q31.run (q45.run i)))) => have q85 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q19) q31) q45 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q2 (q9.run (q19.run (q31.run (q45.run i))))) (@Transfer.Prog.models_empty q45.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q21 (q31.run (q45.run i))) q86 (Rep.reidx (Rep.reidx q22 q31) q45) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q34 _ u.h.move _ (fun i => q32 (q45.run i)) q87
        (@Rep.reidx _ q34 _ _ q32 q33 q45) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q12 _ A _ (fun i => q10 (q19.run (q31.run (q45.run i)))) q88 (@Rep.reidx _ q12 _ A _
        (@Rep.reidx _ q12 _ A _ (@Rep.reidx _ q12 _ A q10 q11 q19) q31) q45) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q89 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _
        (fun i => q21 (q31.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q22 q31) q45) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q2 (q9.run (q19.run (q31.run
        (q45.run i))))) q120 q85 :); have q122 := (Rep.reidx (@Rep.reidx _ q12 _ A _ (@Rep.reidx _ q12 _ A q10 q11 q19) q31) q45 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q12 _ A _
        (fun i => q10 (q19.run (q31.run (q45.run i)))) q121 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _ q123 :); have q127 := (fun (q125 : ShelfModel.Sample) => q0 _ (q20 (q31.run
        (q45.run q125))) _ _ (q46 q125) :); have q128 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (send u A) _ _ _ q90 q124) q127 :); (Transfer.doneBase q45.stage _ q128 :) :); (Transfer.dischargeProof _ _ _ one _ q44 q129 :) :);
        (Transfer.discharge _ _ q34 _ _ q30 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage (Type 1) Type) q131 :) :); (Transfer.dischargeProof _ _ _ e _ q18 q133 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q135 :)
      exact Transfer.doneClose _ _ q137); clear A h e one; intro capture A e capture capture one)
  conv_lhs => rw [←e]
  ext
  simp [one]

theorem send_mask (f : IPred u.d.S) :
    u.send (Op.mask f) = ((Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => Matrix ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2))
      ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K) (fun ρ => Matrix.diagonal fun i => if (delta% ρ.2) (delta% i.2) then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
      (delta% ρ.2) → Prop) (IPred u.d.S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1))
      (delta% u.d.5)) f) (Params.mat (params u)) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.d.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ u.d.S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                 (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q26 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                 (q9 : Rep q7.stage f q8) => have q20 := (@Transfer.tr_std q7.stage StationField (field u.d) :); have q24 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage u.h.I q10) =>
                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred u.d.S) _ f _ q8 q13 q9 :);
                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q7.run i)) q15 (Rep.reidx q3 q7) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _
                                 (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q10 i × q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q10 i × q2 (q7.run i)) q18 q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i =>
                                 field u.d) q19 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q21 :); have q23 := (@Transfer.Prog.fits q7.stage
                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i.2 then 1 else 0) (Transfer.Prog.push
                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred u.d.S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                 (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) f) (Params.mat (params u)) (fun i => ⟨⟨⟨PUnit.unit, q10 i⟩, q2 (q7.run i)⟩, q8 i⟩) q14 q22 :); (Transfer.doneBase q7.stage _ q23 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q24 :) :); (Transfer.discharge _ _ (IPred u.d.S) _ _ q6 q26 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
                               exact Transfer.doneClose _ _ q29))) : u.params.mat) := by
  rw [u.send_pure (Op.pure_mask f)]
  (suffices q0 : ∀ (capture : Type), ∀ (x4 : Type), ∀ (x5 : DecidableEq x4), ∀ (x6 : x4 → Prop), @Eq (Matrix (capture × x4) (capture × x4) (field u.d).K) (@DFunLike.coe ((capture × x4 → capture × x4 → (field u.d).K) ≃ Matrix (capture × x4)
     (capture × x4) (field u.d).K) (capture × x4 → capture × x4 → (field u.d).K) (fun x => Matrix (capture × x4) (capture × x4) (field u.d).K) _ Matrix.of (fun (i : capture × x4) => fun (j : capture × x4) => @ite ((field u.d).K)
     (i.1 = j.1) _ (@Matrix.map x4 x4 (MonoidAlgebra u.d.K Gate) u.d.K (@Matrix.diagonal x4 (MonoidAlgebra u.d.K Gate) _ _ (fun (x9 : x4) => @ite (MonoidAlgebra u.d.K Gate) (x6 x9) _ (@OfNat.ofNat (MonoidAlgebra u.d.K Gate) (nat_lit 1)
     (@One.toOfNat1 (MonoidAlgebra u.d.K Gate) (@MonoidAlgebra.one u.d.K Gate _ DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) 0)) (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _ a.coeff
     (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) i.2 j.2) 0)) (@Matrix.diagonal (capture × x4) ((field u.d).K) (fun (a : capture × x4) => fun (b : capture × x4) =>
     @instDecidableEqProd capture x4 _ (fun a b => propDecidable (a = b)) a b) _ (fun i => if x6 i.2 then 1 else 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := u.d.S
      let q17 := IPred q7
      let q27 := opObj q7 u.d.K Gate
      let q36 := (params u).L
      let q42 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) q7
      have q49 := fun (q18 : ShelfModel.Stage) => have q47 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 q7 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q19 (@Transfer.Prog.models_empty q18) q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q22 :); have q46 := (fun (q24 : Reidx q18)
        (q25 : (i : ShelfModel.Sample) → Matrix (q19 (q24.run i)) (q19 (q24.run i)) (MonoidAlgebra u.d.K Gate)) (q26 : Rep q24.stage (I := q27) (α := fun (i : ShelfModel.Sample) => Matrix (q19 (q24.run i)) (q19 (q24.run i))
        (MonoidAlgebra u.d.K Gate)) (Op.mask f) q25) => have q39 := (@Transfer.tr_std q24.stage StationField (field u.d) :); have q44 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q24.stage u.h.I q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q28 (@Transfer.Prog.models_empty q24.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q19 (q24.run i)) q30
        (Rep.reidx q20 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q27 _ (Op.mask f) _ q25 q31 q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q28
        (@Transfer.Prog.models_empty q24.stage) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q19 (q24.run i)) q33 (Rep.reidx q20 q24) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q28 i × q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q36 _ (fun i => q28 i × q19 (q24.run i)) q37 q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q38 q39 :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q40 :); have q43 := (@Transfer.Prog.fits q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) (fun ρ =>
        Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ => DFunLike.coe Matrix.of fun i j => if i.1 = j.1 then Matrix.map ρ.2 (fun a => DFunLike.coe a.coeff 1) i.2 j.2 else 0) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q27 q42 (Op.mask f)) (Params.mat (params u)) (fun i => ⟨⟨⟨PUnit.unit, q28 i⟩, q19 (q24.run i)⟩, q25 i⟩) q32 q41 :);
        (Transfer.doneBase q24.stage _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage (Type 1) Type) q44 :) :); (Transfer.discharge _ _ q27 _ _ q23 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q47 :)
      have q52 := @Op.mask._proof_1 q7 u.d.K Gate u.d.field Gate.instGroup u.d.idx f
      have q84 := fun (q56 : ShelfModel.Stage) => have q82 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q56 q7 q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q57 (@Transfer.Prog.models_empty q56) q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q59 (@Transfer.tr_std q56 Type Prop) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q81 := (fun
        (q62 : Reidx q56) (q63 : (i : ShelfModel.Sample) → q57 (q62.run i) → Prop) (q64 : Rep q62.stage f q63) => have q75 := (@Transfer.tr_std q62.stage StationField (field u.d) :); have q79 := (fun (q65 : ShelfModel.Sample → Type)
        (q66 : Rep q62.stage u.h.I q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q65 (@Transfer.Prog.models_empty q62.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q57 (q62.run i)) q67 (Rep.reidx q58 q62) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q17 _ f _ q63 q68 q64 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q65
        (@Transfer.Prog.models_empty q62.stage) q66 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q57 (q62.run i)) q70 (Rep.reidx q58 q62) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q65 i × q57 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q36 _ (fun i => q65 i × q57 (q62.run i)) q73 q72 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((params u).k) _ (fun i => field u.d) q74 q75 :);
        have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q76 :); have q78 := (@Transfer.Prog.fits q62.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2)
        (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i.2 then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) q17 q42 f) (Params.mat (params u)) (fun i =>
        ⟨⟨⟨PUnit.unit, q65 i⟩, q57 (q62.run i)⟩, q63 i⟩) q69 q77 :); (Transfer.doneBase q62.stage _ q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage (Type 1) Type) q79 :) :);
        (Transfer.discharge _ _ q17 _ _ q61 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q82 :)
      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q93 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q91 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → DecidableEq (q5 (q8.run i))) (q10 : Rep q8.stage (I := DecEqObj q7) (α := fun (i : ShelfModel.Sample) => DecidableEq (q5 (q8.run i))) idxDec q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q7 _ (fun i => q5 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q6 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q11
        (@Transfer.tr_std q8.stage Type Prop) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q90 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q5 (q8.run (q14.run i)) → Prop)
        (q16 : Rep q14.stage f q15) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q8.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q8.run (q14.run i))) q50 (Rep.reidx (Rep.reidx q6 q8) q14) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ q52 _
        (@Transfer.Prog.models_push _ _ _ q17 _ f _ q15 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q6 q8) q14))
        (@Rep.reidx _ _ _ _ q9 q10 q14)) q16) :); have q54 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q27 q42 (Op.mask f) (fun i => ⟨⟨PUnit.unit, q2
        (q8.run (q14.run i))⟩, q5 (q8.run (q14.run i))⟩) (fun i => Matrix.diagonal fun i_1 => if q15 i i_1 then 1 else 0) q51 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q54 :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ (@Transfer.Prog.models_push _ _ _ q17 q42 f _ q15 q51 q16) :); have q88 := (fun (q86 : ShelfModel.Sample) => q0 (q2 (q8.run (q14.run q86))) (q5 (q8.run
        (q14.run q86))) (q9 (q14.run q86)) (q15 q86) :); have q89 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q55 q85) q88 :); (Transfer.doneBase q14.stage _ q89 :) :); (Transfer.discharge _ _ q17 _ _ q13 q90 :) :);
        (Transfer.discharge _ _ (DecEqObj q7) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6)) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q95 :)
      exact Transfer.doneClose _ _ q97); clear f; intro capture capture capture f)
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.of_apply, Matrix.map_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h : i = j <;> simp only [h]
  all_goals split_ifs <;> simp_all

end OAI.NumberTheory.ShaFiniteness.Init.Setup
