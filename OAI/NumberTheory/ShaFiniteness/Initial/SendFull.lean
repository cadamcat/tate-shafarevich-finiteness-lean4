-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Send
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse

/-!
# Full rank sentinel
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

private theorem inj {I K : Type} [Finite I] [Field K] (A B : Matrix I I K) :
    letI := Fintype.ofFinite I
    ∀ [DecidableEq I], B * A = 1 → Function.Injective A.mulVec := by
  intro _ h
  let := Fintype.ofFinite I
  apply Function.LeftInverse.injective (g := B.mulVec)
  intro x
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

open Classical in
theorem send_full (u : Setup) {A : u.d.R} (p : A.Pure) (h : IsUnit A) :
    u.params.Full (u.send A) := by
  have l := (u.send_mul p.inverse.supp p.supp).symm
  rw [Ring.inverse_mul_cancel _ h, u.send_one] at l
  (suffices q0 : ∀ (capture : Type), ∀ (x9 : Type), ∀ (x10 : Finite (capture × x9)), ∀ (x11 : Gate → capture ≃ capture), ∀ (x12 : Matrix x9 x9 (MonoidAlgebra u.d.K Gate)), ∀ {x13 : Matrix x9 x9 (MonoidAlgebra u.d.K Gate)}, (@Eq (Matrix
     (capture × x9) (capture × x9) (field u.d).K) (@HMul.hMul (Matrix (capture × x9) (capture × x9) (field u.d).K) (Matrix (capture × x9) (capture × x9) (field u.d).K) (Matrix (capture × x9) (capture × x9) (field u.d).K)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x9) (capture × x9) (capture × x9) ((field u.d).K) (@Fintype.ofFinite (capture × x9) (NF.instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture × x9⟩, capture × x9⟩, field u.d⟩, capture × x9⟩, x10⟩, Represent.send x11 x12⟩, Represent.send x11 x13⟩)) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (Represent.send x11 x12) (Represent.send x11 x13)) (@OfNat.ofNat (Matrix (capture × x9) (capture × x9) (field u.d).K)
     (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x9) (capture × x9) (field u.d).K) (@Matrix.one (capture × x9) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) → ∀ (x15 : Finite (capture × x9)), @Function.Injective (capture × x9 → (field u.d).K) (capture × x9 → (field u.d).K) (@Matrix.mulVec (capture × x9) (capture × x9)
     ((field u.d).K) (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring ((field u.d).K) (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing ((field u.d).K) (@NonUnitalCommRing.toNonUnitalNonAssocCommRing ((field u.d).K)
     (@CommRing.toNonUnitalCommRing ((field u.d).K) ((field u.d).field.toCommRing))))) (@Fintype.ofFinite (capture × x9) (NF.Full._proof_1 ⟨⟨⟨⟨PUnit.unit, capture × x9⟩, field u.d⟩, x15⟩, Represent.send x11 x13⟩))
     (Represent.send x11 x13)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := u.d.S
      have q8 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx u.h.I u.h.idx) (@instHFiniteOfHIdx q7 u.d.idx)
      let q9 := (params u).L
      let q32 := opObj q7 u.d.K Gate
      let q39 := (params u).k
      have q40 := @NF.instHMulElMatOfHFinite._proof_2 q39 q9 _ q9 q8 (send u (Ring.inverse A)) (send u A)
      let q51 := fixed StationField
      let q54 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q9
      let q61 := NF.mat q39 q9 q9
      have q89 := Params.Full._proof_1 (params u)
      have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q105 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q13 :); have q103 := (fun
        (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), Finite (q2 (q15.run i) × q5 (q15.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q15.stage)
        (@Transfer.tr_std q15.stage Type Gate) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run i)) q18 (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 (q15.run i) ≃ q2 (q15.run i)) q17 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q101 := (fun
        (q23 : Reidx q15.stage) (q24 : (i : ShelfModel.Sample) → Gate → q2 (q15.run (q23.run i)) ≃ q2 (q15.run (q23.run i))) (q25 : Rep q23.stage u.h.move q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i =>
        q5 (q15.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q15) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q23.run i))) q26 (Rep.reidx
        (Rep.reidx q6 q15) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q27 :); have q100 := (fun (q29 : Reidx q23.stage) (q30 : (i : ShelfModel.Sample) → Matrix (q5 (q15.run
        (q23.run (q29.run i)))) (q5 (q15.run (q23.run (q29.run i)))) (MonoidAlgebra u.d.K Gate)) (q31 : Rep q29.stage (Ring.inverse A) q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q23.run
        (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q23) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q23.run (q29.run i)))) q33
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q23) q29) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q34 :); have q99 := (fun (q36 : Reidx q29.stage)
        (q37 : (i : ShelfModel.Sample) → Matrix (q5 (q15.run (q23.run (q29.run (q36.run i))))) (q5 (q15.run (q23.run (q29.run (q36.run i))))) (MonoidAlgebra u.d.K Gate)) (q38 : Rep q36.stage A q37) => have q42 := (fun
        (q41 : ShelfModel.Sample) => q16 (q23.run (q29.run (q36.run q41))) :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q23) q29) q36 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i =>
        q2 (q15.run (q23.run (q29.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q43 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q23) q29) q36 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q7 _ (fun i => q5 (q15.run (q23.run (q29.run (q36.run i))))) q44 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _
        (fun i => q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2
        (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))) q48 q47 :); have q50 := (@Transfer.tr_std q36.stage StationField (field u.d) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q51 _ q39 _ (fun i => field u.d) q49 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run
        (q36.run i))))) q52 q47 :); have q55 := (@Transfer.Prog.models_assumeProof q36.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 q54 q9) q39) q9) q8 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))⟩, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run
        (q36.run i))))⟩, field u.d⟩, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))⟩) q42 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q15.run
        (q23.run (q29.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q45 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q23.run (q29.run (q36.run i))))) q56 q43 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) (Arr (fixed Gate) (HPerm u.h.I)) _ u.h.move _ (fun i => q24 (q29.run (q36.run i))) q57 (Rep.reidx (@Rep.reidx _ _ _ _ q24 q25 q29) q36) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q32 _ (Ring.inverse A) _ (fun i => q30 (q36.run i)) q58 (Rep.reidx q31 q36) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
        (send._proof_1 u (Ring.inverse A)) _ q59 :); have q62 := (@Transfer.Prog.models_push q36.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q61 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q9) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 q54 q9) q39) q9) q8) (send u (Ring.inverse A)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))⟩, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5
        (q15.run (q23.run (q29.run (q36.run i))))⟩, field u.d⟩, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))⟩, q16 (q23.run (q29.run (q36.run i)))⟩) (fun i => Represent.send (q24 (q29.run
        (q36.run i))) (q30 (q36.run i))) q55 q60 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (send._proof_1 u A) _ (@Transfer.Prog.models_push _ _ _ q32 _ A _ q37 q58 q38) :); have q64 := (@Transfer.Prog.models_push q36.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q61
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q61 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q9) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 q54 q9) q39) q9) q8) (send u
        (Ring.inverse A))) (send u A) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))⟩, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run
        (q36.run i))))⟩, field u.d⟩, q2 (q15.run (q23.run (q29.run (q36.run i)))) × q5 (q15.run (q23.run (q29.run (q36.run i))))⟩, q16 (q23.run (q29.run (q36.run i)))⟩, Represent.send (q24 (q29.run (q36.run i))) (q30 (q36.run i))⟩)
        (fun i => Represent.send (q24 (q29.run (q36.run i))) (q37 i)) q62 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q39 q9) _ (@Transfer.Prog.models_push _ _ _ q51 q54 q39 _ _ q48 q50) :);
        have q66 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q64) q65 :); have q98 := (fun (q67 : Reidx q36.stage) (q68 : ∀ (i : ShelfModel.Sample), @Eq (Matrix (q2 (q15.run (q23.run (q29.run (q36.run
        (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (field u.d).K) (@HMul.hMul (Matrix (q2
        (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i))))))
        (field u.d).K) (Matrix (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run
        (q36.run (q67.run i)))))) (field u.d).K) (Matrix (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run
        (q23.run (q29.run (q36.run (q67.run i)))))) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (q2 (q15.run
        (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) ((field u.d).K)
        (Fintype.ofFinite (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i))))))) _ _) (Represent.send (q24 (q29.run (q36.run (q67.run i)))) (q30 (q36.run (q67.run i))))
        (Represent.send (q24 (q29.run (q36.run (q67.run i)))) (q37 (q67.run i)))) (@OfNat.ofNat (Matrix (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (q2 (q15.run (q23.run
        (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run
        (q36.run (q67.run i)))))) (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (field u.d).K) (@Matrix.one (q2 (q15.run (q23.run (q29.run (q36.run (q67.run i))))) × q5
        (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) ((field u.d).K) (fun a b => propDecidable (a = b)) _ _)))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q23.run (q29.run
        (q36.run (q67.run i)))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ _ _ q43 q67) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q23.run (q29.run (q36.run
        (q67.run i)))))) q69 (Rep.reidx q45 q67) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q15.run (q23.run (q29.run
        (q36.run (q67.run i))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run i)))))) (@Transfer.Prog.models_empty q67.stage) q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q72 :); have q96 := (fun
        (q74 : Reidx q67.stage) (q75 : ∀ (i : ShelfModel.Sample), Finite (q2 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i)))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i)))))))) =>
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i))))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q43 q67) q74) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i))))))) q76 (Rep.reidx (Rep.reidx q45 q67) q74) :);
        have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i)))))) × q5 (q15.run
        (q23.run (q29.run (q36.run (q67.run (q74.run i))))))) (@Transfer.Prog.models_empty q74.stage) q78 :); have q80 := (@Transfer.tr_std q74.stage StationField (field u.d) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q51 _ q39 _ (fun i => field u.d) q79 q80 :); have q82 := (@Transfer.Prog.models_assumeProof q74.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => StationField) q51 q54 q39) (Params.Full._proof_1 (params u)) (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i)))))) × q5 (q15.run (q23.run (q29.run (q36.run (q67.run
        (q74.run i))))))⟩, field u.d⟩) q75 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i))))))) (@Transfer.Prog.models_empty q74.stage)
        (Rep.reidx (Rep.reidx q45 q67) q74) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i))))))) q83 (Rep.reidx
        (@Rep.reidx _ q4 _ _ _ q43 q67) q74) :); have q85 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (Rep.reidx (@Rep.reidx _ _ _ _ q24 q25 q29) q36) q67) q74 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) (Arr
        (fixed Gate) (HPerm u.h.I)) _ u.h.move _ (fun i => q24 (q29.run (q36.run (q67.run (q74.run i))))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q32 _ A _ (fun i =>
        q37 (q67.run (q74.run i))) q86 (@Rep.reidx _ q32 _ A _ (@Rep.reidx _ q32 _ A q37 q38 q67) q74) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (send._proof_1 u A) _ q87 :); have q90 := (@Transfer.Prog.models_push q74.stage
        ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q61 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q9)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q51 q54 q39) q89) (send u A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q23.run (q29.run (q36.run (q67.run (q74.run i)))))) × q5 (q15.run (q23.run (q29.run (q36.run
        (q67.run (q74.run i))))))⟩, field u.d⟩, q75 i⟩) (fun i => Represent.send (q24 (q29.run (q36.run (q67.run (q74.run i))))) (q37 (q67.run (q74.run i)))) q82 q88 :); have q91 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) => @Function.Injective (ρ.1.1.1.2 → ρ.1.1.2.K) (ρ.1.1.1.2 → ρ.1.1.2.K) (@Matrix.mulVec ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K _
        (@Fintype.ofFinite ρ.1.1.1.2 (NF.Full._proof_1 ρ)) ρ.2)) _ _ q90 :); have q94 := (fun (q92 : ShelfModel.Sample) => have q93 := (q16 (q23.run (q29.run (q36.run (q67.run (q74.run q92))))) :); (q0 _ _ q93 _ _ (q68 (q74.run q92))
        (q75 q92) :) :); have q95 := (Transfer.finish (Params.Full (params u) (send u A)) _ q91 q94 :); (Transfer.doneBase q74.stage _ q95 :) :); (Transfer.dischargeProof _ _ _ (id (Params.Full._proof_1 (params u))) _ (Transfer.tr_fact
        (IsHFinite q9) _ q73) q96 :) :); (Transfer.dischargeProof _ _ _ l _ q66 q98 :) :); (Transfer.discharge _ _ q32 _ _ q35 q99 :) :); (Transfer.discharge _ _ q32 _ _ q28 q100 :) :); (Transfer.discharge _ _ (Arr (fixed Gate)
        (HPerm u.h.I)) _ _ q22 q101 :) :); (Transfer.dischargeProof _ _ _ (id q8) _ (Transfer.tr_fact (IsHFinite q9) _ q14) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q107 :)
      exact Transfer.doneClose _ _ q109); clear A p h l; intro capture capture capture capture capture A l capture)
  exact @inj _ _ _ _ _ _ (fun _ _ => Classical.propDecidable _) l

end OAI.NumberTheory.ShaFiniteness.Init.Setup
