-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Op.Support

/-!
# Inverses and subgroup support

The group algebra is graded by left cosets. Right or left inverse
calculations can be truncated to a subgroup.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Classical

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {K G : Type} [Field K] [Group G]

variable {S : Obj.{0}} [HIdx S] {A B : Op S K G} {H : Subgroup G}

private def project (H : Subgroup G) (A : Op S K G) : Op S K G :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (fun ρ => Matrix.map (delta% ρ.2) fun m =>
    MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) A) (opObj S K G) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ _ _
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
         (MonoidAlgebra K G)) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
         (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
         (MonoidAlgebra K G)) (opObj S K G) _ A _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ =>
         Matrix.map ρ.2 fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (opObj S K G) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :);
         (Transfer.discharge _ _ (opObj S K G) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
       exact Transfer.doneClose _ _ q18))

private lemma project_one (H : Subgroup G) : project H (1 : Op S K G) = 1 := by
  (suffices q0 : ∀ {x8 : Type}, ∀ (capture : DecidableEq x8), @Eq (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.map x8 x8 (MonoidAlgebra K G) (MonoidAlgebra K G) (@OfNat.ofNat (Matrix x8 x8 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1
     (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.one x8 (MonoidAlgebra K G) _ (@MulZeroClass.toZero (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne
     (MonoidAlgebra K G) (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G) (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)))))))
     (fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff))) (@OfNat.ofNat (Matrix x8 x8 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1 (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.one x8 (MonoidAlgebra K G) _
     (@MulZeroClass.toZero (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne (MonoidAlgebra K G) (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G)
     (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q24 := fun (q7 : ShelfModel.Stage) => have q22 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 S q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q11 :); have q21 := (fun (q13 : Reidx q7) (q14 : (i : ShelfModel.Sample) → Matrix (q8 (q13.run i)) (q8 (q13.run i)) (MonoidAlgebra K G)) (q15 : @Rep q13.stage (opObj S K G) (fun i => Matrix (q8 (q13.run i))
        (q8 (q13.run i)) (MonoidAlgebra K G)) 1 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q9 q13) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ 1 _ q14 q16 q15 :); have q20 := (@Transfer.Prog.fits q13.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix.map ρ.2 fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) 1) (opObj S K G) (fun i =>
        ⟨⟨PUnit.unit, q8 (q13.run i)⟩, q14 i⟩) q19 q18 :); (Transfer.doneBase q13.stage _ q20 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q12 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q22 :)
      have q26 := @HMatrix.instOneElOfZero._proof_1 S (MonoidAlgebra K G) qi3 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q25 q6 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (opObj S K G) _ 1 _ (fun i => 1) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q27) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q28 :); have q30 := (Transfer.tr_eq _ _
        (project H 1) _ _ _ q29 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q27) :); have q32 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run q31)) (q5 q31) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q30 q32) :) :);
        (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
      exact Transfer.doneClose _ _ q38); rename_i qc0; clear S qc0 project_one; intro S capture)
  ext i j g
  rw [Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  by_cases hg : g ∈ H
  · exact if_pos hg
  have hg' : 1 ≠ g := by rintro rfl; exact hg H.one_mem
  rw [if_neg hg, Matrix.one_apply]
  split <;> simp [MonoidAlgebra.one_def, hg']

private lemma project_mul (h : A.Supported H) (B : Op S K G) :
    A * project H B = project H (A * B) := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Matrix x11 x11 (MonoidAlgebra K G)}, (∀ (i j : x11) (g : G), DFunLike.coe (x12 i j).coeff g ≠ 0 → g ∈ SetLike.coe H) → ∀ (capture : Fintype x11), ∀ (x15 : Matrix x11 x11 (MonoidAlgebra K G)), @Eq
     (Matrix x11 x11 (MonoidAlgebra K G)) (@HMul.hMul (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x11 x11 x11
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x12 (Matrix.map x15 fun m => MonoidAlgebra.ofCoeff
     (Finsupp.filter (fun x => x ∈ H) m.coeff))) (@Matrix.map x11 x11 (MonoidAlgebra K G) (MonoidAlgebra K G) (@HMul.hMul (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x11 x11 x11 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
     (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x12 x15) (fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q26 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A (project H B)
      let q32 := HMatrix S S (MonoidAlgebra K G)
      let q47 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q52 := fun (q34 : ShelfModel.Stage) => have q50 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 S q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q35 (@Transfer.Prog.models_empty q34) q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q38 :); have q49 := (fun (q40 : Reidx q34)
        (q41 : (i : ShelfModel.Sample) → Matrix (q35 (q40.run i)) (q35 (q40.run i)) (MonoidAlgebra K G)) (q42 : Rep q40.stage B q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q35 (q40.run i))
        (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q36 q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q35 (q40.run i)) q43 (Rep.reidx q36 q40) :); have q45 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ B _ q41 q43 q42 :); have q48 := (@Transfer.Prog.fits q40.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix.map ρ.2 fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q47 B) q11 (fun i => ⟨⟨PUnit.unit, q35 (q40.run i)⟩, q41 i⟩) q46 q45 :); (Transfer.doneBase q40.stage _ q48 :) :);
        (Transfer.discharge _ _ q11 _ _ q39 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q50 :)
      have q72 := fun (q55 : ShelfModel.Stage) => have q70 := (fun (q56 : ShelfModel.Sample → Type) (q57 : Rep q55 S q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q56 (@Transfer.Prog.models_empty q55) q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q56 q58 q57 :); have q60 := (@Transfer.Prog.rep_readType q55 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q47 S) (fun i => ⟨⟨PUnit.unit, q56 i⟩, q56 i⟩) q59 :); have q69 := (fun (q61 : Reidx q55) (q62 : (i : ShelfModel.Sample) → Matrix (q56 (q61.run i)) (q56 (q61.run i)) (MonoidAlgebra K G))
        (q63 : Rep q61.stage (A * B) q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q56 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q57 q61) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ (A * B) _ q62 q64 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q56 (q61.run i)) q64
        (Rep.reidx q57 q61) :); have q67 := (@Transfer.Prog.rep_readType q61.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q47 S)
        (fun i => ⟨⟨PUnit.unit, q56 (q61.run i)⟩, q56 (q61.run i)⟩) q66 :); have q68 := (@Transfer.Prog.fits q61.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))
        (fun ρ => Matrix.map ρ.2 fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q47 (A * B)) q11 (fun i =>
        ⟨⟨PUnit.unit, q56 (q61.run i)⟩, q62 i⟩) q65 q67 :); (Transfer.doneBase q61.stage _ q68 :) :); (Transfer.discharge _ _ q11 _ _ q60 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q70 :)
      have q73 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q86 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ SetLike.coe H) _ _ q13 :); have q85 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run i))) (g : G), DFunLike.coe (q9
        (q15.run i) i_1 j).coeff g ≠ 0 → g ∈ SetLike.coe H) => have q83 := (fun (q17 : Reidx q15.stage) (q18 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q15.run (q17.run i))))) (q19 : Rep q17.stage (I := FintObj S) (α := fun
        (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q15.run (q17.run i))))) idxFin q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q17.run i)))) q20 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q17) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q21 :); have q82 := (fun (q23 : Reidx q17.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run
        (q15.run (q17.run (q23.run i))))) (q2 (q8.run (q15.run (q17.run (q23.run i))))) (MonoidAlgebra K G)) (q25 : Rep q23.stage B q24) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q17) q23 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q17.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q17.run (q23.run i))))) q28 q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q17.run (q23.run i))))) q29 q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q18 (q23.run i)) q30 (@Rep.reidx _ _ _ _ q18 q19 q23) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q32 _ A _ (fun i => q9 (q15.run (q17.run (q23.run i)))) q31 (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q15) q17) q23) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q52) _ (@Transfer.Prog.models_push _ _ _ q11 q47 B _ q24 q28 q25) :); have q54 := (@Transfer.Prog.models_push q23.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q32 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q47 S) S) idxFin) A) (project H B) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run
        (q15.run (q17.run (q23.run i))))⟩, q2 (q8.run (q15.run (q17.run (q23.run i))))⟩, q2 (q8.run (q15.run (q17.run (q23.run i))))⟩, q18 (q23.run i)⟩, q9 (q15.run (q17.run (q23.run i)))⟩) (fun i => Matrix.map (q24 i) fun m =>
        MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff)) q33 q53 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ q73 _ (@Transfer.Prog.models_push _ _ _ q32 _ B _ q24 q33 q25) :);
        have q75 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q47 (A * B) (fun i => ⟨PUnit.unit, q2 (q8.run (q15.run (q17.run (q23.run i))))⟩) (fun i => q9 (q15.run
        (q17.run (q23.run i))) * q24 i) q28 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q75 :); have q77 := (Transfer.tr_eq q11 _ (A * project H B) (project H (A * B)) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q54) q76 :); have q80 := (fun (q78 : ShelfModel.Sample) => q0 (q16 (q17.run (q23.run q78))) (q18 (q23.run q78)) (q24 q78) :); (Transfer.doneBase q23.stage _
        (Transfer.finish _ _ q77 q80) :) :); (Transfer.discharge _ _ q11 _ _ q22 q82 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q15))) q83 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q85 :) :); (Transfer.discharge _ _ q11 _ _ q7 q86 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q87 :)
      exact Transfer.doneClose _ _ q89); rename_i qc0; clear S qc0 A project_mul h B; intro S A h capture B)
  ext i j g
  rw [Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  simp only [Matrix.mul_apply, Matrix.map_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.filter_apply]
  split_ifs with hg
  · refine Finset.sum_congr rfl fun l _ => Finsupp.sum_congr fun x hx => ?_
    have hx := h i l x (Finsupp.mem_support_iff.mp hx)
    rw [if_pos (H.mul_mem (H.inv_mem hx) hg)]
  · unfold Finsupp.sum
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun x hx => ?_
    have hx := h i l x (Finsupp.mem_support_iff.mp hx)
    dsimp only
    rw [if_neg, mul_zero]
    exact fun hx' => hg (by simpa using H.mul_mem hx hx')

lemma Supported.inverse (h : A.Supported H) : (Ring.inverse A).Supported H := by
  by_cases hu : IsUnit A
  · rw [show Ring.inverse A = project H (Ring.inverse A) by
      apply hu.mul_left_cancel; rw [project_mul h, Ring.mul_inverse_cancel _ hu, project_one]]
    generalize Ring.inverse A = X
    (suffices q0 : ∀ {S : Type} (X : Matrix S S (MonoidAlgebra K G)) (i j : S) (g : G), DFunLike.coe (Matrix.map X (fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff)) i j).coeff g ≠ 0 → g ∈ SetLike.coe H from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _
        let q10 := opObj S K G
        have q29 := fun (q12 : ShelfModel.Stage) => have q27 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 S q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q13
          (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
          (MonoidAlgebra K G)) _ _ q16 :); have q26 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → Matrix (q13 (q18.run i)) (q13 (q18.run i)) (MonoidAlgebra K G)) (q20 : Rep q18.stage X q19) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ S _ (fun i => q13 (q18.run i)) q21 (Rep.reidx q14 q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ X _ q19 q21 q20 :); have q25 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
          (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix.map ρ.2 fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
          (MonoidAlgebra K G)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) X) q10 (fun i => ⟨⟨PUnit.unit, q13 (q18.run i)⟩, q19 i⟩) q24 q23 :); (Transfer.doneBase q18.stage _ q25 :) :);
          (Transfer.discharge _ _ q10 _ _ q17 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q27 :)
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
          (MonoidAlgebra K G)) _ _ q5 :); have q36 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage X q8) => have q11 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _
          (@Transfer.Prog.models_push _ _ _ q10 _ X _ q8 q11 q9) :); have q31 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty S) (project H X) (fun i => ⟨PUnit.unit, q2 (q7.run i)⟩) (fun i => Matrix.map (q8 i) fun m => MonoidAlgebra.ofCoeff (Finsupp.filter (fun x => x ∈ H) m.coeff)) q11 q30 :);
          have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ SetLike.coe H) _ _ q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => @q0 (q2 (q7.run q33)) (q8 q33) :);
          have q35 := (Transfer.finish (Supported (project H X) (SetLike.coe H)) _ q32 q34 :); (Transfer.doneBase q7.stage _ q35 :) :); (Transfer.discharge _ _ q10 _ _ q6 q36 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
        exact Transfer.doneClose _ _ q39); rename_i qc0; clear S qc0 A inverse h hu X; intro S X)
    intro i j g
    rw [Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
    exact fun h => of_not_not fun e => h (if_neg e)
  rw [Ring.inverse_non_unit _ hu]
  exact supported_zero _

lemma Pure.inverse (h : A.Pure) : (Ring.inverse A).Pure :=
  Supported.inverse (H := ⊥) h

lemma Supported.mul_subgroup (h : A.Supported H) (h' : B.Supported H) :
    (A * B).Supported H := (h.mul h').mono (by rintro _ ⟨_, ha, _, hb, rfl⟩; exact H.mul_mem ha hb)

lemma Pure.supported_subgroup (h : A.Pure) (H : Subgroup G) : A.Supported H :=
  Supported.mono h (Set.singleton_subset_iff.mpr H.one_mem)

def ofMatrixHom : (HMatrix S S K) →+* Op S K G where
  toFun := ofMatrix
  map_add' := ofMatrix_add
  map_mul' := ofMatrix_mul
  map_one' := ofMatrix_one
  map_zero' := ofMatrix_zero

lemma Pure.isUnit_matrix (hp : A.Pure) (h : IsUnit A) : IsUnit A.matrix := by
  refine isUnit_iff_exists.mpr ⟨(Ring.inverse A).matrix, ?_, ?_⟩
  · rw [← hp.matrix_mul hp.inverse, Ring.mul_inverse_cancel _ h,
      ← ofMatrix_one, matrix_ofMatrix]
  · rw [← hp.inverse.matrix_mul hp, Ring.inverse_mul_cancel _ h,
      ← ofMatrix_one, matrix_ofMatrix]

lemma isUnit_ofMatrix {M : HMatrix S S K} :
    IsUnit (ofMatrix M : Op S K G) ↔ IsUnit M := by
  constructor
  · intro h
    simpa using (pure_ofMatrix _).isUnit_matrix h
  · exact fun h => h.map ofMatrixHom

lemma _root_.Matrix.isUnit_iff_rank_card {S : Type*} [Fintype S] [DecidableEq S]
    {F : Type*} [Field F] (M : Matrix S S F) :
    IsUnit M ↔ M.rank = Nat.card S := by
  rw [Nat.card_eq_fintype_card]
  refine ⟨Matrix.rank_of_isUnit M, fun h => Matrix.mulVec_surjective_iff_isUnit.mp ?_⟩
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  exact h

lemma Pure.isUnit_iff (hp : A.Pure) : IsUnit A ↔ A.rawRank = hcard S := by
  have h : IsUnit A.matrix ↔ A.rawRank = hcard S := by
    rw [isUnit_iff_exists]
    (suffices q0 : ∀ {x9 : Type}, ∀ (capture : Fintype x9), ∀ {x11 : Matrix x9 x9 (MonoidAlgebra K G)}, ∀ (x12 : DecidableEq x9), @Iff (@Exists (Matrix x9 x9 K) (fun (b : Matrix x9 x9 K) => @And (@Eq (Matrix x9 x9 K) ((Matrix.map x11
       fun a => DFunLike.coe a.coeff 1) * b) (@OfNat.ofNat (Matrix x9 x9 K) (nat_lit 1) (@One.toOfNat1 (Matrix x9 x9 K) (@Matrix.one x9 K _ _ Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne)))) (@Eq
       (Matrix x9 x9 K) (b * Matrix.map x11 fun a => DFunLike.coe a.coeff 1) (@OfNat.ofNat (Matrix x9 x9 K) (nat_lit 1) (@One.toOfNat1 (Matrix x9 x9 K)
       (@Matrix.one x9 K _ _ Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne)))))) (Matrix.rank (Matrix.map x11 fun a => DFunLike.coe a.coeff 1) = Nat.card x9) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        let q4 := GermKit.U.standard Type
        have q33 := @HMatrix.instOneElOfZero._proof_1 S K qi3 instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
        have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q53 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
          (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
          (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
          (MonoidAlgebra K G)) _ _ q9 :); have q52 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) (MonoidAlgebra K G)) (q13 : Rep q11.stage A q12) =>
          have q50 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q11.run (q14.run i))))) (q16 : Rep q14.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run
          (q11.run (q14.run i))))) idxDec q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run i)))) q17 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) :);
          have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q18 :); have q39 := (fun (q20 : Obj.El (HMatrix S S K)) (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q14.run
          (q21.run i))))) (q2 (q5.run (q11.run (q14.run (q21.run i))))) K) (q23 : Rep q21.stage q20 q22) => have q24 := (@HMatrix.mul._proof_1 S S S K Field.toSemifield.toDivisionSemiring.toSemiring qi3 (matrix A) q20 :);
          have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q21.run i)))))
          (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q21.run i))))) q26 q25 :); have q28 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q21.run i))))) q27 q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run (q14.run (q21.run i)))) q28
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q6 q7 q11) q14) q21) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q26
          (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q12 q13 q14) q21)) :); have q31 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K)
          (HMatrix S S K) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (matrix A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q14.run (q21.run i))))⟩, q2 (q5.run
          (q11.run (q14.run (q21.run i))))⟩, q2 (q5.run (q11.run (q14.run (q21.run i))))⟩, q6 (q11.run (q14.run (q21.run i)))⟩) (fun i => Matrix.map (q12 (q14.run (q21.run i))) fun a => DFunLike.coe a.coeff 1) q29 q30 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) (HMatrix S S K) _ q20 _ q22 q31 q23 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q26
          (@Rep.reidx _ _ _ _ q15 q16 q21)) :); have q35 := (Transfer.tr_eq _ _ (matrix A * q20) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q32) q34 :);
          have q36 := (@HMatrix.mul._proof_1 S S S K Field.toSemifield.toDivisionSemiring.toSemiring qi3 q20 (matrix A) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ q36 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ _ _ q20 _ q22 q29 q23) q30) :); have q38 := (Transfer.tr_eq _ _ (q20 * matrix A) _ _ _ q37 q34 :); (Transfer.tr_and _ _ _ _ q35 q38 :) :); have q40 := (@Transfer.tr_ex q14.stage (HMatrix S S K)
          (fun i => Matrix (q2 (q5.run (q11.run (q14.run i)))) (q2 (q5.run (q11.run (q14.run i)))) K) (fun b => matrix A * b = 1 ∧ b * matrix A = 1) (fun i b => (Matrix.map (q12 (q14.run i)) fun a =>
          DFunLike.coe a.coeff 1) * b = 1 ∧ (b * Matrix.map (q12 (q14.run i)) fun a => DFunLike.coe a.coeff 1) = 1) q19 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run
          (q14.run i))) q17 (Rep.reidx (Rep.reidx q7 q11) q14) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q12 (q14.run i)) q41 (Rep.reidx q13 q14) :);
          have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q17 :); have q45 := (Transfer.tr_eq _ _ (rawRank A)
          (hcard S) _ _ q43 q44 :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q5.run (q11.run (q14.run q46)))) (q6 (q11.run (q14.run q46))) (q12 (q14.run q46)) (q15 q46) :); have q49 := (Transfer.finish _ _
          (Transfer.tr_iff _ _ _ _ q40 q45) q48 :); (Transfer.doneBase q14.stage _ q49 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q5) q11))) q50 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q10 q52 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :)
        exact Transfer.doneClose _ _ q57); rename_i qc0; clear S qc0 A isUnit_iff hp; intro S capture A capture)
    exact isUnit_iff_exists.symm.trans (Matrix.isUnit_iff_rank_card _)
  rw [← h, ← isUnit_ofMatrix (G := G), hp.ofMatrix_matrix]

lemma Pure.rank_one [hs : Nonempty S] (hp : A.Pure) (h : IsUnit A) : A.rank = 1 := by
  rw [rank, hp.isUnit_iff.mp h, div_self, HasSt.one.sts_eq]
  have : HFinite S := inferInstance
  (suffices q0 : ∀ {x12 : Type}, ∀ [x13 : Nonempty x12], (Finite x12) → @Not (@Eq ℝ (Nat.cast (Nat.card x12)) (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q18 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) =>
        have q6 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q4))) :); have q17 := (fun
        (q7 : Reidx q4.stage) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _
        (fun i => Nat.card (q2 (q4.run (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q11 :); have q13 := (Transfer.tr_eq _ _
        (hnatCast (hcard S)) _ _ _ q12 (@Transfer.tr_std q7.stage ℝ 0) :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 _ (q5 (q7.run q14)) (q8 q14) :); have q16 := (Transfer.finish _ _ (Transfer.tr_not _ _ q13) q15 :);
        (Transfer.doneBase q7.stage _ q16 :) :); (Transfer.dischargeProof _ _ _ this _ q6 q17 :) :); (Transfer.dischargeProof _ _ _ hs _ (Transfer.tr_nonempty _ _ q3) q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
      exact Transfer.doneClose _ _ q22); rename_i qc0; clear S qc0 A rank_one hs hp h this; intro S hs this)
  exact_mod_cast (Nat.card_pos (α := S)).ne'

end OAI.NumberTheory.ShaFiniteness.Op
