-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Op.Rat

/-! # Change of gate alphabet -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {H : Type} [Group H] (f : G →* H)

@[simp] theorem rename_zero : rename f (0 : Op S K G) = 0 := by
  (suffices q0 : ∀ {x10 : Type}, @Eq (Matrix x10 x10 (MonoidAlgebra K H)) (@Matrix.map x10 x10 (MonoidAlgebra K G) (MonoidAlgebra K H) (@OfNat.ofNat (Matrix x10 x10 (MonoidAlgebra K G)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x10 x10
     (MonoidAlgebra K G)) (@Matrix.zero x10 x10 (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero (MonoidAlgebra K G) (@AddMonoid.toAddZeroClass (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid))))))
     (MonoidAlgebra.mapDomain (DFunLike.coe f))) (@OfNat.ofNat (Matrix x10 x10 (MonoidAlgebra K H)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x10 x10 (MonoidAlgebra K H)) (@Matrix.zero x10 x10 (MonoidAlgebra K H) (@AddZero.toZero
     (MonoidAlgebra K H) (@AddZeroClass.toAddZero (MonoidAlgebra K H) (@AddMonoid.toAddZeroClass (MonoidAlgebra K H) MonoidAlgebra.ring.toAddMonoid)))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q5 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q9 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K H) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ q5 _ (@Transfer.Prog.models_push q1 _ _ _ _ S _ q2 q4 q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ 0 _ (fun i => 0) q4 q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H (DFunLike.coe f) 0) _ q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ q9 _
        (@Transfer.Prog.models_push q1 _ _ _ _ S _ q2 q4 q3) :); have q11 := (Transfer.tr_eq _ _ (rename (DFunLike.coe f) 0) _ _ _ q8 q10 :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12)) :);
        (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
      exact Transfer.doneClose _ _ q16); rename_i qc1 _; clear S qc1 rename_zero; intro S); apply Matrix.ext; intro i j; exact MonoidAlgebra.mapDomain_zero _

theorem rename_add (A B : Op S K G) : rename f (A+B) = rename f A + rename f B := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (x13 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), @Eq (Matrix x12 x12 (MonoidAlgebra K H)) (@Matrix.map x12 x12 (MonoidAlgebra K G) (MonoidAlgebra K H) (@HAdd.hAdd
     (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@instHAdd (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.add x12 x12 (MonoidAlgebra K G) (@AddCommMagma.toAdd
     (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommMonoid))))) x13 x14) (MonoidAlgebra.mapDomain (DFunLike.coe f))) (@HAdd.hAdd
     (Matrix x12 x12 (MonoidAlgebra K H)) (Matrix x12 x12 (MonoidAlgebra K H)) (Matrix x12 x12 (MonoidAlgebra K H)) (@instHAdd (Matrix x12 x12 (MonoidAlgebra K H)) (@Matrix.add x12 x12 (MonoidAlgebra K H) (@AddCommMagma.toAdd
     (MonoidAlgebra K H) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K H) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K H) MonoidAlgebra.ring.toAddCommMonoid))))) (Matrix.map x13 (MonoidAlgebra.mapDomain (DFunLike.coe f)))
     (Matrix.map x14 (MonoidAlgebra.mapDomain (DFunLike.coe f)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q16 := DFunLike.coe f
      have q18 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd A B
      have q22 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K H) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd (rename q16 A) (rename q16 B)
      have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q34 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i =>
        q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q11 :); have q33 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Matrix (q2
        (q7.run (q13.run i))) (q2 (q7.run (q13.run i))) (MonoidAlgebra K G)) (q15 : Rep q13.stage B q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ q18 _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q14 (@Transfer.Prog.models_push _ _ _ _ _ A _ _
        (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q17 (Rep.reidx (Rep.reidx q3 q7) q13)) (@Rep.reidx _ _ _ A q8 q9 q13)) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _
        (A + B) _ (fun i => q8 (q13.run i) + q14 i) q17 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H q16 (A + B)) _ q20 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rename._proof_1 S K G qi1 H q16 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q17 (@Rep.reidx _ _ _ A q8 q9 q13)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run
        (q13.run i))) q17 (Rep.reidx (Rep.reidx q3 q7) q13) :); have q25 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K H)) (HMatrix S S (MonoidAlgebra K H))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) (rename q16 A) (fun i => ⟨⟨PUnit.unit, q2
        (q7.run (q13.run i))⟩, q2 (q7.run (q13.run i))⟩) (fun i => Matrix.map (q8 (q13.run i)) (MonoidAlgebra.mapDomain q16)) q24 q23 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H q16 B) _
        (@Transfer.Prog.models_push _ _ _ _ _ B _ q14 q17 q15) :); have q27 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (MonoidAlgebra K H)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2
        (MonoidAlgebra K H)) (HMatrix S S (MonoidAlgebra K H)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K H)) (HMatrix S S (MonoidAlgebra K H)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) (rename q16 A)) (rename q16 B) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run
        (q13.run i))⟩, q2 (q7.run (q13.run i))⟩, Matrix.map (q8 (q13.run i)) (MonoidAlgebra.mapDomain q16)⟩) (fun i => Matrix.map (q14 i) (MonoidAlgebra.mapDomain q16)) q25 q26 :); have q28 := (Transfer.tr_eq _ _ (rename q16
        (A + B)) _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q27) :); have q31 := (fun (q29 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run q29))) (q8 (q13.run q29)) (q14 q29) :); (Transfer.doneBase q13.stage _
        (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q12 q33 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :)
      exact Transfer.doneClose _ _ q37); rename_i qc1 _; clear S qc1 rename_add A B; intro S A B); apply Matrix.ext; intro i j; exact MonoidAlgebra.mapDomain_add ..

theorem rename_mul (A B : Op S K G) : rename f (A*B) = rename f A * rename f B := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x15 : Matrix x12 x12 (MonoidAlgebra K G)), @Eq (Matrix x12 x12 (MonoidAlgebra K H)) (@Matrix.map x12 x12 (MonoidAlgebra K G)
     (MonoidAlgebra K H) (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _
     (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x14 x15) (MonoidAlgebra.mapDomain (DFunLike.coe f))) (@HMul.hMul (Matrix x12 x12
     (MonoidAlgebra K H)) (Matrix x12 x12 (MonoidAlgebra K H)) (Matrix x12 x12 (MonoidAlgebra K H)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K H) _ (@Distrib.toMul (MonoidAlgebra K H) (@instDistribOfSemiring
     (MonoidAlgebra K H) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (Matrix.map x14 (MonoidAlgebra.mapDomain (DFunLike.coe f))) (Matrix.map x15 (MonoidAlgebra.mapDomain (DFunLike.coe f)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q19 := DFunLike.coe f
      have q21 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      have q29 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K H) MonoidAlgebra.ring.toSemiring qi3 (rename q19 A) (rename q19 B)
      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q41 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q40 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
        (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q14 :); have q39 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run (q16.run i)))) (q2 (q4.run
        (q10.run (q16.run i)))) (MonoidAlgebra K G)) (q18 : Rep q16.stage B q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q16.run i))))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q16.run i)))) q20
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q16.run i)))) q22 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q16.run i))) q23 (Rep.reidx (Rep.reidx q6 q10) q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q11 (q16.run i)) q24 (Rep.reidx q12 q16) :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ q17 q25 q18 :); have q27 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (A * B) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => q11 (q16.run i) * q17 i) q20
        (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q26) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H q19 (A * B)) _ q27 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H q19 A) _
        (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q20 (Rep.reidx q12 q16)) :); have q31 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K H)) (HMatrix S S (MonoidAlgebra K H)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin)
        (rename q19 A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, q2 (q4.run (q10.run (q16.run i)))⟩, q2 (q4.run (q10.run (q16.run i)))⟩, q5 (q10.run (q16.run i))⟩) (fun i => Matrix.map (q11 (q16.run i))
        (MonoidAlgebra.mapDomain q19)) q24 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H q19 B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q17 q20 q18) :);
        have q33 := (@Transfer.Prog.models_push q16.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K H)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K H))
        (HMatrix S S (MonoidAlgebra K H)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K H)) (HMatrix S S (MonoidAlgebra K H))
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (rename q19 A)) (rename q19 B) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, q2 (q4.run (q10.run (q16.run i)))⟩, q2 (q4.run (q10.run (q16.run i)))⟩, q5 (q10.run (q16.run i))⟩, Matrix.map (q11 (q16.run i)) (MonoidAlgebra.mapDomain q19)⟩) (fun i =>
        Matrix.map (q17 i) (MonoidAlgebra.mapDomain q19)) q31 q32 :); have q34 := (Transfer.tr_eq _ _ (rename q19 (A * B)) (rename q19 A * rename q19 B) _ _ q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q33) :); have q37 := (fun
        (q35 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run q35)))) (q5 (q10.run (q16.run q35))) (q11 (q16.run q35)) (q17 q35) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q34 q37) :) :); (Transfer.discharge _ _
        (opObj S K G) _ _ q15 q39 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q9 q40 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2
        (@Transfer.Prog.models_empty q1) q3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :)
      exact Transfer.doneClose _ _ q45); rename_i qc1 _; clear S qc1 rename_mul A B; intro S capture A B); exact Matrix.map_mul (f := MonoidAlgebra.mapDomainRingHom K f)

@[simp] theorem rename_ofMatrix (M : HMatrix S S K) :
    rename f (ofMatrix M) = ofMatrix M := by
  (suffices q0 : ∀ {S : Type} (M : Matrix S S K), Matrix.map (Matrix.map M (MonoidAlgebra.single 1)) (MonoidAlgebra.mapDomain (DFunLike.coe f)) = Matrix.map M (MonoidAlgebra.single 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ qi3
      have q10 := @rename._proof_1 S K G qi1 H (DFunLike.coe f) (ofMatrix M)
      have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q5 :);
        have q19 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) K) (q9 : Rep q7.stage M q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ q8 q11 q9) :);
        have q13 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S)
        (ofMatrix M) (fun i => ⟨PUnit.unit, q2 (q7.run i)⟩) (fun i => Matrix.map (q8 i) (MonoidAlgebra.single 1)) q11 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K H qi1 qi3 M) _
        (@Transfer.Prog.models_push _ _ _ _ _ M _ q8 q11 q9) :); have q15 := (Transfer.tr_eq _ _ (rename (DFunLike.coe f) (ofMatrix M)) (ofMatrix M) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) q14 :); have q17 := (fun
        (q16 : ShelfModel.Sample) => @q0 (q2 (q7.run q16)) (q8 q16) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.discharge _ _ (HMatrix S S K) _ _ q6 q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
      exact Transfer.doneClose _ _ q23); rename_i qc1 _; clear S qc1 rename_ofMatrix M; intro S M)
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, MonoidAlgebra.mapDomain_single, map_one]

@[simp] theorem rename_one : rename f (1 : Op S K G) = 1 := by
  rw [←ofMatrix_one, rename_ofMatrix, ofMatrix_one]

def renameHom : Op S K G →+* Op S K H where
  toFun := rename f
  map_zero' := rename_zero f
  map_one' := rename_one f
  map_add' := rename_add f
  map_mul' := rename_mul f

theorem rename_pure (f : G →* G) (h : A.Pure) : rename f A = A := by
  rw [←h.ofMatrix_matrix, rename_ofMatrix]

@[simp] theorem rename_gate (g : G) : rename f (gate g : Op S K G) = gate (f g) := by
  (suffices q0 : ∀ {S : Type} (capture : DecidableEq S), Eq (α := Matrix S S (MonoidAlgebra K H)) (Matrix.map (α := MonoidAlgebra K G) (Matrix.diagonal fun (x : S) => MonoidAlgebra.single g (OfNat.ofNat (nat_lit 1)))
     (MonoidAlgebra.mapDomain (DFunLike.coe (β := fun (x : G) => H) f))) (Matrix.diagonal fun (x : S) => MonoidAlgebra.single (DFunLike.coe (β := fun (x : G) => H) f g) (OfNat.ofNat (nat_lit 1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q7 := @rename._proof_1 S K G qi1 H (DFunLike.coe f) (gate g)
      have q12 := @gate._proof_1 S K H qi1 qi4 qi3 (DFunLike.coe f g)
      have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q9 :); have q11 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (gate g) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single g 1) q8 q10 :); have q13 := (Transfer.tr_eq _ _ (rename (DFunLike.coe f)
        (gate g)) (gate (DFunLike.coe f g)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q11) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q9) :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 (q4.run q14)) (q5 q14) :);
        (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q13 q15) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2
        (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
      exact Transfer.doneClose _ _ q21); rename_i qc1 _; clear S qc1 rename_gate; intro S capture)
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · exact MonoidAlgebra.mapDomain_single
  · exact MonoidAlgebra.mapDomain_zero _

@[simp] theorem rename_scalar (x : Hy K) :
    rename f (scalar x : Op S K G) = scalar x := by
  (suffices q0 : ∀ {S : Type} (capture : DecidableEq S) (x : K), Matrix.map (Matrix.diagonal fun (x_1 : S) => MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)) x) (MonoidAlgebra.mapDomain (DFunLike.coe f)) = Matrix.diagonal fun (x_1 : S) =>
     MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)) x from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q9 := @rename._proof_1 S K G qi1 H (DFunLike.coe f) (scalar x)
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q22 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q10 q6 :); have q20 := (fun (q7 : ShelfModel.Sample → K)
        (q8 : Rep q4.stage x q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q7 q11 q8 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ q12 :);
        have q14 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S)
        (scalar x) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q7 i)) q10 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K H qi1 qi4 qi3 x) _ q12 :);
        have q16 := (Transfer.tr_eq _ _ (rename (DFunLike.coe f) (scalar x)) (scalar x) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q14) q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => @q0 (q2 (q4.run q17)) (q5 q17) (q7 q17) :);
        (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type K) q20 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
      exact Transfer.doneClose _ _ q26); rename_i qc1 _; clear S qc1 rename_scalar x; intro S capture x)
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · rw [MonoidAlgebra.mapDomain_single, map_one]
  · exact MonoidAlgebra.mapDomain_zero _

theorem Supported.rename {s : Set G} (h : A.Supported s) :
    (rename f A).Supported (f '' s) := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g ≠ 0 → g ∈ s) → ∀ (i j : S) (g : H), DFunLike.coe (Matrix.map A (MonoidAlgebra.mapDomain
     (DFunLike.coe f)) i j).coeff g ≠ 0 → g ∈ DFunLike.coe f '' s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ qi3
      have q16 := @_root_.OAI.NumberTheory.ShaFiniteness.Op.rename._proof_1 S K G qi1 H (DFunLike.coe f) A
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage)
        (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run i))) (g : G), DFunLike.coe (q8 (q13.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q15
        (@Rep.reidx _ _ _ A q8 q9 q13)) :); have q18 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K H)) (opObj S K H) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (Op.rename (DFunLike.coe f) A) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run i))⟩) (fun i => Matrix.map (q8 (q13.run i)) (MonoidAlgebra.mapDomain (DFunLike.coe f))) q15 q17 :);
        have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : H), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ DFunLike.coe f '' s) _ _ q18 :); have q21 := (Transfer.finish (Supported (Op.rename (DFunLike.coe f) A)
        (DFunLike.coe f '' s)) _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q14 q20)) :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q22 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
      exact Transfer.doneClose _ _ q26); rename_i qc1 _; clear S qc1 A rename h; intro S A h)
  intro i j g hg
  classical
  change ((A i j).coeff.mapDomain f) g ≠ 0 at hg
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.mpr hg))
  exact ⟨_, h i j x (Finsupp.mem_support_iff.mp hx), rfl⟩

theorem FiniteSupport.rename (h : A.FiniteSupport) : (rename f A).FiniteSupport := by
  obtain ⟨_, hs, h⟩ := h
  exact ⟨_, hs.image f, h.rename f⟩

variable {f}

theorem coeff_rename (hf : Function.Injective f) (A : Op S K G) (i j : S) (g : Hy G) :
    (rename f A).coeff i j (Transfer.Prog.read ((_ : PUnit.{1}) × G) (fun ρ => H) (fun ρ => DFunLike.coe f (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => G) (fixed G) Transfer.Prog.empty g) (fixed H) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _ _ qi2
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → G) (q3 : Rep q1 g q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => H) (fun ρ => DFunLike.coe f ρ.2) _ (fixed H) _ q4 (@Transfer.tr_std q1 Type H) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type G) q6 :)
                                exact Transfer.doneClose _ _ q8))) = A.coeff i j g := by
  (suffices q0 : ∀ {S : Type} (A : Matrix S S (MonoidAlgebra K G)) (i j : S) (g : G), DFunLike.coe (Matrix.map A (MonoidAlgebra.mapDomain (DFunLike.coe f)) i j).coeff (DFunLike.coe f g) = DFunLike.coe (A i j).coeff g from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ qi3
      have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → G) (q20 : Rep q18 g q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q19 (@Transfer.Prog.models_empty q18) q20 :);
        have q22 := (Transfer.Prog.fits _ (fun ρ => H) (fun ρ => DFunLike.coe f ρ.2) _ (fixed H) _ q21 (@Transfer.tr_std q18 Type H) :); (Transfer.doneBase q18 _ q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type G) q23 :)
      have q26 := Transfer.doneClose _ _ q25
      let q27 := Transfer.Prog.read ((_ : PUnit.{1}) × G) (fun ρ => H) (fun ρ => DFunLike.coe f ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => G) (fixed G) Transfer.Prog.empty g) (fixed H) q26
      have q28 := @coeff._proof_1 S K H qi1 (rename (DFunLike.coe f) A) i j q27
      have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q52 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q50 := (fun (q10 : Reidx q7.stage)
        (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q48 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run i)))) (q15 : Rep q13.stage j q14) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H (DFunLike.coe f) A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q29 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q10) q13)) :);
        have q31 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K H)) (opObj S K H) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S)
        (rename (DFunLike.coe f) A) (fun i => ⟨PUnit.unit, q2 (q7.run (q10.run (q13.run i)))⟩) (fun i => Matrix.map (q8 (q10.run (q13.run i))) (MonoidAlgebra.mapDomain (DFunLike.coe f))) q29 q30 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) S _ i _ (fun i => q11 (q13.run i)) q31 (Rep.reidx q12 q13) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q32 q15 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q10.run (q13.run i))) q29 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q10) q13) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q11
        (q13.run i)) q36 (Rep.reidx q12 q13) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q37 q15 :); have q46 := (fun (q16 : ShelfModel.Sample → G) (q17 : Rep q13.stage g q16) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => H) (fixed H) _ q27 _ (fun i => DFunLike.coe f (q16 i)) q33
        (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q16 q38 q17 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q39 :);
        have q41 := (Transfer.tr_eq _ _ (coeff (rename (DFunLike.coe f) A) i j q27) (coeff A i j g) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q35) q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run
        (q13.run q42)))) (q8 (q10.run (q13.run q42))) (q11 (q13.run q42)) (q14 q42) (q16 q42) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q13.stage Type G) q46 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q48 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q50 :) :); (Transfer.discharge _ _
        (opObj S K G) _ _ q6 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :)
      exact Transfer.doneClose _ _ q55); rename_i qc1 _; clear S qc1 coeff_rename A i j g; intro S A i j g)
  exact Finsupp.mapDomain_apply hf _ _

theorem rename_from (hf : Function.Injective f) (A : Op S K G) : (rename f A).From A := by
  (suffices q0 : ∀ {S : Type} (A : Matrix S S (MonoidAlgebra K G)) (i j : S) (g : H), DFunLike.coe (Matrix.map A (MonoidAlgebra.mapDomain (DFunLike.coe f)) i j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (Matrix.map A (MonoidAlgebra.mapDomain
     (DFunLike.coe f)) i j).coeff g = DFunLike.coe (A i' j').coeff g' from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ qi3
      let q22 := rename (DFunLike.coe f) A
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q75 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q70 := (fun (q10 : Obj.El S)
        (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run i))) (q13 : Rep q11.stage q10 q12) => have q68 := (fun (q14 : Obj.El S) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run
        (q15.run i)))) (q17 : Rep q15.stage q14 q16) => have q66 := (fun (q18 : Hy H) (q19 : Reidx q15.stage) (q20 : ShelfModel.Sample → H) (q21 : Rep q19.stage q18 q20) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q11) q15) q19 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q11.run (q15.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :);
        have q25 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q11) q15) q19 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q11.run (q15.run
        (q19.run i)))) q24 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H (DFunLike.coe f) A) _ q26 :); have q28 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K H)) (opObj S K H) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q22 (fun i => ⟨PUnit.unit, q2 (q7.run (q11.run (q15.run (q19.run i))))⟩) (fun i => Matrix.map (q8
        (q11.run (q15.run (q19.run i)))) (MonoidAlgebra.mapDomain (DFunLike.coe f))) q24 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q10 _ (fun i => q12 (q15.run (q19.run i))) q28 (Rep.reidx
        (Rep.reidx q13 q15) q19) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q14 _ (fun i => q16 (q19.run i)) q29 (Rep.reidx q17 q19) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => H)
        (fixed H) _ q18 _ q20 q30 q21 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K H qi1 q22 q10 q14 q18) _ q31 :); have q33 := (Transfer.tr_eq _ _ (coeff q22 q10 q14 q18) _ _ _ q32
        (@Transfer.tr_std q19.stage K 0) :); have q64 := (fun (q34 : Obj.El S) (q35 : Reidx q19.stage) (q36 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q15.run (q19.run (q35.run i)))))) (q37 : Rep q35.stage q34 q36) => have q62 := (fun
        (q38 : Obj.El S) (q39 : Reidx q35.stage) (q40 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q15.run (q19.run (q35.run (q39.run i))))))) (q41 : Rep q39.stage q38 q40) => have q60 := (fun (q42 : Hy G) (q43 : Reidx q39.stage)
        (q44 : ShelfModel.Sample → G) (q45 : Rep q43.stage q42 q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q11.run (q15.run (q19.run (q35.run (q39.run
        (q43.run i)))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q23 q35) q39) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q11.run (q15.run (q19.run (q35.run (q39.run (q43.run i))))))) q46 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ q25 q35) q39) q43) :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 S K G qi1 H (DFunLike.coe f) A) _ q47 :); have q49 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K H))
        (opObj S K H) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q22 (fun i => ⟨PUnit.unit, q2 (q7.run (q11.run (q15.run (q19.run (q35.run (q39.run (q43.run i)))))))⟩) (fun i => Matrix.map
        (q8 (q11.run (q15.run (q19.run (q35.run (q39.run (q43.run i))))))) (MonoidAlgebra.mapDomain (DFunLike.coe f))) q46 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q10 _ (fun i => q12 (q15.run (q19.run (q35.run
        (q39.run (q43.run i)))))) q49 (@Rep.reidx _ S _ q10 _ (@Rep.reidx _ S _ q10 _ (@Rep.reidx _ S _ q10 _ (Rep.reidx (Rep.reidx q13 q15) q19) q35) q39) q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q14 _
        (fun i => q16 (q19.run (q35.run (q39.run (q43.run i))))) q50 (@Rep.reidx _ S _ q14 _ (@Rep.reidx _ S _ q14 _ (@Rep.reidx _ S _ q14 _ (Rep.reidx q17 q19) q35) q39) q43) :); have q52 := (Rep.reidx (Rep.reidx
        (Rep.reidx q21 q35) q39) q43 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => H) (fixed H) _ q18 _ (fun i => q20 (q35.run (q39.run (q43.run i)))) q51 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K H qi1 q22 q10 q14 q18) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q34 _ (fun i => q36 (q39.run (q43.run i))) q47 (@Rep.reidx _ S _ q34 _ (@Rep.reidx _ S _ q34 q36 q37 q39) q43) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q38 _ (fun i => q40 (q43.run i)) q55 (Rep.reidx q41 q43) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q42 _ q44 q56 q45 :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q34 q38 q42) _ q57 :); (Transfer.tr_eq _ _ (coeff q22 q10 q14 q18) (coeff A q34 q38 q42) _ _ q54 q58 :) :); (@Transfer.tr_ex q39.stage (fixed G) (fun i => G)
        (fun g' => coeff q22 q10 q14 q18 = coeff A q34 q38 g') (fun i g' => DFunLike.coe (Matrix.map (q8 (q11.run (q15.run (q19.run (q35.run (q39.run i)))))) (MonoidAlgebra.mapDomain (DFunLike.coe f)) (q12 (q15.run (q19.run (q35.run
        (q39.run i))))) (q16 (q19.run (q35.run (q39.run i))))).coeff (q20 (q35.run (q39.run i))) = DFunLike.coe (q8 (q11.run (q15.run (q19.run (q35.run (q39.run i))))) (q36 (q39.run i)) (q40 i)).coeff g')
        (@Transfer.tr_std q39.stage Type G) q60 :) :); (Transfer.tr_ex _ _ (fun j' => ∃ g', coeff q22 q10 q14 q18 = coeff A q34 j' g') (fun i j' => ∃ g', DFunLike.coe (Matrix.map (q8 (q11.run (q15.run (q19.run (q35.run i)))))
        (MonoidAlgebra.mapDomain (DFunLike.coe f)) (q12 (q15.run (q19.run (q35.run i)))) (q16 (q19.run (q35.run i)))).coeff (q20 (q35.run i)) = DFunLike.coe (q8 (q11.run (q15.run (q19.run (q35.run i)))) (q36 i) j').coeff g')
        (@Rep.reidx _ _ _ S _ q23 q35) q62 :) :); have q65 := (Transfer.tr_ex _ _ (fun i' => ∃ j' g', coeff q22 q10 q14 q18 = coeff A i' j' g') (fun i i' => ∃ j' g', DFunLike.coe (Matrix.map (q8 (q11.run (q15.run (q19.run i))))
        (MonoidAlgebra.mapDomain (DFunLike.coe f)) (q12 (q15.run (q19.run i))) (q16 (q19.run i))).coeff (q20 i) = DFunLike.coe (q8 (q11.run (q15.run (q19.run i))) i' j').coeff g') q23 q64 :); (Transfer.tr_or _ _ _ _ q33 q65 :) :);
        (Transfer.tr_all _ _ (fun g => coeff q22 q10 q14 g = 0 ∨ ∃ i' j' g', coeff q22 q10 q14 g = coeff A i' j' g') (fun i g => DFunLike.coe (Matrix.map (q8 (q11.run (q15.run i))) (MonoidAlgebra.mapDomain (DFunLike.coe f)) (q12
        (q15.run i)) (q16 i)).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (Matrix.map (q8 (q11.run (q15.run i))) (MonoidAlgebra.mapDomain (DFunLike.coe f)) (q12 (q15.run i)) (q16 i)).coeff g = DFunLike.coe (q8 (q11.run
        (q15.run i)) i' j').coeff g') (@Transfer.tr_std q15.stage Type H) q66 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy H), coeff q22 q10 j g = 0 ∨ ∃ i' j' g', coeff q22 q10 j g = coeff A i' j' g') (fun i j => ∀ (g : H), DFunLike.coe
        (Matrix.map (q8 (q11.run i)) (MonoidAlgebra.mapDomain (DFunLike.coe f)) (q12 i) j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (Matrix.map (q8 (q11.run i)) (MonoidAlgebra.mapDomain (DFunLike.coe f)) (q12 i) j).coeff g = DFunLike.coe (q8
        (q11.run i) i' j').coeff g') (Rep.reidx (Rep.reidx q3 q7) q11) q68 :) :); have q71 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy H), coeff q22 i j g = 0 ∨ ∃ i' j' g', coeff q22 i j g = coeff A i' j' g') (fun i i_1 =>
        ∀ (j : q2 (q7.run i)) (g : H), DFunLike.coe (Matrix.map (q8 i) (MonoidAlgebra.mapDomain (DFunLike.coe f)) i_1 j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (Matrix.map (q8 i) (MonoidAlgebra.mapDomain
        (DFunLike.coe f)) i_1 j).coeff g = DFunLike.coe (q8 i i' j').coeff g') (Rep.reidx q3 q7) q70 :); have q73 := (fun (q72 : ShelfModel.Sample) => @q0 (q2 (q7.run q72)) (q8 q72) :); (Transfer.doneBase q7.stage _ (Transfer.finish
        (From q22 A) _ q71 q73) :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :)
      exact Transfer.doneClose _ _ q78); rename_i qc1 _; clear S qc1 rename_from A; intro S A)
  intro i j g
  by_cases hg : g ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hg
    exact Or.inr ⟨i,j,x,Finsupp.mapDomain_apply hf _ _⟩
  · exact Or.inl (Finsupp.mapDomain_of_notMem_range _ _ hg)

theorem from_rename (hf : Function.Injective f) (A : Op S K G) : A.From (rename f A) :=
  fun i j g => Or.inr ⟨_, _, _, (coeff_rename hf A i j g).symm⟩

theorem IntegralAt.rename {p : Nat.Primes} {v : FinEmb K p}
    (h : A.IntegralAt v) (hf : Function.Injective f) : (rename f A).IntegralAt v :=
  (rename_from hf A).integralAt h

variable [NumberField K] {n : ℕˢ}

theorem cost_rename (hf : Function.Injective f) (A : Op S K G) :
    (rename f A).cost n = A.cost n := by
  rw [cost, cost, (rename_from hf A).logHouse_le.antisymm (from_rename hf A).logHouse_le]

theorem Good.rename (h : A.Good n) (hf : Function.Injective f) : (rename f A).Good n :=
  (rename_from hf A).good (h.supp.rename f) h

theorem Rat.rename (h : A.Rat n) (hf : Function.Injective f) : (rename f A).Rat n := by
  obtain ⟨x, hx, hg, k⟩ := h
  exact ⟨x, hx, by simpa using hg.rename hf, by simpa [rename_mul] using k.rename hf⟩

end OAI.NumberTheory.ShaFiniteness.Op
