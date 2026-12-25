-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Op.Algebra

/-! # Gate support -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

open scoped Pointwise
variable {s t : Set G}

@[simp] theorem supported_zero (s : Set G) : (0 : Op S K G).Supported s := by
  (suffices q0 : ∀ {x8 : Type}, ∀ (i : x8), ∀ (j : x8), ∀ (g : G), (@Ne K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@OfNat.ofNat (Matrix x8 x8 (MonoidAlgebra K G)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x8 x8
     (MonoidAlgebra K G)) (@Matrix.zero x8 x8 (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero (MonoidAlgebra K G) (@AddMonoid.toAddZeroClass
     (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid))))) i j)) g) 0) → g ∈ s from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q5 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ q5 _ (@Transfer.Prog.models_push q1 _ _ _ _ S _ q2 q4 q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ 0 _ (fun i => 0) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q7 :); have q10 := (Transfer.finish (@Supported S K G _ 0 s) _ q8
        (fun (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q11 :)
      exact Transfer.doneClose _ _ q13); rename_i qi3; clear S qi3 supported_zero; intro S); simp

theorem Supported.mono (h : A.Supported s) (k : s ⊆ t) : A.Supported t := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g ≠ 0 → g ∈ s) → ∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g ≠ 0 → g ∈ t from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q11 :); have q20 := (fun (q13 : Reidx q7.stage)
        (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run i))) (g : G), DFunLike.coe (q8 (q13.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8
        (q13.run i)) q15 (@Rep.reidx _ _ _ A q8 q9 q13) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ t) _ _ q16 :); have q19 := (Transfer.finish
        (Supported A t) _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q14 q18)) :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q20 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
      exact Transfer.doneClose _ _ q24); rename_i qc0; clear S qc0 A mono h; intro S A h); exact fun _ _ _ he => k (h _ _ _ he)

theorem Supported.add (h : A.Supported s) (k : B.Supported s) : (A+B).Supported s := by
  (suffices q0 : ∀ {x12 : Type}, ∀ {x13 : Matrix x12 x12 (MonoidAlgebra K G)}, (∀ (i j : x12) (g : G), DFunLike.coe (x13 i j).coeff g ≠ 0 → g ∈ s) → ∀ {x15 : Matrix x12 x12 (MonoidAlgebra K G)}, (∀ (i j : x12) (g : G), DFunLike.coe
     (x15 i j).coeff g ≠ 0 → g ∈ s) → ∀ (i : x12), ∀ (j : x12), ∀ (g : G), (@Ne K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HAdd.hAdd (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G))
     (Matrix x12 x12 (MonoidAlgebra K G)) (@instHAdd (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.add x12 x12 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G)
     (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))))))) x13 x15 i j)) g) 0) → g ∈ s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q28 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd A B
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q43 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q13 :); have q42 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run i))) (g : G), DFunLike.coe (q9
        (q15.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) q17 (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q18 :); have q41 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run (q20.run i)))) (q2 (q8.run (q15.run (q20.run i)))) (MonoidAlgebra K G))
        (q22 : Rep q20.stage B q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ B _ q21 q23 q22 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q24 :); have q40 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run (q20.run (q26.run i))))) (g : G), DFunLike.coe (q21
        (q26.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run
        (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run (q26.run i))))) q30 q29 :); have q32 := (Rep.reidx
        (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q15) q20) q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q9 (q15.run (q20.run
        (q26.run i)))) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q21 (q26.run i)) q33 (@Rep.reidx _ q11 _ B q21 q22 q26) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ (A + B) _ (fun i => q9 (q15.run (q20.run (q26.run i))) + q21 (q26.run i)) q30 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q34) :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q16 (q20.run (q26.run q37))) (q27 q37) :);
        (Transfer.doneBase q26.stage _ (Transfer.finish (Supported (A + B) s) _ q36 q38) :) :); (Transfer.dischargeProof _ _ _ k _ q25 q40 :) :); (Transfer.discharge _ _ q11 _ _ q19 q41 :) :);
        (Transfer.dischargeProof _ _ _ h _ q14 q42 :) :); (Transfer.discharge _ _ q11 _ _ q7 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
      exact Transfer.doneClose _ _ q46); rename_i qc0; clear S qc0 A B add h k; intro S A h B k)
  intro i j g
  contrapose!
  intro hg
  have ha := not_imp_comm.mp (h i j g) hg
  have hb := not_imp_comm.mp (k i j g) hg
  simp_all

theorem Supported.neg (h : A.Supported s) : (-A).Supported s := by
  (suffices q0 : ∀ {x10 : Type}, ∀ {x11 : Matrix x10 x10 (MonoidAlgebra K G)}, (∀ (i j : x10) (g : G), DFunLike.coe (x11 i j).coeff g ≠ 0 → g ∈ s) → ∀ (i : x10), ∀ (j : x10), ∀ (g : G), (@Ne K (@DFunLike.coe (G →₀ K) G (fun x => K) _
     (@MonoidAlgebra.coeff K G _ (@Neg.neg (Matrix x10 x10 (MonoidAlgebra K G)) (@Matrix.neg x10 x10 (MonoidAlgebra K G) (@NegZeroClass.toNeg (MonoidAlgebra K G) (@SubNegZeroMonoid.toNegZeroClass (MonoidAlgebra K G)
     (@SubtractionMonoid.toSubNegZeroMonoid (MonoidAlgebra K G) (@SubtractionCommMonoid.toSubtractionMonoid (MonoidAlgebra K G) (@AddCommGroup.toDivisionAddCommMonoid (MonoidAlgebra K G) (@Ring.toAddCommGroup
     (MonoidAlgebra K G) _))))))) x11 i j)) g) 0) → g ∈ s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q16 := @HMatrix.instNegEl._proof_1 S S (MonoidAlgebra K G) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg A
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage)
        (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run i))) (g : G), DFunLike.coe (q8 (q13.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _
        (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q15 (Rep.reidx (Rep.reidx q3 q7) q13)) (@Rep.reidx _ _ _ A q8 q9 q13)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (-A) _
        (fun i => -q8 (q13.run i)) q15 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q18 :); have q21 := (Transfer.finish (Supported (-A) s) _ q19 (fun
        (q20 : ShelfModel.Sample) => q0 (q14 q20)) :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q22 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
      exact Transfer.doneClose _ _ q26); rename_i qc0; clear S qc0 A neg h; intro S A h); simpa

theorem Supported.sub (h : A.Supported s) (k : B.Supported s) : (A-B).Supported s := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Supported.scalar_mul (h : A.Supported s) (x : Hy K) : (scalar x * A).Supported s := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Matrix x11 x11 (MonoidAlgebra K G)}, (∀ (i j : x11) (g : G), DFunLike.coe
     (x12 i j).coeff g ≠ 0 → g ∈ s) → ∀ (capture : Fintype x11), ∀ (x15 : DecidableEq x11), ∀ (x16 : K), ∀ (i : x11), ∀ (j : x11), ∀ (g : G), (@Ne K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul
     (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x11 x11 x11 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G)
     (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal fun x =>
     MonoidAlgebra.single 1 x16) x12 i j)) g) 0) → g ∈ s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q26 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (scalar x) A
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q49 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ q9 q11 q10 :); have q13 := (Transfer.Prog.tr_readProp _
        (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q12 :); have q48 := (fun (q14 : Reidx q8.stage) (q15 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q14.run i))) (g : G), DFunLike.coe (q9
        (q14.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q46 := (fun (q16 : Reidx q14.stage) (q17 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q14.run (q16.run i))))) (q18 : Rep q16.stage (I := FintObj S) (α := fun
        (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q14.run (q16.run i))))) idxFin q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q14.run (q16.run i))))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q19 :); have q45 := (fun (q21 : Reidx q16.stage)
        (q22 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q14.run (q16.run (q21.run i)))))) (q23 : Rep q21.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run (q14.run (q16.run
        (q21.run i)))))) idxDec q22) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q16) q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q14.run (q16.run
        (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q14.run (q16.run (q21.run i))))) q28 q27 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q14.run (q16.run (q21.run i))))) q29 q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i =>
        q17 (q21.run i)) q30 (@Rep.reidx _ _ _ _ q17 q18 q21) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q22 q28 q23 :); have q43 := (fun (q24 : ShelfModel.Sample → K)
        (q25 : Rep q21.stage x q24) => have q33 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q24 q32 q25 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ q33 :);
        have q35 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (scalar x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q16.run (q21.run i))))⟩, q2 (q8.run (q14.run (q16.run (q21.run i))))⟩, q2 (q8.run
        (q14.run (q16.run (q21.run i))))⟩, q17 (q21.run i)⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q24 i)) q31 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))
        (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q9 (q14.run (q16.run (q21.run i)))) q35 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q9 q10 q14) q16) q21) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (scalar x * A) _ (fun i => (Matrix.diagonal fun x => MonoidAlgebra.single 1 (q24 i)) * q9 (q14.run (q16.run (q21.run i)))) q28 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q36) :);
        have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => q0 (q15 (q16.run (q21.run q39))) (q17 (q21.run q39))
        (q22 q39) (q24 q39) :); have q42 := (Transfer.finish (Supported (scalar x * A) s) _ q38 q41 :); (Transfer.doneBase q21.stage _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type K) q43 :) :);
        (Transfer.discharge _ _ (DecEqObj S) _ _ q20 q45 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q14))) q46 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q48 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q7 q49 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
      exact Transfer.doneClose _ _ q52); rename_i qc0; clear S qc0 A scalar_mul h x; intro S A h capture capture x)
  intro i j g
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul]
  exact fun he => h i j g (right_ne_zero_of_mul he)

theorem Supported.mul (h : A.Supported s) (k : B.Supported t) : (A*B).Supported (s*t) := by
  (suffices q0 : ∀ {x13 : Type}, ∀ {x14 : Matrix x13 x13 (MonoidAlgebra K G)}, (∀ (i j : x13) (g : G), DFunLike.coe (x14 i j).coeff g ≠ 0 → g ∈ s) → ∀ {x16 : Matrix x13 x13 (MonoidAlgebra K G)}, (∀ (i j : x13) (g : G), DFunLike.coe
     (x16 i j).coeff g ≠ 0 → g ∈ t) → ∀ (capture : Fintype x13), ∀ (i : x13), ∀ (j : x13), ∀ (g : G), (@Ne K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G))
     (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G)
     (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x14 x16 i j)) g) 0) → g ∈ s * t from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q31 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q51 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q13 :); have q50 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run i))) (g : G), DFunLike.coe (q9
        (q15.run i) i_1 j).coeff g ≠ 0 → g ∈ s) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) q17 (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q18 :); have q49 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run (q20.run i)))) (q2 (q8.run (q15.run (q20.run i)))) (MonoidAlgebra K G))
        (q22 : Rep q20.stage B q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ B _ q21 q23 q22 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ t) _ _ q24 :); have q48 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run (q20.run (q26.run i))))) (g : G), DFunLike.coe (q21
        (q26.run i) i_1 j).coeff g ≠ 0 → g ∈ t) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) q26 :); have q46 := (fun (q28 : Reidx q26.stage) (q29 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q15.run
        (q20.run (q26.run (q28.run i))))))) (q30 : Rep q28.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q15.run (q20.run (q26.run (q28.run i))))))) idxFin q29) => have q32 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run (q26.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q20) q26) q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run (q26.run (q28.run i)))))) q32 (Rep.reidx q33 q28) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run (q26.run (q28.run i)))))) q34 (Rep.reidx q33 q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj S) _ idxFin _ q29 q35 q30 :); have q37 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q15) q20) q26) q28 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q9 (q15.run (q20.run (q26.run (q28.run i))))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q21 (q26.run (q28.run i))) q38 (@Rep.reidx _ q11 _ B _ (@Rep.reidx _ q11 _ B q21 q22 q26) q28) :); have q40 := (@Transfer.Prog.models_push q28.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (A * B) (fun i => ⟨PUnit.unit, q2 (q8.run (q15.run (q20.run (q26.run
        (q28.run i)))))⟩) (fun i => q9 (q15.run (q20.run (q26.run (q28.run i)))) * q21 (q26.run (q28.run i))) q32 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q39) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s * t) _ _ q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => q0 (q16 (q20.run (q26.run (q28.run q42)))) (q27 (q28.run q42)) (q29 q42) :); have q45 := (Transfer.finish (Supported
        (A * B) (s * t)) _ q41 q44 :); (Transfer.doneBase q28.stage _ q45 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) q26))) q46 :) :); (Transfer.dischargeProof _ _ _ k _ q25 q48 :) :); (Transfer.discharge _ _ q11 _ _ q19 q49 :) :);
        (Transfer.dischargeProof _ _ _ h _ q14 q50 :) :); (Transfer.discharge _ _ q11 _ _ q7 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
      exact Transfer.doneClose _ _ q54); rename_i qc0; clear S qc0 A B mul h k; intro S A h B k capture)
  intro i j g he
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨l, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum] at he
  obtain ⟨g', _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨_, h _ _ _ (left_ne_zero_of_mul he), _, k _ _ _ (right_ne_zero_of_mul he),
    mul_inv_cancel_left _ _⟩

@[simp] theorem supported_gate (g : G) : (gate g : Op S K G).Supported {g} := by
  (suffices q0 : ∀ {S : Type} (capture : DecidableEq S) (i j : S) (g_1 : G), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (Matrix.diagonal (fun (x : S) => MonoidAlgebra.single g (OfNat.ofNat
     (nat_lit 1))) i j)) g_1 ≠ OfNat.ofNat (nat_lit 0) → Membership.mem (γ := Set G) {g} g_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q8 :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (gate g) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single g 1) q7 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) => ∀ (i j : ρ.1.2) (g_1 : G), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (ρ.2 i j)) g_1 ≠ OfNat.ofNat (nat_lit 0) → Membership.mem
        (γ := Set G) {g} g_1) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); have q14 := (Transfer.finish (Supported (S := S) (K := K) (gate g) {g}) _ q11 q13 :);
        (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q15 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
      exact Transfer.doneClose _ _ q19); rename_i qc0; clear S qc0 supported_gate; intro S capture)
  intro i j h
  classical
  by_cases e : i = j <;> simp [e, Finsupp.single_apply]
  exact Eq.symm

theorem Pure.supp (h : A.Pure) : A.FiniteSupport := ⟨{1}, Set.finite_singleton _, h⟩

theorem pure_iff : A.Pure ↔ ∀ i j g, g ≠ 1 → A.coeff i j g = 0 := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (β := fun (x : G) => K) (A i j).coeff g ≠ OfNat.ofNat (nat_lit 0) → Membership.mem
     (γ := Set G) {OfNat.ofNat (nat_lit 1)} g) ↔ ∀ (i j : S) (g : G), ¬g = OfNat.ofNat (nat_lit 1) → DFunLike.coe (β := fun (x : G) => K) (A i j).coeff g = OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q43 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (ρ.2 i j)) g ≠ OfNat.ofNat (nat_lit 0) → Membership.mem
        (γ := Set G) {OfNat.ofNat (nat_lit 1)} g) _ _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q7)) q9) :);
        have q38 := (fun (q11 : Obj.El S) (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → q2 (q7.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q36 := (fun (q15 : Obj.El S) (q16 : Reidx q12.stage)
        (q17 : (i : ShelfModel.Sample) → q2 (q7.run (q12.run (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q34 := (fun (q19 : Hy G) (q20 : Reidx q16.stage) (q21 : ShelfModel.Sample → G) (q22 : Rep q20.stage q19 q21) =>
        have q23 := (Transfer.tr_eq _ _ _ _ _ _ q22 (@Transfer.tr_std q20.stage G 1) :); have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q12.run (q16.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q12) q16) q20 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q12.run (q16.run (q20.run i)))) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q11 _
        (fun i => q13 (q16.run (q20.run i))) q27 (Rep.reidx (Rep.reidx q14 q16) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q15 _ (fun i => q17 (q20.run i)) q28 (Rep.reidx q18 q20) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q19 _ q21 q29 q22 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q11 q15 q19) _ q30 :); have q32 := (Transfer.tr_eq _ _
        (coeff A q11 q15 q19) _ _ _ q31 (@Transfer.tr_std q20.stage K 0) :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q23) q32 :) :); (Transfer.tr_all _ _ (fun g => g ≠ 1 → coeff A q11 q15 g = 0) (fun i g => ¬g = 1 → DFunLike.coe (q8
        (q12.run (q16.run i)) (q13 (q16.run i)) (q17 i)).coeff g = 0) (@Transfer.tr_std q16.stage Type G) q34 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), g ≠ 1 → coeff A q11 j g = 0) (fun i j => ∀ (g : G), ¬g = 1 → DFunLike.coe (q8
        (q12.run i) (q13 i) j).coeff g = 0) (Rep.reidx (Rep.reidx q3 q7) q12) q36 :) :); have q39 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), g ≠ 1 → coeff A i j g = 0) (fun i i_1 => ∀ (j : q2 (q7.run i))
        (g : G), ¬g = 1 → DFunLike.coe (q8 i i_1 j).coeff g = 0) (Rep.reidx q3 q7) q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => @q0 (q2 (q7.run q40)) (q8 q40) :); have q42 := (Transfer.finish _ _ (Transfer.tr_iff
        (Pure A) _ _ _ q10 q39) q41 :); (Transfer.doneBase q7.stage _ q42 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
      exact Transfer.doneClose _ _ q46); rename_i qc0; clear S qc0 A pure_iff; intro S A)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => not_imp_comm

theorem Pure.ofMatrix_matrix (h : A.Pure) : ofMatrix A.matrix = A := by
  apply ext; intro i j g
  by_cases e : 1 = g
  · subst g; simp [coeff_ofMatrix, matrix_apply]
  · simp [coeff_ofMatrix, e, pure_iff.mp h i j g (Ne.symm e)]

theorem Pure.commute (h : A.Pure) (g : G) : Commute A (gate g) := by
  rw [←h.ofMatrix_matrix]; exact ofMatrix_commute ..

@[simp] theorem pure_zero : (0 : Op S K G).Pure := supported_zero _
@[simp] theorem pure_one : (1 : Op S K G).Pure := by rw [←gate_one]; exact supported_gate _
@[simp] theorem pure_scalar (x : Hy K) : (scalar x : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_scalar, Ne.symm h]
@[simp] theorem pure_mask (f : IPred S) : (mask f : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_mask, Ne.symm h]
@[simp] theorem pure_ofMatrix (M : HMatrix S S K) : (ofMatrix M : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_ofMatrix, Ne.symm h]

theorem Scalar.pure (h : A.Scalar) : A.Pure := by obtain ⟨_, rfl⟩ := h; exact pure_scalar _
theorem Pure.add (h : A.Pure) (k : B.Pure) : (A+B).Pure := Supported.add h k
theorem Pure.neg (h : A.Pure) : (-A).Pure := Supported.neg h
theorem Pure.sub (h : A.Pure) (k : B.Pure) : (A-B).Pure := Supported.sub h k
theorem Pure.mul (h : A.Pure) (k : B.Pure) : (A*B).Pure := by
  simpa [Pure] using Supported.mul h k

theorem Pure.matrix_mul (h : A.Pure) (k : B.Pure) : (A * B).matrix = A.matrix * B.matrix := by
  rw [←h.ofMatrix_matrix, ←k.ofMatrix_matrix, ←ofMatrix_mul]
  simp

theorem FiniteSupport.add (h : A.FiniteSupport) (k : B.FiniteSupport) : (A+B).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; obtain ⟨t, ht, hb⟩ := k
  exact ⟨_, hs.union ht, (ha.mono Set.subset_union_left).add (hb.mono Set.subset_union_right)⟩

theorem FiniteSupport.neg (h : A.FiniteSupport) : (-A).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; exact ⟨s, hs, ha.neg⟩

theorem FiniteSupport.sub (h : A.FiniteSupport) (k : B.FiniteSupport) : (A-B).FiniteSupport := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem FiniteSupport.mul (h : A.FiniteSupport) (k : B.FiniteSupport) : (A*B).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; obtain ⟨t, ht, hb⟩ := k
  exact ⟨_, hs.mul ht, ha.mul hb⟩

theorem finiteSupport_gate (g : G) : (gate g : Op S K G).FiniteSupport :=
  ⟨_, Set.finite_singleton _, supported_gate g⟩

def piece (A : Op S K G) (g : G) : Op S K G :=
  ofMatrix (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (fun ρ => Matrix.map (delta% ρ.2) fun a =>
    DFunLike.coe a.coeff g) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) A) (HMatrix S S K) (by
               (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 _ _ _
                have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                  (MonoidAlgebra K G)) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) =>
                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                  (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q11 :);
                  have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
                  (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (fun ρ => Matrix.map ρ.2 fun a => DFunLike.coe a.coeff g) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (HMatrix S S K) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :);
                  (Transfer.discharge _ _ (opObj S K G) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
                exact Transfer.doneClose _ _ q18)))

@[simp] theorem pure_piece (A : Op S K G) (g : G) : (A.piece g).Pure := pure_ofMatrix _

open Classical

theorem coeff_piece (A : Op S K G) (g : G) (i j : S) (h : Hy G) :
    (A.piece g).coeff i j h = if 1 = h then A.coeff i j (std g) else 0 := by
  rw [piece, coeff_ofMatrix]; congr 1; (suffices q0 : ∀ {S : Type} (A : Matrix S S (MonoidAlgebra K G)) (i j : S), Matrix.map A (fun a => DFunLike.coe a.coeff g) i j = DFunLike.coe (A i j).coeff g from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _ _
                                           let q4 := GermKit.U.standard Type
                                           let q11 := opObj S K G
                                           let q18 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A
                                           have q36 := fun (q19 : ShelfModel.Stage) => have q34 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 S q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q20
                                             (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                             (MonoidAlgebra K G)) _ _ q23 :); have q33 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → Matrix (q20 (q25.run i)) (q20 (q25.run i)) (MonoidAlgebra K G)) (q27 : Rep q25.stage A q26) =>
                                             have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :);
                                             have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q20 (q25.run i)) q28 (Rep.reidx q21 q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             Matrix ρ.1.2 ρ.2 K) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q26 q28 q27 :); have q32 := (@Transfer.Prog.fits q25.stage
                                             ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (fun ρ => Matrix.map ρ.2 fun a => DFunLike.coe a.coeff g) q18 (HMatrix S S K) (fun i =>
                                             ⟨⟨PUnit.unit, q20 (q25.run i)⟩, q26 i⟩) q31 q30 :); (Transfer.doneBase q25.stage _ q32 :) :); (Transfer.discharge _ _ q11 _ _ q24 q33 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q34 :)
                                           have q37 := Transfer.doneClose _ _ q36
                                           let q38 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (fun ρ => Matrix.map ρ.2 fun a => DFunLike.coe a.coeff g) q18
                                             (HMatrix S S K) q37
                                           have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                             (MonoidAlgebra K G)) _ _ q6 :); have q60 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) =>
                                             have q58 := (fun (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage i q13) => have q56 := (fun (q15 : Reidx q12.stage)
                                             (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q15.run i)))) (q17 : Rep q15.stage j q16) => have q39 := (Transfer.Prog.rep_read _ _ _ _ _ q37 _
                                             (@Transfer.Prog.models_push _ _ _ q11 _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q3 q8) q12) q15))
                                             (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q12) q15)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q15.run i))))
                                             (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q15) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run
                                             (q15.run i)))) q40 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q15) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 K) (HMatrix S S K) _ q38 _ (fun i => Matrix.map (q9
                                             (q12.run (q15.run i))) fun a => DFunLike.coe a.coeff g) q41 q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q13 (q15.run i)) q42 (Rep.reidx q14 q15) :);
                                             have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q16 q43 q17 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 S S K q38 i j) _ q44 :);
                                             have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q12.run (q15.run i))) q40 (@Rep.reidx _ q11 _ A _
                                             (@Rep.reidx _ q11 _ A q9 q10 q12) q15) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q13 (q15.run i)) q46 (Rep.reidx q14 q15) :);
                                             have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q16 q47 q17 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ (std g) _ (fun i => g) q48
                                             (@Transfer.tr_std q15.stage G g) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j (std g)) _ q49 :); have q51 := (Transfer.tr_eq _ _ (HMatrix.entry q38 i j)
                                             (coeff A i j (std g)) _ _ q45 q50 :); have q54 := (fun (q52 : ShelfModel.Sample) => @q0 (q2 (q8.run (q12.run (q15.run q52)))) (q9 (q12.run (q15.run q52))) (q13 (q15.run q52)) (q16 q52) :);
                                             (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q51 q54) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q12) q56 :) :); (Transfer.discharge _ _ _ _ _
                                             (Rep.reidx q3 q8) q58 :) :); (Transfer.discharge _ _ q11 _ _ q7 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q61 :)
                                           exact Transfer.doneClose _ _ q63); rename_i qc0; clear S qc0 coeff_piece A i j; intro S A i j); rfl

theorem piece_scalar_mul (A : Op S K G) (x : Hy K) (g : G) :
    (scalar x * A).piece g = scalar x * A.piece g :=
  ext fun _ _ _ => by simp [coeff_piece]

theorem coeff_piece_gate (A : Op S K G) (g : G) (i j : S) (h : Hy G) :
    (A.piece g * gate g).coeff i j h = if (std g) = h then A.coeff i j h else 0 := by
  rw [coeff_mul_gate, coeff_piece]
  have e : 1 = h * ((std g) : Hy G)⁻¹ ↔ (std g) = h := by
    (suffices q0 : ∀ (h : G), 1 = h * g⁻¹ ↔ g = h from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q4 := @instMulHy._proof_1 G qi1.toMulOneClass.toMul h ((std g)⁻¹)
        have q6 := @instInvHy._proof_1 G DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv (std g)
        have q15 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ (std g) _ (fun i => g) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 G g) :); have q13 := (fun
          (q2 : ShelfModel.Sample → G) (q3 : Rep q1 h q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _
          ((std g)⁻¹) _ (fun i => g⁻¹) q5 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) :); have q9 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q1 G 1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q8) :); have q10 := (Transfer.tr_eq _ _ _ _ _ _
          (@Transfer.tr_std q1 G g) q3 :); have q12 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q9 q10) (fun (q11 : ShelfModel.Sample) => q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type G) q13 :)
        exact Transfer.doneClose _ _ q15); clear h; intro h); simp [eq_comm, mul_inv_eq_one]
  rw [e]; split
  · subst h; rfl
  · rfl

theorem coeff_occurs {s : Finset G} (h : A.Supported s) {i j : S} {g : Hy G}
    (hn : A.coeff i j g ≠ 0) : ∃ g' ∈ s, (std g') = g := by
  have hg : (Transfer.Prog.readProp ((_ : PUnit.{1}) × G) (fun ρ => (delta% ρ.2) ∈ s) (Transfer.Prog.push PUnit.{1} (fun ρ => G) (fixed G) Transfer.Prog.empty g)) := by 
                           (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g ≠ 0 → g ∈ SetLike.coe s) → ∀ {i j : S} {g : G}, ¬DFunLike.coe (A i j).coeff g = 0 → g ∈ s from
                              (by
                               set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _ _
                               have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q5 :); have q49 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) =>
                                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
                                 (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ SetLike.coe s) _ _ q11 :); have q48 := (fun (q13 : Reidx q7.stage) (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run i))) (g : G), DFunLike.coe
                                 (q8 (q13.run i) i_1 j).coeff g ≠ 0 → g ∈ SetLike.coe s) => have q46 := (fun (q15 : Reidx q13.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q15.run i)))) (q17 : Rep q15.stage i q16) =>
                                 have q44 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q15.run (q18.run i))))) (q20 : Rep q18.stage j q19) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx
                                 (Rep.reidx q3 q7) q13) q15) q18 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q15.run (q18.run i)))))
                                 (@Transfer.Prog.models_empty q18.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q13) q15) q18 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q13.run (q15.run (q18.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q16 (q18.run i)) q26
                                 (Rep.reidx q17 q18) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q19 q27 q20 :); have q42 := (fun (q21 : ShelfModel.Sample → G) (q22 : Rep q18.stage g q21) =>
                                 have q29 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q29 :);
                                 have q31 := (Transfer.tr_eq _ _ (coeff A i j g) _ _ _ q30 (@Transfer.tr_std q18.stage K 0) :); have q40 := (fun (q32 : Reidx q18.stage) (q33 : ∀ (i : ShelfModel.Sample), ¬DFunLike.coe (q8 (q13.run (q15.run
                                 (q18.run (q32.run i)))) (q16 (q18.run (q32.run i))) (q19 (q32.run i))).coeff (q21 (q32.run i)) = 0) => have q34 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ (fun i => q21 (q32.run i))
                                 (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q22 q32) :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ s) _ _ q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => q0 (q14 (q15.run (q18.run
                                 (q32.run q36)))) (q33 q36) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.dischargeProof _ _ _ hn _ (Transfer.tr_not _ _ q31) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                 (@Transfer.tr_std q18.stage Type G) q42 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q15) q44 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                 (Rep.reidx q3 q7) q13) q46 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q48 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q49 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
                               exact Transfer.doneClose _ _ q52); rename_i qc0; clear S qc0 A coeff_occurs h i j g hn; intro S A h i j g hn); exact h _ _ _ hn
  clear h
  induction s using Finset.induction_on with
  | empty => exfalso; (suffices q0 : ∀ {g : G}, Membership.mem (γ := Finset G) ∅ g → False from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → G) (q3 : Rep q1 g q2) => have q8 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Membership.mem (γ := Finset G) ∅ (q2
                            (q4.run i))) => have q7 := (Transfer.finish _ _ (@Transfer.tr_const q4.stage False) (fun (q6 : ShelfModel.Sample) => q0 (q5 q6)) :); (Transfer.doneBase q4.stage _ q7 :) :); (Transfer.dischargeProof _ _ _ hg _
                            (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ g _ q2 (@Transfer.Prog.models_empty q1) q3)) q8 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type G) q10 :)
                          exact Transfer.doneClose _ _ q12); clear g hn hg; intro g hg); simp at hg
  | @insert x s hx ih =>
    rcases (show (std x) = g ∨ (Transfer.Prog.readProp ((_ : PUnit.{1}) × G) (fun ρ => (delta% ρ.2) ∈ s) (Transfer.Prog.push PUnit.{1} (fun ρ => G) (fixed G) Transfer.Prog.empty g)) by 
                                        (suffices q0 : ∀ {g : G}, g ∈ insert x s → x = g ∨ g ∈ s from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → G) (q3 : Rep q1 g q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ insert x s) _ _ q4 :); have q13 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2
                                              (q6.run i) ∈ insert x s) => have q8 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q6.stage G x) (Rep.reidx q3 q6) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _
                                              (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ s) _ _ q9 :); have q12 := (Transfer.finish _ _
                                              (Transfer.tr_or _ _ _ _ q8 q10) (fun (q11 : ShelfModel.Sample) => q0 (q7 q11)) :); (Transfer.doneBase q6.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ hg _ q5 q13 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type G) q14 :)
                                            exact Transfer.doneClose _ _ q16); clear g hn ih hg; intro g hg); simpa [eq_comm] using hg) with e|e
    · exact ⟨_, Finset.mem_insert_self .., e⟩
    · obtain ⟨y, hy, h⟩ := ih e
      exact ⟨y, Finset.mem_insert_of_mem hy, h⟩

theorem Supported.expand {s : Finset G} (h : A.Supported s) :
    A = ∑ g ∈ s, A.piece g * gate g := by
  apply ext; intro i j g
  rw [coeff_sum]
  by_cases he : A.coeff i j g = 0
  · simp [coeff_piece_gate, he]
  obtain ⟨x, hx, rfl⟩ := coeff_occurs h he
  rw [Finset.sum_eq_single_of_mem x hx, coeff_piece_gate, if_pos rfl]
  intro y _ hne
  rw [coeff_piece_gate, if_neg]
  (suffices q0 : ¬y = x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first G y) (@Transfer.tr_std ShelfModel.Stage.first G x)
      exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); exact hne

theorem FiniteSupport.finset (h : A.FiniteSupport) : ∃ s : Finset G, A.Supported s := by
  obtain ⟨_, hs, h⟩ := h
  exact ⟨hs.toFinset, by simpa⟩

end OAI.NumberTheory.ShaFiniteness.Op
