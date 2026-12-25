-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.FS.RankOp
public import OAI.NumberTheory.ShaFiniteness.Op.Short
public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse

/-!
# Short kernel and completion lemmas for pure operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Op.Short
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] [ne : Nonempty S]
variable {A : Op S K G}

theorem card_cast_pos : (0 : ℝˢ) < hcard S := by
  have f : HFinite S := inferInstance
  (suffices q0 : ∀ {x5 : Type}, (Finite x5) → ∀ [x7 : Nonempty x5], @LT.lt ℝ _ 0 (Nat.cast (Nat.card x5)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q21 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q19 := (fun (q7 : Reidx q5.stage)
        (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q5.run (q7.run i))))
        (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (hcard S)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run i))))) q9 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => @q0 _ (q6 (q7.run q16))
        (q8 q16) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ (Rep.reidx q3 q5)) q19 :) :); (Transfer.dischargeProof _ _ _ f _ q4 q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
      exact Transfer.doneClose _ _ q24); rename_i qc0; clear S qc0 ne card_cast_pos f; intro S f ne); exact_mod_cast Nat.card_pos

def rk (M : HMatrix S S K) : ℕˢ := @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
  (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) => @Matrix.rank (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) K (delta% (delta% ρ.1).2) _ (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (HMatrix S S K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj S)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) M) (fixed ℕ) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1 _ qi2
                                        have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2
                                          (q4.run i))) (q6 : Rep q4.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q8 :); have q17 := (fun
                                          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) K) (q12 : Rep q10.stage M q11) => have q13 := (Transfer.Prog.models_push _
                                          (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                          Matrix ρ.1.2 ρ.1.2 K) (HMatrix S S K) _ M _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 K) =>
                                          @Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2) _ (fixed ℕ) _ q15 (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _
                                          (HMatrix S S K) _ _ q9 q17 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2
                                          (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                                        exact Transfer.doneClose _ _ q23))

omit ne in
theorem rk_matrix (A : Op S K G) : rk A.matrix = A.rawRank := by (suffices q0 : ∀ {S : Type} (capture : Fintype S) (A : Matrix S S (MonoidAlgebra K G)), Matrix.rank (Matrix.map A fun a => DFunLike.coe a.coeff 1) = Matrix.rank (Matrix.map A
                                                                    fun a => DFunLike.coe a.coeff 1) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2 qi3
                                                                     have q35 := fun (q13 : ShelfModel.Stage) => have q33 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q13 S q14) => have q31 := (fun (q16 : Reidx q13)
                                                                       (q17 : (i : ShelfModel.Sample) → Fintype (q14 (q16.run i))) (q18 : Rep q16.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q14
                                                                       (q16.run i))) idxFin q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q14 (q16.run i))
                                                                       (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q14
                                                                       (q16.run i)) q19 (Rep.reidx q15 q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q20 :); have q29 := (fun (q22 : Reidx q16.stage)
                                                                       (q23 : (i : ShelfModel.Sample) → Matrix (q14 (q16.run (q22.run i))) (q14 (q16.run (q22.run i))) K) (q24 : Rep q22.stage (matrix A) q23) =>
                                                                       have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q14 (q16.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage)
                                                                       (Rep.reidx (Rep.reidx q15 q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q17 (q22.run i)) q25
                                                                       (Rep.reidx q18 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix S S K) _ (matrix A) _ q23 q26 q24 :);
                                                                       have q28 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 K) =>
                                                                       @Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2) _ (fixed ℕ) _ q27 (@Transfer.tr_std q22.stage Type ℕ) :); (Transfer.doneBase q22.stage _ q28 :) :); (Transfer.discharge _ _
                                                                       (HMatrix S S K) _ _ q21 q29 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13
                                                                       (PUnit.{1}) _ _ _ S _ q14 (@Transfer.Prog.models_empty q13) q15)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 1) Type) q33 :)
                                                                     have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q48 := (fun (q4 : Reidx q1)
                                                                       (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) =>
                                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                                       (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
                                                                       have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q47 := (fun (q10 : Reidx q4.stage)
                                                                       (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) =>
                                                                       have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q11 (@Transfer.Prog.models_push _
                                                                       (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx q3 q4) q10)) q12) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                       (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                                                       have q38 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run i)) q37 (Rep.reidx q6 q10) :);
                                                                       have q39 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix S S K) (Transfer.Prog.push
                                                                       ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin)
                                                                       (matrix A) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩) (fun i => Matrix.map (q11 i) fun a => DFunLike.coe a.coeff 1) q38 q36 :);
                                                                       have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q11 q38 q12) :); have q42 := (Transfer.tr_eq _ _ (rk (matrix A))
                                                                       (rawRank A) _ _ q40 q41 :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q43))) (q5 (q10.run q43)) (q11 q43) :); (Transfer.doneBase q10.stage _
                                                                       (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q9 q47 :) :); (Transfer.discharge _ _ (FintObj S) _ _
                                                                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
                                                                     exact Transfer.doneClose _ _ q52); rename_i qc0; clear S qc0 rk_matrix A; intro S capture A); rfl

set_option maxHeartbeats 4000000 in
theorem op_complete (p : A.Pure) :
    ∃ (B : Op S K G) (f : IPred S),
      B.Binary ∧ B.Pure ∧ B * mask f = B ∧ IsUnit (A+B) ∧
      (mask f : Op S K G).rank + A.rank = 1 := by
  obtain ⟨M,f,bm,m,u,k⟩ :
      ∃ (M : HMatrix S S K) (f : IPred S),
        (∀ i j, M i j = 0 ∨ M i j = 1) ∧
        M * (mask f : Op S K G).matrix = M ∧
        rk (A.matrix + M) = hcard S ∧
        rk (mask f : Op S K G).matrix + A.rawRank = hcard S := by
      (suffices q0 : ∀ {x10 : Type}, ∀ (capture : Fintype x10), ∀ (x12 : DecidableEq x10), ∀ {x13 : Matrix x10 x10 (MonoidAlgebra K G)}, @Exists (Matrix x10 x10 K) (fun (M : Matrix x10 x10 K) => @Exists (x10 → Prop) (fun (f : x10 → Prop) =>
         @And (∀ (i j : x10), M i j = 0 ∨ M i j = 1) (@And (@Eq (Matrix x10 x10 K) (@HMul.hMul (Matrix x10 x10 K) (Matrix x10 x10 K) (Matrix x10 x10 K) _ M (@Matrix.map x10 x10 (MonoidAlgebra K G) K (@Matrix.diagonal x10
         (MonoidAlgebra K G) _ _ (fun (i : x10) => @ite (MonoidAlgebra K G) (f i) (Classical.propDecidable (f i)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) M) (@And (Matrix.rank ((Matrix.map x13 fun a =>
         DFunLike.coe a.coeff 1) + M) = Nat.card x10) (@Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ (@Matrix.rank x10 x10 K _ _ (@Matrix.map x10 x10 (MonoidAlgebra K G) K (@Matrix.diagonal x10 (MonoidAlgebra K G) _ _ (fun (i : x10) => @ite (MonoidAlgebra K G)
         (f i) (Classical.propDecidable (f i)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map x13 fun a => DFunLike.coe a.coeff 1))) (Nat.card x10)))))) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3
          let q4 := GermKit.U.standard Type
          let q8 := FintObj S
          let q22 := HMatrix S S K
          let q67 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S
          have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q143 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
            (I := q8) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q141 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage
            (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q9.run i)))) idxDec q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run i)))
            (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run i))) q12 (Rep.reidx (Rep.reidx q3 q5) q9) :);
            have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q13 :); have q139 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q9.run (q15.run i)))) (q2
            (q5.run (q9.run (q15.run i)))) (MonoidAlgebra K G)) (q17 : Rep q15.stage A q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run (q15.run i))))
            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run (q15.run i)))) q18 (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q5) q9) q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q19 :); have q133 := (fun (q21 : Obj.El q22) (q23 : Reidx q15.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run
            (q9.run (q15.run (q23.run i))))) (q2 (q5.run (q9.run (q15.run (q23.run i))))) K) (q25 : Rep q23.stage q21 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q23 :);
            have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run (q15.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ (fixed Prop) _ (fun i => Prop) q27 (@Transfer.tr_std q23.stage Type Prop) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); let q82 := (matrix A + q21 :); have q92 := (fun
            (q70 : ShelfModel.Stage) => have q90 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 S q71) => have q88 := (fun (q73 : Reidx q70) (q74 : (i : ShelfModel.Sample) → Fintype (q71 (q73.run i))) (q75 : Rep q73.stage (I := q8)
            (α := fun (i : ShelfModel.Sample) => Fintype (q71 (q73.run i))) idxFin q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q71 (q73.run i)) (@Transfer.Prog.models_empty q73.stage)
            (Rep.reidx q72 q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q71 (q73.run i)) q76 (Rep.reidx q72 q73) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q77 :);
            have q87 := (fun (q79 : Reidx q73.stage) (q80 : (i : ShelfModel.Sample) → Matrix (q71 (q73.run (q79.run i))) (q71 (q73.run (q79.run i))) K) (q81 : Rep q79.stage q82 q80) => have q83 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ S _ (fun i => q71 (q73.run (q79.run i))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q72 q73) q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q8 _ idxFin _ (fun i => q74
            (q79.run i)) q83 (Rep.reidx q75 q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 K) q22 _ q82 _ q80 q84 q81 :); have q86 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun
            (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 K) => @Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2) _ (fixed ℕ) _ q85 (@Transfer.tr_std q79.stage Type ℕ) :); (Transfer.doneBase q79.stage _ q86 :) :);
            (Transfer.discharge _ _ q22 _ _ q78 q87 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q70 _ _ _ _ (@Transfer.Prog.models_push q70 (PUnit.{1}) _ q4 _ S _ q71 (@Transfer.Prog.models_empty q70) q72)) q88 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q90 :) :); have q93 := (@HMatrix.instAddEl._proof_1 S S K instDistribOfSemiring.toAdd (matrix A) q21 :); have q131 := (fun (q30 : Obj.El (IPred S))
            (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run (q15.run (q23.run (q31.run i))))) → Prop) (q33 : Rep q31.stage q30 q32) => have q52 := (fun (q34 : Obj.El S) (q35 : Reidx q31.stage)
            (q36 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run (q15.run (q23.run (q31.run (q35.run i))))))) (q37 : Rep q35.stage q34 q36) => have q50 := (fun (q38 : Obj.El S) (q39 : Reidx q35.stage) (q40 : (i : ShelfModel.Sample) → q2
            (q5.run (q9.run (q15.run (q23.run (q31.run (q35.run (q39.run i)))))))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run (q15.run (q23.run (q31.run
            (q35.run (q39.run i)))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q35) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
            (fun i => q2 (q5.run (q9.run (q15.run (q23.run (q31.run (q35.run (q39.run i)))))))) q42 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q35) q39) :); have q44 := (Transfer.Prog.models_push _
            (fun ρ => Matrix ρ.1.2 ρ.2 K) q22 _ q21 _ (fun i => q24 (q31.run (q35.run (q39.run i)))) q43 (@Rep.reidx _ q22 _ q21 _ (@Rep.reidx _ q22 _ q21 _ (@Rep.reidx _ q22 _ q21 q24 q25 q31) q35) q39) :);
            have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q34 _ (fun i => q36 (q39.run i)) q44 (@Rep.reidx _ S _ q34 q36 q37 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q38 _ q40 q45 q41 :);
            have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 S S K q21 q34 q38) _ q46 :); have q48 := (Transfer.tr_eq _ _ (HMatrix.entry q21 q34 q38) _ _ _ q47 (@Transfer.tr_std q39.stage K 0) :);
            have q49 := (Transfer.tr_eq _ _ (HMatrix.entry q21 q34 q38) _ _ _ q47 (@Transfer.tr_std q39.stage K 1) :); (Transfer.tr_or _ _ _ _ q48 q49 :) :); (Transfer.tr_all _ _ (fun j =>
            HMatrix.entry q21 q34 j = 0 ∨ HMatrix.entry q21 q34 j = 1) (fun i j => q24 (q31.run (q35.run i)) (q36 i) j = 0 ∨ q24 (q31.run (q35.run i)) (q36 i) j = 1) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q35) q50 :) :);
            have q53 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S), HMatrix.entry q21 i j = 0 ∨ HMatrix.entry q21 i j = 1) (fun i i_1 => ∀ (j : q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))), q24 (q31.run i) i_1 j = 0 ∨ q24
            (q31.run i) i_1 j = 1) (@Rep.reidx _ q4 _ S _ q26 q31) q52 :); let q54 := (@matrix S K G _ _ (mask q30) :); have q55 := (@HMatrix.mul._proof_1 S S S K Field.toSemifield.toDivisionSemiring.toSemiring qi3 q21 q54 :);
            have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ S _ q26 q31) :);
            have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) q56 (Rep.reidx q26 q31) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
            (fun i => q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) q57 (Rep.reidx q26 q31) :); have q59 := (Rep.reidx (@Rep.reidx _ q8 _ _ _ (@Rep.reidx _ q8 _ _ _ (@Rep.reidx _ q8 _ _ q6 q7 q9) q15) q23) q31 :);
            have q60 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q8 _ idxFin _ (fun i => q6 (q9.run (q15.run (q23.run (q31.run i))))) q58 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
            Matrix ρ.1.1.1.2 ρ.1.1.2 K) q22 _ q21 _ (fun i => q24 (q31.run i)) q60 (@Rep.reidx _ q22 _ q21 q24 q25 q31) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q10 (q15.run
            (q23.run (q31.run i)))) q56 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q10 q11 q15) q23) q31) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q30 _ q32 q62 q33 :);
            have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q30) _ q63 :); have q65 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
            (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (mask q30) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2
            (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x58 : q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) => @ite (MonoidAlgebra K G) (q32 i x58) (Classical.propDecidable
            (q32 i x58)) 1 0)) q56 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 (mask q30)) _ q65 :); have q68 := (@Transfer.Prog.models_push q31.stage
            ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) q22 (Transfer.Prog.push
            ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) q22 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) q8
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 q67 S) idxFin) q21) q54 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))⟩, q2 (q5.run (q9.run (q15.run (q23.run
            (q31.run i)))))⟩, q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))⟩, q6 (q9.run (q15.run (q23.run (q31.run i))))⟩, q24 (q31.run i)⟩) (fun (i : ShelfModel.Sample) => @Matrix.map (q2 (q5.run (q9.run (q15.run (q23.run
            (q31.run i)))))) (q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x61 : q2 (q5.run (q9.run
            (q15.run (q23.run (q31.run i)))))) => @ite (MonoidAlgebra K G) (q32 i x61) (Classical.propDecidable (q32 i x61)) 1 0)) (fun a => DFunLike.coe a.coeff 1)) q61 q66 :); have q69 := (Transfer.tr_eq _ _ (q21 * q54) _ _ _
            (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q68) (@Rep.reidx _ q22 _ q21 q24 q25 q31) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q56
            (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q16 q17 q23) q31)) :); have q95 := (@Transfer.Prog.models_push q31.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 K) q22 q67 (matrix A) (fun i => ⟨⟨PUnit.unit, q2
            (q5.run (q9.run (q15.run (q23.run (q31.run i)))))⟩, q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))⟩) (fun i => Matrix.map (q16 (q23.run (q31.run i))) fun a => DFunLike.coe a.coeff 1) q57 q94 :);
            have q96 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 K) q22 _ q21 _ (fun i => q24 (q31.run i)) q95 (@Rep.reidx _ q22 _ q21 q24 q25 q31) :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
            Fintype ρ.2) q8 _ idxFin _ (fun i => q6 (q9.run (q15.run (q23.run (q31.run i))))) q56 q59 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 K) q22 _ q82 _ (fun i => (Matrix.map (q16 (q23.run (q31.run i)))
            fun a => DFunLike.coe a.coeff 1) + q24 (q31.run i)) q97 (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q96) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q98 :);
            have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q56 :); have q101 := (Transfer.tr_eq _ _ (rk q82) (hcard S) _ _ q99 q100 :); have q102 := (@instAddHy._proof_1 ℕ instAddNat (rk q54) (rawRank A) :);
            have q124 := (fun (q103 : ShelfModel.Stage) => have q122 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q103 S q104) => have q120 := (fun (q106 : Reidx q103) (q107 : (i : ShelfModel.Sample) → Fintype (q104 (q106.run i)))
            (q108 : Rep q106.stage (I := q8) (α := fun (i : ShelfModel.Sample) => Fintype (q104 (q106.run i))) idxFin q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q104 (q106.run i))
            (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q105 q106) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q104 (q106.run i)) q109 (Rep.reidx q105 q106) :);
            have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q110 :); have q119 := (fun (q112 : Reidx q106.stage) (q113 : (i : ShelfModel.Sample) → Matrix (q104 (q106.run (q112.run i))) (q104 (q106.run
            (q112.run i))) K) (q114 : Rep q112.stage q54 q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q104 (q106.run (q112.run i))) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx
            (Rep.reidx q105 q106) q112) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q8 _ idxFin _ (fun i => q107 (q112.run i)) q115 (Rep.reidx q108 q112) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
            Matrix ρ.1.2 ρ.1.2 K) q22 _ q54 _ q113 q116 q114 :); have q118 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 K) =>
            @Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2) _ (fixed ℕ) _ q117 (@Transfer.tr_std q112.stage Type ℕ) :); (Transfer.doneBase q112.stage _ q118 :) :); (Transfer.discharge _ _ q22 _ _ q111 q119 :) :); (Transfer.discharge _ _ q8 _ _
            (@Transfer.Prog.rep_readType q103 _ _ _ _ (@Transfer.Prog.models_push q103 (PUnit.{1}) _ q4 _ S _ q104 (@Transfer.Prog.models_empty q103) q105)) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103
            (Type 1) Type) q122 :) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q124) _ (@Transfer.Prog.models_push _ _ _ q22 _ q54 _ _ q97 q66) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (rk q54) _ (fun (i : ShelfModel.Sample) => @Matrix.rank (q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) (q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) K _ _ (@Matrix.map (q2 (q5.run (q9.run (q15.run
            (q23.run (q31.run i)))))) (q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q9.run (q15.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x77 : q2 (q5.run
            (q9.run (q15.run (q23.run (q31.run i)))))) => @ite (MonoidAlgebra K G) (q32 i x77) (Classical.propDecidable (q32 i x77)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q31.stage) q125 :);
            have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q97 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q16 q17 q23) q31)) :);
            have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank A) _ (fun i => Matrix.rank (Matrix.map (q16 (q23.run (q31.run i))) fun a => DFunLike.coe a.coeff 1)) q126 q127 :); have q129 := (Transfer.tr_eq _ _ _
            (hcard S) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q128) q100 :); have q130 := (Transfer.tr_and _ _ _ _ q69 (Transfer.tr_and _ _ _ _ q101 q129) :); (Transfer.tr_and _ _ _ _ q53 q130 :) :); (@Transfer.tr_ex q23.stage
            (IPred S) (fun i => q2 (q5.run (q9.run (q15.run (q23.run i)))) → Prop) (fun (f : Obj.El (IPred S)) => (∀ (i j : Obj.El S), HMatrix.entry q21 i j = OfNat.ofNat (nat_lit 0) ∨ HMatrix.entry q21 i j = OfNat.ofNat
            (nat_lit 1)) ∧ q21 * matrix (G := G) (mask f) = q21 ∧ rk q82 = hcard S ∧ rk (K := K) (matrix (G := G) (mask f)) + rawRank A = hcard S) (fun (i : ShelfModel.Sample) => fun (f : q2 (q5.run (q9.run (q15.run
            (q23.run i)))) → Prop) => @And (∀ (i_1 j : q2 (q5.run (q9.run (q15.run (q23.run i))))), q24 i i_1 j = 0 ∨ q24 i i_1 j = 1) (@And (@Eq (Matrix (q2 (q5.run (q9.run (q15.run (q23.run i))))) (q2 (q5.run (q9.run (q15.run
            (q23.run i))))) K) (@HMul.hMul (Matrix (q2 (q5.run (q9.run (q15.run (q23.run i))))) (q2 (q5.run (q9.run (q15.run (q23.run i))))) K) (Matrix (q2 (q5.run (q9.run (q15.run (q23.run i))))) (q2 (q5.run (q9.run (q15.run
            (q23.run i))))) K) (Matrix (q2 (q5.run (q9.run (q15.run (q23.run i))))) (q2 (q5.run (q9.run (q15.run (q23.run i))))) K) _ (q24 i) (@Matrix.map (q2 (q5.run (q9.run (q15.run (q23.run i))))) (q2 (q5.run (q9.run (q15.run
            (q23.run i))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q9.run (q15.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x47 : q2 (q5.run (q9.run (q15.run (q23.run i))))) => @ite (MonoidAlgebra K G) (f x47)
            (Classical.propDecidable (f x47)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (q24 i)) (@And (Matrix.rank ((Matrix.map (q16 (q23.run i)) fun a => DFunLike.coe a.coeff 1) + q24 i) = Nat.card (q2 (q5.run (q9.run (q15.run
            (q23.run i)))))) (@Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ (@Matrix.rank (q2 (q5.run (q9.run (q15.run (q23.run i))))) (q2 (q5.run (q9.run (q15.run (q23.run i))))) K _ _ (@Matrix.map (q2 (q5.run (q9.run (q15.run (q23.run i))))) (q2 (q5.run
            (q9.run (q15.run (q23.run i))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q9.run (q15.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x47 : q2 (q5.run (q9.run (q15.run (q23.run i))))) => @ite (MonoidAlgebra K G)
            (f x47) (Classical.propDecidable (f x47)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map (q16 (q23.run i)) fun a => DFunLike.coe a.coeff 1))) (Nat.card (q2 (q5.run (q9.run (q15.run
            (q23.run i)))))))))) q29 q131 :) :); have q134 := (@Transfer.tr_ex q15.stage q22 (fun i => Matrix (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run (q15.run i)))) K) (fun (M : Obj.El q22) => ∃ (f : Obj.El
            (IPred S)), (∀ (i j : Obj.El S), HMatrix.entry M i j = OfNat.ofNat (nat_lit 0) ∨ HMatrix.entry M i j = OfNat.ofNat (nat_lit 1)) ∧ M * matrix (G := G) (mask f) = M ∧ rk (matrix A + M) = hcard S ∧ rk (K := K) (matrix (G := G)
            (mask f)) + rawRank A = hcard S) (fun (i : ShelfModel.Sample) => fun (M : Matrix (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run (q15.run i)))) K) => @Exists (q2 (q5.run (q9.run (q15.run i))) → Prop) (fun (f : q2 (q5.run
            (q9.run (q15.run i))) → Prop) => @And (∀ (i_1 j : q2 (q5.run (q9.run (q15.run i)))), M i_1 j = 0 ∨ M i_1 j = 1) (@And (@Eq (Matrix (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run (q15.run i)))) K) (@HMul.hMul (Matrix (q2
            (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run (q15.run i)))) K) (Matrix (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run (q15.run i)))) K) (Matrix (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run
            (q15.run i)))) K) _ M (@Matrix.map (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run (q15.run i)))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q9.run (q15.run i)))) (MonoidAlgebra K G) _ _ (fun (x37 : q2 (q5.run
            (q9.run (q15.run i)))) => @ite (MonoidAlgebra K G) (f x37) (Classical.propDecidable (f x37)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) M) (@And (Matrix.rank ((Matrix.map (q16 i) fun a => DFunLike.coe a.coeff 1) + M) = Nat.card
            (q2 (q5.run (q9.run (q15.run i))))) (@Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ (@Matrix.rank (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run (q15.run i)))) K _ _ (@Matrix.map (q2 (q5.run (q9.run (q15.run i)))) (q2 (q5.run (q9.run
            (q15.run i)))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q9.run (q15.run i)))) (MonoidAlgebra K G) _ _ (fun (x37 : q2 (q5.run (q9.run (q15.run i)))) => @ite (MonoidAlgebra K G) (f x37) (Classical.propDecidable
            (f x37)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map (q16 i) fun a => DFunLike.coe a.coeff 1))) (Nat.card (q2 (q5.run (q9.run (q15.run i)))))))))) q20 q133 :); have q137 := (fun
            (q135 : ShelfModel.Sample) => @q0 (q2 (q5.run (q9.run (q15.run q135)))) (q6 (q9.run (q15.run q135))) (q10 (q15.run q135)) (q16 q135) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q134 q137) :) :);
            (Transfer.discharge _ _ (opObj S K G) _ _ q14 q139 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx q1 q4 _ S q2 q3 q5))) q141 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q143 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q145 :)
          exact Transfer.doneClose _ _ q147); rename_i qc0; clear S qc0 ne A op_complete p; intro S capture capture A)
      classical
      obtain ⟨M,f,b,m,u,k⟩ := complete (A.map (fun a => a.coeff 1))
      refine ⟨M,f,b,?_⟩
      have e : ((Matrix.diagonal fun i => if f i then 1 else 0).map fun a : MonoidAlgebra K G =>
          a.coeff 1) = Matrix.diagonal (fun i => if f i then 1 else 0) := by
        ext; simp [Matrix.diagonal_apply]; split_ifs <;> simp [MonoidAlgebra.one_def]
      rw [e, Nat.card_eq_fintype_card]
      exact ⟨m, Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp u), k⟩
  refine ⟨ofMatrix M, f, ?_, pure_ofMatrix _, ?_, ?_, ?_⟩
  · intro i j g; rw [coeff_ofMatrix]; split; exact bm i j; exact .inl rfl
  · rw [← (pure_mask f).ofMatrix_matrix, ←ofMatrix_mul,m]
  · rw [←p.ofMatrix_matrix, ←ofMatrix_add, (pure_ofMatrix _).isUnit_iff, ←rk_matrix,
      matrix_ofMatrix]; exact u
  · rw [rk_matrix] at k
    have st := (rank_hasSt (mask f : Op S K G)).add (rank_hasSt A)
    have e : ((mask f : Op S K G).rawRank : ℝˢ) + A.rawRank = hcard S := by
      (suffices q0 : ∀ {x18 : Type}, ∀ (capture : Fintype x18), ∀ (x20 : DecidableEq x18), ∀ (x21 : x18 → Prop), ∀ {x22 : Matrix x18 x18 (MonoidAlgebra K G)}, (@Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ (@Matrix.rank x18 x18 K _ _ (@Matrix.map x18 x18
         (MonoidAlgebra K G) K (@Matrix.diagonal x18 (MonoidAlgebra K G) _ _ (fun (i : x18) => @ite (MonoidAlgebra K G) (x21 i) (Classical.propDecidable (x21 i)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map x22
         fun a => DFunLike.coe a.coeff 1))) (Nat.card x18)) → @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Matrix.rank x18 x18 K _ _ (@Matrix.map x18 x18 (MonoidAlgebra K G) K (@Matrix.diagonal x18 (MonoidAlgebra K G) _ _ (fun (i : x18) =>
         @ite (MonoidAlgebra K G) (x21 i) (Classical.propDecidable (x21 i)) 1 0)) (fun a => DFunLike.coe a.coeff 1)))) (Nat.cast (Matrix.rank (Matrix.map x22 fun a => DFunLike.coe a.coeff 1)))) (Nat.cast (Nat.card x18)) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3
          let q22 := rawRank (K := K) (G := G) (mask f)
          let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin
          have q39 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast q22) (hnatCast (rawRank A))
          have q51 := @hnatCast._proof_1 ℝ Real.instNatCast (rawRank A)
          have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q65 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
            (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q63 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
            (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run
            (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10
            (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q62 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run
            (q13.run i))) → Prop) (q15 : Rep q13.stage f q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage)
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) q16 (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q4) q7) q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q17 :); have q61 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run
            (q7.run (q13.run (q19.run i))))) (q2 (q4.run (q7.run (q13.run (q19.run i))))) (MonoidAlgebra K G)) (q21 : Rep q19.stage A q20) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q19 :);
            have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q7.run (q13.run (q19.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q13) q19) :);
            have q26 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q8 (q13.run (q19.run i))) q24 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q13) q19) :);
            have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q14 (q19.run i)) q26 (Rep.reidx q15 q19) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q27 :);
            have q30 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) q29 (mask f) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run
            (q19.run i))))⟩, q5 (q7.run (q13.run (q19.run i)))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q4.run (q7.run (q13.run (q19.run i))))) (MonoidAlgebra K G) _ _ (fun (x49 : q2 (q4.run (q7.run (q13.run
            (q19.run i))))) => @ite (MonoidAlgebra K G) (q14 (q19.run i) x49) (Classical.propDecidable (q14 (q19.run i) x49)) 1 0)) q25 q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3
            (mask f)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun (i : ShelfModel.Sample) => @Matrix.rank (q2 (q4.run (q7.run (q13.run (q19.run i))))) (q2 (q4.run (q7.run (q13.run
            (q19.run i))))) K _ _ (@Matrix.map (q2 (q4.run (q7.run (q13.run (q19.run i))))) (q2 (q4.run (q7.run (q13.run (q19.run i))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q4.run (q7.run (q13.run (q19.run i)))))
            (MonoidAlgebra K G) _ _ (fun (x51 : q2 (q4.run (q7.run (q13.run (q19.run i))))) => @ite (MonoidAlgebra K G) (q14 (q19.run i) x51) (Classical.propDecidable (q14 (q19.run i) x51)) 1 0)) (fun a => DFunLike.coe a.coeff 1)))
            (@Transfer.Prog.models_empty q19.stage) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ _ q29 A _ q20 q25 q21) :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank A) _ (fun i => Matrix.rank (Matrix.map (q20 i) fun a => DFunLike.coe a.coeff 1)) q32 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat q22 (rawRank A)) _ q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q24 :); have q59 := (fun (q37 : Reidx q19.stage) (q38 : ∀ (i : ShelfModel.Sample), @Eq ℕ
            (@HAdd.hAdd ℕ ℕ ℕ _ (@Matrix.rank (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) K _ _ (@Matrix.map (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (q2
            (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (MonoidAlgebra K G) _ _ (fun (x57 : q2 (q4.run (q7.run (q13.run (q19.run
            (q37.run i)))))) => @ite (MonoidAlgebra K G) (q14 (q19.run (q37.run i)) x57) (Classical.propDecidable (q14 (q19.run (q37.run i)) x57)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map (q20 (q37.run i)) fun a =>
            DFunLike.coe a.coeff 1))) (Nat.card (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))))) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run
            (q19.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ S _ q23 q37) :); have q41 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q13) q19) q37 :);
            have q42 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q8 (q13.run (q19.run (q37.run i)))) q40 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
            (IPred S) _ f _ (fun i => q14 (q19.run (q37.run i))) q42 (@Rep.reidx _ _ _ f _ (Rep.reidx q15 q19) q37) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q43 :);
            have q45 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q7.run (q13.run (q19.run (q37.run i))))) q40 (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q13) q19) q37) :);
            have q46 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) q29 (mask f) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run
            (q19.run (q37.run i)))))⟩, q5 (q7.run (q13.run (q19.run (q37.run i))))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (MonoidAlgebra K G) _ _ (fun (x65 : q2 (q4.run
            (q7.run (q13.run (q19.run (q37.run i)))))) => @ite (MonoidAlgebra K G) (q14 (q19.run (q37.run i)) x65) (Classical.propDecidable (q14 (q19.run (q37.run i)) x65)) 1 0)) q45 q44 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
            (@rawRank._proof_1 S K G qi1 qi2 qi3 (mask f)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun (i : ShelfModel.Sample) => @Matrix.rank (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i))))))
            (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) K _ _ (@Matrix.map (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2
            (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (MonoidAlgebra K G) _ _ (fun (x67 : q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) => @ite (MonoidAlgebra K G) (q14 (q19.run (q37.run i)) x67) (Classical.propDecidable
            (q14 (q19.run (q37.run i)) x67)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q37.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q22) _ q48 :);
            have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q22) _ (fun (i : ShelfModel.Sample) => @Nat.cast ℝ _ (@Matrix.rank (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (q2 (q4.run (q7.run (q13.run
            (q19.run (q37.run i)))))) K _ _ (@Matrix.map (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q4.run (q7.run (q13.run
            (q19.run (q37.run i)))))) (MonoidAlgebra K G) _ _ (fun (x69 : q2 (q4.run (q7.run (q13.run (q19.run (q37.run i)))))) => @ite (MonoidAlgebra K G) (q14 (q19.run (q37.run i)) x69) (Classical.propDecidable (q14 (q19.run
            (q37.run i)) x69)) 1 0)) (fun a => DFunLike.coe a.coeff 1)))) (@Transfer.Prog.models_empty q37.stage) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank A) _ (fun i => Matrix.rank (Matrix.map (q20
            (q37.run i)) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ _ q29 A _ _ q45
            (@Rep.reidx _ _ _ A q20 q21 q37))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank A)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q20 (q37.run i)) fun a =>
            DFunLike.coe a.coeff 1))) q50 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q52) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 S) _ q40)) :); have q55 := (Transfer.tr_eq _ _ _ (hnatCast (hcard S)) _ _
            (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q53) q54 :); have q57 := (fun (q56 : ShelfModel.Sample) => q0 _ _ _ (q38 q56) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q55 q57) :) :); (Transfer.dischargeProof _ _ _ k _
            (Transfer.tr_eq _ _ _ (hcard S) _ _ q35 q36) q59 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q18 q61 :) :); (Transfer.discharge _ _ (IPred S) _ _ q12 q62 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q4))) q63 :) :); (Transfer.discharge _ _ (FintObj S) _ _
            (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
          exact Transfer.doneClose _ _ q69); rename_i qc0; clear S qc0 ne A op_complete p M f bm m u k st; intro S capture capture f A k); exact_mod_cast k
    rw [←add_div,e,div_self card_cast_pos.ne'] at st
    exact st.unique HasSt.one

variable [NumberField K] {n : ℕˢ} [OAI.NumberTheory.ShaFiniteness.Fits S n]

def htM (M : HMatrix S S K) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) K) (fun ρ => ℝ) (fun ρ => rowHt (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2)
  (delta% ρ.2) K) (HMatrix S S K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) M) (fixed ℝ) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _ _ _ _
                                         have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :);
                                           have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) K)
                                           (q9 : Rep q7.stage M q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                           (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 K) (HMatrix S S K) _ M _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rowHt ρ.2) _
                                           (fixed ℝ) _ q11 (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (HMatrix S S K) _ _ q6 q13 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :)
                                         exact Transfer.doneClose _ _ q17))

set_option maxHeartbeats 4000000 in
theorem htM_bounded (h : A.Good n) : htM A.matrix ≼ (n : ℝˢ) := by
  have b := A.bdd_logHouse
  have l := A.logHouse_nonneg
  have f : HFinite S := inferInstance
  have : 0 ≤ htM A.matrix ∧ htM A.matrix ≤ hlog (hcard S) + A.logHouse := by
    (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp
       (sInf {c | 0 ≤ c ∧ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
                (A i j).coeff g)‖ ≤ Real.exp c})) → 0 ≤ sInf {c | 0 ≤ c ∧ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp c} → Finite S → ∀ [ne : Nonempty S], 0 ≤ rowHt (Matrix.map A fun a =>
       DFunLike.coe a.coeff 1) ∧ rowHt (Matrix.map A fun a => DFunLike.coe a.coeff 1) ≤ Real.log (Nat.cast
       (Nat.card S)) + sInf {c | 0 ≤ c ∧ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp c} from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _ _ _
        let q4 := GermKit.U.standard Type
        let q11 := opObj S K G
        let q15 := fixed ℝ
        have q49 := fun (q33 : ShelfModel.Stage) => have q47 := (fun (q34 : ShelfModel.Sample → Type) (q35 : Rep q33 S q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q34 (@Transfer.Prog.models_empty q33) q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q37 :); have q45 := (fun (q39 : Reidx q33)
          (q40 : (i : ShelfModel.Sample) → Matrix (q34 (q39.run i)) (q34 (q39.run i)) K) (q41 : Rep q39.stage (matrix A) q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q34 (q39.run i))
          (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q35 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 K) (HMatrix S S K) _ (matrix A) _ q40 q42 q41 :); have q44 := (Transfer.Prog.fits _ (fun ρ => ℝ)
          (fun ρ => rowHt ρ.2) _ q15 _ q43 (@Transfer.tr_std q39.stage Type ℝ) :); (Transfer.doneBase q39.stage _ q44 :) :); (Transfer.discharge _ _ (HMatrix S S K) _ _ q38 q45 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 1) Type) q47 :)
        let q58 : (Hy ℝ) := hnatCast (hcard S)
        have q59 := @instAddHy._proof_1 ℝ Real.instAdd (hlog q58) (logHouse A)
        have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q80 := (fun (q8 : Reidx q1)
          (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 S K G qi1 A) _
          (@Transfer.Prog.models_push _ _ _ q11 _ A _ q9 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q8)) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q13 q10 :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (logHouse A) _ (fun i => sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q8.run i)) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 i i_1 j).coeff g)‖ ≤ Real.exp c}) q14 q12 :);
          have q17 := (@Transfer.Prog.tr_readProp q8.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
          (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
          (MonoidAlgebra K G)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) (logHouse A)) (fun i => ⟨⟨⟨PUnit.unit, q2
          (q8.run i)⟩, q9 i⟩, sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q8.run i)) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 i i_1 j).coeff g)‖ ≤ Real.exp c}⟩) q16 :); have q79 := (fun (q18 : Reidx q8.stage)
          (q19 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q18.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q18.run i) i_1 j).coeff g)‖ ≤ Real.exp
          (sInf {c | 0 ≤ c ∧ ∀ (i_2 j : q2 (q8.run (q18.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q18.run i) i_2 j).coeff g)‖ ≤ Real.exp c})) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ 0 _
          (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ 0) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 S K G qi1 A) _ (@Transfer.Prog.models_push _ _ _ q11 _ A _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q18)) (@Rep.reidx _ q11 _ A q9 q10 q18)) :); have q22 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q15 _ (logHouse A) _ (fun i => sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q8.run (q18.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q18.run i) i_1 j).coeff g)‖ ≤ Real.exp c}) q20 q21 :);
          have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q78 := (fun (q24 : Reidx q18.stage)
          (q25 : ∀ (i : ShelfModel.Sample), 0 ≤ sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q8.run (q18.run (q24.run i)))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q18.run (q24.run i)) i_1 j).coeff g)‖ ≤ Real.exp c}) =>
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q18) q24) :);
          have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q26 :); have q76 := (fun (q28 : Reidx q24.stage) (q29 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q18.run (q24.run (q28.run i)))))) => have q74 := (fun
          (q30 : Reidx q28.stage) (q31 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q8.run (q18.run (q24.run (q28.run (q30.run i))))))) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage ℝ 0) :); have q50 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q18) q24) q28) q30 :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q18.run (q24.run (q28.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q8) q18) q24) q28) q30) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q18.run (q24.run (q28.run (q30.run i))))) q51 q50 :);
          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _ q52 :); have q54 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 K) (HMatrix S S K)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (matrix A) (fun i => ⟨PUnit.unit, q2 (q8.run (q18.run (q24.run (q28.run (q30.run i)))))⟩) (fun i => Matrix.map (q9 (q18.run (q24.run (q28.run (q30.run i)))))
          fun a => DFunLike.coe a.coeff 1) q51 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (htM (matrix A)) _ (fun i => rowHt
          (Matrix.map (q9 (q18.run (q24.run (q28.run (q30.run i))))) fun a => DFunLike.coe a.coeff 1)) q32 q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (hcard._proof_1 S) _ q51 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q8.run (q18.run (q24.run (q28.run (q30.run i))))))) (@Transfer.Prog.models_empty q30.stage) q60 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q58 _ (fun i => Nat.cast (Nat.card (q2 (q8.run (q18.run (q24.run
          (q28.run (q30.run i)))))))) (@Transfer.Prog.models_empty q30.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q58) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (hlog q58) _
          (fun i => Real.log (Nat.cast (Nat.card (q2 (q8.run (q18.run (q24.run (q28.run (q30.run i))))))))) (@Transfer.Prog.models_empty q30.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (logHouse A) _ (fun i =>
          sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q8.run (q18.run (q24.run (q28.run (q30.run i)))))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q18.run (q24.run (q28.run (q30.run i)))) i_1 j).coeff g)‖ ≤ Real.exp c}) q65
          (@Transfer.Prog.rep_read _ _ _ _ _ q15 (@logHouse._proof_1 S K G qi1 A) _ q52) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (htM (matrix A)) _ (fun i => rowHt (Matrix.map (q9 (q18.run (q24.run (q28.run
          (q30.run i))))) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q30.stage) q55 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (hlog q58 + logHouse A) _ (fun i => Real.log (Nat.cast (Nat.card (q2
          (q8.run (q18.run (q24.run (q28.run (q30.run i)))))))) + sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q8.run (q18.run (q24.run (q28.run (q30.run i)))))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q18.run (q24.run (q28.run
                                                                          (q30.run i)))) i_1 j).coeff g)‖ ≤ Real.exp c}) q67 (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q66) :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q68 :); have q72 := (fun (q70 : ShelfModel.Sample) => @q0 _ _ (q19 (q24.run (q28.run (q30.run q70)))) (q25 (q28.run (q30.run q70))) (q29 (q30.run q70)) (q31 q70) :); have q73 := (Transfer.finish _ _
          (Transfer.tr_and _ _ _ _ q57 q69) q72 :); (Transfer.doneBase q30.stage _ q73 :) :); (Transfer.dischargeProof _ _ _ ne _ (@Transfer.tr_nonempty _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q8) q18) q24) q28)) q74 :) :); (Transfer.dischargeProof _ _ _ f _ (Transfer.tr_fact (IsHFinite S) _ q27) q76 :) :); (Transfer.dischargeProof _ _ _ l _ q23 q78 :) :); (Transfer.dischargeProof _ _ _ b _ q17 q79 :) :);
          (Transfer.discharge _ _ q11 _ _ q7 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :)
        exact Transfer.doneClose _ _ q83); rename_i qc2 _ qc0; clear S qc2 ne A qc0 htM_bounded h b l f; intro S A b l f ne)
    let := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card]
    refine ⟨rowHt_nonneg _, rowHt_le.mpr
      ⟨add_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) l, fun v i => ?_⟩⟩
    rw [Real.exp_add,Real.exp_log (by positivity)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => b i j 1 v)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _ qi3
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := htM (matrix A)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := hlog (hnatCast (hcard S))
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (hnatCast n) q7) (@Iff.refl _) (@Fits.small _ _ qi3)
   let q10 := q7 + logHouse A
   let q11 := Tropic.Op.sub q5 q3 q10
   let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast n) (Tropic.fork q5 1 (fun h => q3) fun h => logHouse A)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q10) fun h =>
     q11)) }
   have q13 := Tropic.spot_intro q5 q12 2 (logHouse A) 11 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q7 11 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q12 4 q10 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q10)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 5 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q3 11 rfl rfl) (Tropic.Op.subRow q5 q3 q10)
   have q16 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
   have q18 := Tropic.spot_intro q5 q12 0 (hnatCast n) 11 rfl rfl
   have q22 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q27 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q3 q10) (@And.right _ _ this)
   have q28 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q12 5 q11 11 rfl rfl) q27
   have q38 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q40 := fun (q1 : ¬Grow 2 q3 (hnatCast n)) => have q24 := (fun (q17 : Tropic.Promo q5 true q3 q7) => have q19 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q17) (Tropic.Step.cmp_z q5 q6 q3 (hnatCast n) q1) :);
     have q20 := (Tropic.Mag.strong _ _ q6 _ _ _ (Tropic.spot_intro q5 q12 3 q7 11 rfl rfl) _ _ q18 q8 q19 :); have q21 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q12 1 q3 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 3 q7 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q17) (Tropic.Step.cmp_z q5 q6 q3 (hnatCast n) q1) (Tropic.Mag.rootMark q5 q6) :); have q23 := (Tropic.Mag.forceOut _ _ _ q6 _ _ q18 _ _
     (Tropic.spot_intro q5 q12 1 q3 11 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q8) _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 3 q7 11 rfl rfl) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q25 :); have q32 := (fun (q30 : Tropic.Good q5 true true q3) =>
     have q31 := (Tropic.Step.sign_zero q5 q3 (@And.left _ _ this) q30 :); (Tropic.Step.cmp_z q5 q6 q3 (hnatCast n) q1 q31 :) :); have q34 := (fun (q9 : ¬Tropic.Cmp q5 q6 q3 (logHouse A)) => have q29 := (Tropic.Lin.plus q5 q12 true q3
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q28 :); (Tropic.Lin.finish q5 q12 true q3 true (Tropic.Pack.spot (Nat.pow 11 1))
     (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q32 :) :);
     have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z q5 q6 q3 (hnatCast n) q1) :); have q36 := (Tropic.Mag.weak _ _ _ q6 _ _ q13 _ _ q18 (Good.bound h) q35 (Tropic.Mag.rootMark q5 q6) :);
     have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q3 11 rfl rfl) _ _ q13 (Classical.byContradiction q34) (Tropic.Step.cmp_z q5 q6 q3 (hnatCast n) q1) (Tropic.Mag.rootMark q5 q6) :);
     have q39 := (Tropic.Mag.forceOut _ _ _ q6 _ _ q18 _ _ (Tropic.spot_intro q5 q12 1 q3 11 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q8) _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

set_option maxHeartbeats 4000000 in
theorem short_kernel {ε : ℝ} (he : 0 < ε) (h : A.Good n) (p : A.Pure) :
    ∃ B : Op S K G, B.Good n ∧ B.Pure ∧ A*B = 0 ∧ 1-ε ≤ A.rank + B.rank := by
  let c : ℝˢ := std (4 * HR.rad K + rdLog K / 2 + 2) + (htM A.matrix + 3) / std ε
  have cb : c ≼ (n : ℝˢ) := by
    have e : (std ε : ℝˢ)⁻¹ = std (ε⁻¹) := by (suffices q0 : ε⁻¹ = ε⁻¹ from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                  have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std ε) _ (fun i => ε) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ ε)
                                                  have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (std ε)) _ q2
                                                  have q4 := Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ (ε⁻¹))
                                                  exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); rfl
    unfold c; rw [div_eq_mul_inv _ (std ε),e]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q4 := std (4 * HR.rad K + rdLog K / 2 + 2)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q6 := htM (matrix A) + 3
     let q7 := q6 * std ε⁻¹
     let q8 := q4 + q7
     have q9 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := Tropic.Step.two q11
     let q13 := Tropic.Step.one q11
     have q14 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (hnatCast n) q13) q9 (@Fits.large _ _ qi5)
     let q15 : (Tropic.Basis q11) := { base := 15, env := Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => hnatCast n) fun h => q8) (Tropic.fork q11 2 (fun h => q13) fun h => q6)) (Tropic.fork q11 5 (Tropic.fork q11 4
       (fun h => std ε⁻¹) fun h => q7) (Tropic.fork q11 6 (fun h => htM (matrix A)) (Tropic.fork q11 7 (fun h => q4) fun h => 3))) }
     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q15 2 q13 15 rfl rfl)
     have q17 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q16)
     have q19 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 q4 _ (@Tropic.spot_intro q11 q15 7 q4 15 rfl rfl) q7 _ (Tropic.spot_intro q11 q15 5 q7 15 rfl rfl) q8 _
       (Tropic.spot_intro q11 q15 1 q8 15 rfl rfl) rfl))
     have q21 := Tropic.spot_intro q11 q15 0 (hnatCast n) 15 rfl rfl
     have q24 := fun (q22 : Tropic.Good q11 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
     have q25 := Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q11 q15 2 q13 15 rfl rfl) _ _ q21 q14 q24
     have q39 := Tropic.spot_intro q11 q15 6 (htM (matrix A)) 15 rfl rfl
     have q41 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q15 8 3 15 rfl rfl) _ _ (Tropic.spot_intro q11 q15 2 q13 15 rfl rfl) _ _ (Tropic.Op.castRow q11 3)
     have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ q39 _ _ (Tropic.spot_intro q11 q15 8 3 15 rfl rfl) q6 _ (Tropic.spot_intro q11 q15 3 q6 15 rfl rfl) rfl))
     have q69 := Tropic.checked q11 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
     have q71 := fun (q1 : ¬Grow 2 q8 (hnatCast n)) => have q31 := (fun (q20 : Tropic.Cmp q11 q12 q8 q4) => have q26 := (Tropic.Step.cmp_link _ _ _ _ q20 (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) :);
       have q27 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q15 7 q4 15 rfl rfl) _ _ (Tropic.spot_intro q11 q15 2 q13 15 rfl rfl) (@And.left _ _ (@trop_std _)) q26 (Tropic.Mag.rootMark q11 q12) :);
       have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q15 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q11 q15 7 q4 15 rfl rfl) q20 (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) (Tropic.Mag.rootMark q11 q12) :);
       have q29 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) :); have q30 := (Tropic.Mag.forceOut _ _ _ q12 _ _ q21 _ _ (Tropic.spot_intro q11 q15 1 q8 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q14) _ q29
       (@Tropic.checked q11 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q15 7 q4 15 rfl rfl) q31 :); have q36 := (fun
       (q18 : ¬Tropic.Cmp q11 q12 q8 q7) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q15 5 q7 15 rfl rfl) q18 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q32
       (Tropic.Pack.spot (Nat.pow 15 5)) q33 :); (Tropic.Lin.finish q11 q15 false q8 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q11 q15 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))))
       (Tropic.Lin.plus _ _ _ _ _ q19 _ q34) 0 (@Tropic.checked q11 q15 _ 15 rfl rfl) (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
       (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) :); have q38 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q15 3 q6 15 rfl rfl) _ _ (Tropic.spot_intro q11 q15 4 (std ε⁻¹) 15 rfl rfl) _ _
       (Tropic.spot_intro q11 q15 5 q7 15 rfl rfl) rfl q37 :); have q47 := (fun (q44 : Tropic.Good q11 false false (std ε⁻¹)) => have q45 := (Tropic.Step.prod_right q11 q6 (std ε⁻¹) q7 rfl q44 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q36) (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) q45 :) :); have q48 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q15 4 (std ε⁻¹) 15 rfl rfl) _ _ (Tropic.spot_intro q11 q15 2 q13 15 rfl rfl)
       (@And.left _ _ (@trop_std _)) q47 (Tropic.Mag.rootMark q11 q12) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q15 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q11 q15 5 q7 15 rfl rfl) (Classical.byContradiction q36)
       (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) (Tropic.Mag.rootMark q11 q12) :); have q53 := (fun (q50 : Tropic.Good q11 false false q6) => have q51 := (Tropic.Step.prod_left q11 q6 (std ε⁻¹) q7 rfl q50 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) q51 :) :); have q58 := (fun (q43 : Tropic.Cmp q11 q12 q6 q13) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q11 q15 3 q6 15 rfl rfl) _ _ (Tropic.spot_intro q11 q15 2 q13 15 rfl rfl) q43 q53 (Tropic.Mag.rootMark q11 q12) :); have q55 := (Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.plus _ _ _ _ q49 _ q54) :);
       have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q15 q12 _ q17 _ (@Tropic.Mag.plus q11 q15 q12 _ (Tropic.Mag.ofUnit _ _ q12 _ q38) _ q25)) _ q55 :); have q57 := (Tropic.Mag.forceOut _ _ _ q12 _ _ q21 _ _
       (Tropic.spot_intro q11 q15 1 q8 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q14) _ q56 (@Tropic.checked q11 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q11 q15 2 q13 15 rfl rfl) q58 :); have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q59 3 :); have q64 := (fun (q40 : ¬Tropic.Cmp q11 q12 q6 (htM (matrix A))) =>
       have q61 := (Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q39 q40) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q42) _ q61 :);
       (Tropic.Lin.finish q11 q15 false q6 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q11 q15 3 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 3) (Tropic.Pack.spot (Nat.pow 15 6)))) q62 0 (@Tropic.checked q11 q15 _ 15 rfl rfl) q53 :) :);
       have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q53 :); have q66 := (Tropic.Mag.weak _ _ _ q12 _ _ q39 _ _ q21 (@htM_bounded _ _ _ _ _ _ ne _ qi4 _ qi5 h) q65 (Tropic.Mag.rootMark q11 q12) :);
       have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q38) _ q66 :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q67) _ (@Tropic.Mag.plus q11 q15 q12 _ q48 _ (@Tropic.Mag.plus q11 q15 q12 _ q49 _
       (@Tropic.Mag.weak q11 q15 q12 q12 q6 _ (Tropic.spot_intro q11 q15 3 q6 15 rfl rfl) _ _ q39 (Classical.byContradiction q64) q53 (Tropic.Mag.rootMark q11 q12)))) :); have q70 := (Tropic.Mag.forceOut _ _ _ q12 _ _ q21 _ _
       (Tropic.spot_intro q11 q15 1 q8 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q14) _ q68 q69 :); (Tropic.Mag.finish _ _ q70 :)
     exact Classical.byContradiction q71)
  obtain ⟨M,cn,m,ok,b,r⟩ :
      ∃ M : HMatrix S S K, 0 ≤ c ∧ A.matrix * M = 0 ∧ (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) K) (fun ρ => Square.Integral (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Matrix (delta% ρ.2) (delta% ρ.2) K) (HMatrix S S K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) M)) ∧
      (@Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) K) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix
        (delta% ρ.2) (delta% ρ.2) K) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) => ∀ (i : (delta% (delta% (delta% ρ.1).1).2)), ∀ (j : (delta% (delta% (delta% ρ.1).1).2)), ∀ (v : Arch K), @LE.le ℝ _
        (‖DFunLike.coe v ((delta% (delta% ρ.1).2) i j)‖) (@Real.exp (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 4) (@instOfNatAtLeastTwo ℝ (nat_lit 4) _ (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2))))) (HR.rad K)) (@HDiv.hDiv ℝ ℝ ℝ _ (rdLog K) (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0))))))) (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @Nat.instAtLeastTwoHAddOfNat _
             (@Nat.instNeZeroSucc 0)))))) ((rowHt (Matrix.map (delta% ρ.2) fun (a : MonoidAlgebra K G) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) + Nat.cast (nat_lit 3)) / ε)))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) K) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) K) (HMatrix S S K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) M) A)) ∧
      std (1-ε) * (hcard S : ℝˢ) ≤ A.rawRank + (rk M : ℝˢ) := by
    have i := h.integral
    unfold c; (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), IsIntegral ℤ (DFunLike.coe (A i j).coeff g)) → ∀ (capture : Fintype S), ∃ (M : Matrix S S K), OfNat.ofNat (nat_lit 0) ≤ OfNat.ofNat
                 (nat_lit 4) * HR.rad K + rdLog K / OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 2) + (rowHt (Matrix.map A fun (a : MonoidAlgebra K G) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) + Nat.cast
                 (nat_lit 3)) / ε ∧ (Matrix.map A fun (a : MonoidAlgebra K G) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) * M = OfNat.ofNat (nat_lit 0) ∧ Square.Integral M ∧ (∀ (i j : S) (v : Arch K), ‖DFunLike.coe v
                 (M i j)‖ ≤ Real.exp (OfNat.ofNat (nat_lit 4) * HR.rad K + rdLog K / OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 2) + (rowHt (Matrix.map A fun (a : MonoidAlgebra K G) => DFunLike.coe a.coeff (OfNat.ofNat
                 (nat_lit 1))) + Nat.cast (nat_lit 3)) / ε)) ∧ (OfNat.ofNat (nat_lit 1) - ε) * Nat.cast (Nat.card S) ≤ Nat.cast (Matrix.rank (Matrix.map A fun (a : MonoidAlgebra K G) => DFunLike.coe a.coeff (OfNat.ofNat
                 (nat_lit 1)))) + Nat.cast (Matrix.rank M) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 qi3 qi4 _
                  let q10 := opObj S K G
                  let q23 := HMatrix S S K
                  let q27 := fixed ℝ
                  have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                  have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q31 := std (4 * HR.rad K + rdLog K / 2 + 2)
                  have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                  let q33 := htM (matrix A) + 3
                  let q34 := q33 / std ε
                  have q35 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q33 (std ε)
                  have q36 := @instAddHy._proof_1 ℝ Real.instAdd (htM (matrix A)) 3
                  have q52 := fun (q37 : ShelfModel.Stage) => have q50 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q37 S q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q38
                    (@Transfer.Prog.models_empty q37) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Matrix ρ.1.2 ρ.2 K) _ _ q41 :); have q49 := (fun (q43 : Reidx q37) (q44 : (i : ShelfModel.Sample) → Matrix (q38 (q43.run i)) (q38 (q43.run i)) K) (q45 : Rep q43.stage (matrix A) q44) =>
                    have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q38 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q39 q43) :); have q47 := (Transfer.Prog.models_push _
                    (fun ρ => Matrix ρ.2 ρ.2 K) q23 _ (matrix A) _ q44 q46 q45 :); have q48 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rowHt ρ.2) _ q27 _ q47 (@Transfer.tr_std q43.stage Type ℝ) :);
                    (Transfer.doneBase q43.stage _ q48 :) :); (Transfer.discharge _ _ q23 _ _ q42 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 1) Type) q50 :)
                  have q75 := @HMatrix.instZeroEl._proof_1 S S K instMulZeroClassOfSemiring.toZero
                  let q77 := 1 - ε
                  have q78 := @instMulHy._proof_1 ℝ Real.instMul (std q77) (hnatCast (hcard S))
                  have q86 := @hnatCast._proof_1 ℝ Real.instNatCast (rawRank A)
                  have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                    (MonoidAlgebra K G)) _ _ q5 :); have q132 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) =>
                    have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _
                    (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q12 :);
                    have q131 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q14.run i))) (g : G), IsIntegral ℤ (DFunLike.coe (q8 (q14.run i) i_1 j).coeff g)) => have q129 := (fun
                    (q16 : Reidx q14.stage) (q17 : (i : ShelfModel.Sample) → Fintype (q2 (q7.run (q14.run (q16.run i))))) (q18 : Rep q16.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q7.run (q14.run
                    (q16.run i))))) idxFin q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                    (Rep.reidx (Rep.reidx q3 q7) q14) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx
                    (Rep.reidx q3 q7) q14) q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q20 :); have q124 := (fun (q22 : Obj.El q23) (q24 : Reidx q16.stage) (q25 : (i : ShelfModel.Sample) → Matrix (q2
                    (q7.run (q14.run (q16.run (q24.run i))))) (q2 (q7.run (q14.run (q16.run (q24.run i))))) K) (q26 : Rep q24.stage q22 q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ 0 _ (fun i => 0)
                    (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage ℝ 0) :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q16) q24 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run (q16.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q53 :); have q55 := (Rep.reidx (@Rep.reidx _ q10 _ A _
                    (@Rep.reidx _ q10 _ A q8 q9 q14) q16) q24 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q14.run (q16.run (q24.run i)))) q54 q55 :);
                    have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _ q56 :); have q58 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 K) q23
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (matrix A) (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run (q16.run (q24.run i))))⟩) (fun i => Matrix.map (q8 (q14.run (q16.run
                    (q24.run i)))) fun a => DFunLike.coe a.coeff 1) q54 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (htM
                    (matrix A)) _ (fun i => rowHt (Matrix.map (q8 (q14.run (q16.run (q24.run i)))) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q24.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℝ) q27 _ 3 _ (fun i => Nat.cast 3) q60 (@Transfer.tr_std q24.stage ℝ (Nat.cast 3)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q33 _ (fun i => rowHt (Matrix.map (q8 (q14.run (q16.run (q24.run i))))
                    fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q61) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (std ε) _ (fun i =>
                    ε) q62 (@Transfer.tr_std q24.stage ℝ ε) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q31 _ (fun i => 4 * HR.rad K + rdLog K / 2 + 2) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std _ ℝ _) :);
                    have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q34 _ (fun i => (rowHt (Matrix.map (q8 (q14.run (q16.run (q24.run i)))) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε) q64
                    (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q63) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q31 q34) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _
                    (q31 + q34) _ (fun i => 4 * HR.rad K + rdLog K / 2 + 2 + (rowHt (Matrix.map (q8 (q14.run (q16.run (q24.run i)))) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε) q28 q66 :); have q68 := (Transfer.Prog.tr_readProp _
                    (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q67 :); have q69 := (@HMatrix.mul._proof_1 S S S K Field.toSemifield.toDivisionSemiring.toSemiring qi3 (matrix A) q22 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run (q16.run (q24.run i))))) q54 q53 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run
                    (q16.run (q24.run i))))) q70 q53 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q17 (q24.run i)) q71 (Rep.reidx q18 q24) :);
                    have q73 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) q23 (Transfer.Prog.push
                    ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (matrix A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                    (q7.run (q14.run (q16.run (q24.run i))))⟩, q2 (q7.run (q14.run (q16.run (q24.run i))))⟩, q2 (q7.run (q14.run (q16.run (q24.run i))))⟩, q17 (q24.run i)⟩) (fun i => Matrix.map (q8 (q14.run (q16.run (q24.run i)))) fun a =>
                    DFunLike.coe a.coeff 1) q72 q57 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) q23 _ q22 _ q25 q73 q26 :); have q76 := (Transfer.tr_eq _ _ (matrix A * q22) _ _ _
                    (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q74) (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q70) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (std q77) _ (fun i => q77) (@Transfer.Prog.models_empty q24.stage)
                    (@Transfer.tr_std q24.stage ℝ q77) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q54 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2
                    (q7.run (q14.run (q16.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage) q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q81 :);
                    have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (hnatCast (hcard S)) _ (fun i => Nat.cast (Nat.card (q2 (q7.run (q14.run (q16.run (q24.run i))))))) q79 q82 :); have q84 := (Transfer.Prog.models_push _
                    (fun ρ => ℝ) q27 _ (std q77 * hnatCast (hcard S)) _ (fun i => q77 * Nat.cast (Nat.card (q2 (q7.run (q14.run (q16.run (q24.run i))))))) (@Transfer.Prog.models_empty q24.stage)
                    (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q83) :); have q85 := (@instAddHy._proof_1 ℝ Real.instAdd (hnatCast (rawRank A)) (hnatCast (rk q22)) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ q10 _ A _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q54 (Rep.reidx q18 q24)) q55) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                    (fixed ℕ) _ (rawRank A) _ (fun i => Matrix.rank (Matrix.map (q8 (q14.run (q16.run (q24.run i)))) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q24.stage) q87 :); have q89 := (Transfer.Prog.models_push _
                    (fun ρ => ℝ) q27 _ (hnatCast (rawRank A)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q8 (q14.run (q16.run (q24.run i)))) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q24.stage)
                    (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q88) :); have q111 := (fun (q90 : ShelfModel.Stage) => have q109 := (fun (q91 : ShelfModel.Sample → Type) (q92 : Rep q90 S q91) => have q107 := (fun (q93 : Reidx q90)
                    (q94 : (i : ShelfModel.Sample) → Fintype (q91 (q93.run i))) (q95 : Rep q93.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q91 (q93.run i))) idxFin q94) => have q96 := (Transfer.Prog.models_push _
                    (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q91 (q93.run i)) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q92 q93) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ S _ (fun i => q91 (q93.run i)) q96 (Rep.reidx q92 q93) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q97 :); have q106 := (fun (q99 : Reidx q93.stage)
                    (q100 : (i : ShelfModel.Sample) → Matrix (q91 (q93.run (q99.run i))) (q91 (q93.run (q99.run i))) K) (q101 : Rep q99.stage q22 q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ S _ (fun i => q91 (q93.run (q99.run i))) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx (Rep.reidx q92 q93) q99) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
                    (FintObj S) _ idxFin _ (fun i => q94 (q99.run i)) q102 (Rep.reidx q95 q99) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 K) q23 _ q22 _ q100 q103 q101 :); have q105 := (Transfer.Prog.fits _
                    (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 K) => @Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2) _ (fixed ℕ) _ q104 (@Transfer.tr_std q99.stage Type ℕ) :);
                    (Transfer.doneBase q99.stage _ q105 :) :); (Transfer.discharge _ _ q23 _ _ q98 q106 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q90 _ _ _ _ (@Transfer.Prog.models_push q90
                    (PUnit.{1}) _ _ _ S _ q91 (@Transfer.Prog.models_empty q90) q92)) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q90 (Type 1) Type) q109 :) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Transfer.doneClose _ _ q111) _ (@Transfer.Prog.models_push _ _ _ q23 _ q22 _ q25 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q54 (Rep.reidx q18 q24)) q26) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                    (fixed ℕ) _ (rk q22) _ (fun i => Matrix.rank (q25 i)) (@Transfer.Prog.models_empty q24.stage) q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (rk q22)) _ q113 :);
                    have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (hnatCast (rk q22)) _ (fun i => Nat.cast (Matrix.rank (q25 i))) q89 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (hnatCast
                    (rawRank A) + hnatCast (rk q22)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q8 (q14.run (q16.run (q24.run i)))) fun a => DFunLike.coe a.coeff 1)) + Nat.cast (Matrix.rank (q25 i))) q84
                    (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q115) :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                    Matrix ρ.2 ρ.2 K) q23 _ q22 _ q25 q54 q26 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q14.run (q16.run (q24.run i)))) q118 q55 :);
                    have q120 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2) (v : Arch K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp (4 * HR.rad K + rdLog K / 2 + 2 + (rowHt (Matrix.map ρ.2 fun a =>
                    DFunLike.coe a.coeff 1) + Nat.cast 3) / ε)) _ _ q119 :); have q121 := (Transfer.Prog.tr_readProp _ (fun ρ => Square.Integral ρ.2) _ _ q118 :); have q122 := (Transfer.tr_and _ _ _ _ q121
                    (Transfer.tr_and _ _ _ _ q120 q117) :); (Transfer.tr_and _ _ _ _ q68 (Transfer.tr_and _ _ _ _ q76 q122) :) :); have q125 := (@Transfer.tr_ex q16.stage q23 (fun i => Matrix (q2 (q7.run (q14.run (q16.run i)))) (q2 (q7.run
                    (q14.run (q16.run i)))) K) (fun M => 0 ≤ q31 + q34 ∧ matrix A * M = 0 ∧ Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 K) (fun ρ => Square.Integral ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                    (fun ρ => Matrix ρ.2 ρ.2 K) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) M) ∧ Transfer.Prog.readProp
                    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 K) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.1.2) (v : Arch K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp (4 * HR.rad K + rdLog K / 2 + 2 + (rowHt
                    (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 K) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q10 (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 K) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) M) A) ∧ std q77 * hnatCast (hcard S) ≤ hnatCast
                    (rawRank A) + hnatCast (rk M)) (fun i M => 0 ≤ 4 * HR.rad K + rdLog K / 2 + 2 + (rowHt (Matrix.map (q8 (q14.run (q16.run i))) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε ∧ (Matrix.map (q8 (q14.run (q16.run i)))
                    fun a => DFunLike.coe a.coeff 1) * M = 0 ∧ Square.Integral M ∧ (∀ (i_1 j : q2 (q7.run (q14.run (q16.run i)))) (v : Arch K), ‖DFunLike.coe v (M i_1 j)‖ ≤ Real.exp (4 * HR.rad K + rdLog K / 2 + 2 + (rowHt (Matrix.map (q8
                    (q14.run (q16.run i))) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε)) ∧ q77 * Nat.cast (Nat.card (q2 (q7.run (q14.run (q16.run i))))) ≤ Nat.cast (Matrix.rank (Matrix.map (q8 (q14.run (q16.run i))) fun a =>
                    DFunLike.coe a.coeff 1)) + Nat.cast (Matrix.rank M)) q21 q124 :); have q127 := (fun (q126 : ShelfModel.Sample) => q0 (q15 (q16.run q126)) (q17 q126) :); (Transfer.doneBase q16.stage _
                    (Transfer.finish _ _ q125 q127) :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _)
                    (@Rep.reidx _ _ _ S _ (Rep.reidx q3 q7) q14))) q129 :) :); (Transfer.dischargeProof _ _ _ i _ q13 q131 :) :); (Transfer.discharge _ _ q10 _ _ q6 q132 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q133 :)
                  exact Transfer.doneClose _ _ q135); rename_i qc2 _ qc0; clear S qc2 ne A qc0 short_kernel h p c cb i; intro S A i capture)
    let X := A.map fun a => a.coeff 1
    have d := rdLog_nonneg K
    have f := HR.one_le_rad K
    have u := rowHt_nonneg X
    have l : 0 ≤ (rowHt X + 3) / ε := by positivity
    obtain ⟨B,k⟩ := exists_short X (4 * HR.rad K + rdLog K / 2 + 2 + (rowHt X+3)/ε)
      (fun _ _ => i _ _ _) (by linarith) (ε := ε) (by linarith) (by field_simp; nlinarith)
    rw [Nat.card_eq_fintype_card]; push_cast
    exact ⟨B,by dsimp [X] at *; linarith,k⟩
  have bd : (ofMatrix M : Op S K G).Bdd c := by
    classical
    unfold c; (suffices q0 : ∀ {S : Type} (M : Matrix S S K) {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (v : Arch K), ‖DFunLike.coe v (M i j)‖ ≤ Real.exp (OfNat.ofNat (nat_lit 4) * HR.rad K + rdLog K / OfNat.ofNat
                 (nat_lit 2) + OfNat.ofNat (nat_lit 2) + (rowHt (Matrix.map A fun (a : MonoidAlgebra K G) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) + Nat.cast (nat_lit 3)) / ε)) → ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v
                 (DFunLike.coe (Matrix.map M (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1))) i j).coeff g)‖ ≤ Real.exp (OfNat.ofNat (nat_lit 4) * HR.rad K + rdLog K / OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 2) + (rowHt (Matrix.map A
                 fun (a : MonoidAlgebra K G) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) + Nat.cast (nat_lit 3)) / ε) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 _ qi3 _
                  let q4 := GermKit.U.standard Type
                  let q11 := HMatrix S S K
                  let q18 := opObj S K G
                  have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                  have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
                  let q31 := std (4 * HR.rad K + rdLog K / 2 + 2)
                  let q32 := fixed ℝ
                  have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                  let q34 := htM (matrix A) + 3
                  let q35 := q34 / std ε
                  have q36 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q34 (std ε)
                  have q37 := @instAddHy._proof_1 ℝ Real.instAdd (htM (matrix A)) 3
                  have q53 := fun (q38 : ShelfModel.Stage) => have q51 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 S q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q39
                    (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q39 q41 q40 :); have q43 := (@Transfer.Prog.rep_readType q38 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                    Matrix ρ.1.2 ρ.2 K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q29 S) (fun i => ⟨⟨PUnit.unit, q39 i⟩, q39 i⟩) q42 :); have q50 := (fun (q44 : Reidx q38) (q45 : (i : ShelfModel.Sample) → Matrix (q39
                    (q44.run i)) (q39 (q44.run i)) K) (q46 : Rep q44.stage (matrix A) q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q39 (q44.run i)) (@Transfer.Prog.models_empty q44.stage)
                    (Rep.reidx q40 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 K) q11 _ (matrix A) _ q45 q47 q46 :); have q49 := (@Transfer.Prog.fits q44.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 K)
                    (fun ρ => ℝ) (fun ρ => rowHt ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 K) q11 q29 (matrix A)) q32 (fun i => ⟨⟨PUnit.unit, q39 (q44.run i)⟩, q45 i⟩) q48
                    (@Transfer.tr_std q44.stage Type ℝ) :); (Transfer.doneBase q44.stage _ q49 :) :); (Transfer.discharge _ _ q11 _ _ q43 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q51 :)
                  let q64 := q31 + q35
                  have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                    have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q6 :); have q71 := (fun (q8 : Reidx q1)
                    (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) K) (q10 : Rep q8.stage M q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
                    (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) q12 (Rep.reidx q3 q8) :); have q14 := (Transfer.Prog.rep_readType _
                    (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q13 :); have q70 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i))) (MonoidAlgebra K G))
                    (q17 : Rep q15.stage A q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
                    have q20 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 K) q11 _ M _ (fun i => q9 (q15.run i)) q19 (@Rep.reidx _ q11 _ M q9 q10 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2
                    (MonoidAlgebra K G)) q18 _ A _ q16 q20 q17 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2) (v : Arch K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp (4 * HR.rad K + rdLog K / 2 + 2 + (rowHt
                    (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε)) _ _ q21 :); have q69 := (fun (q25 : Reidx q15.stage) (q26 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run (q25.run i))))
                    (v : Arch K), ‖DFunLike.coe v (q9 (q15.run (q25.run i)) i_1 j)‖ ≤ Real.exp (4 * HR.rad K + rdLog K / 2 + 2 + (rowHt (Matrix.map (q16 (q25.run i)) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε)) =>
                    have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q25) :);
                    have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ q11 _ M _ _ q27 (@Rep.reidx _ q11 _ M _ (@Rep.reidx _ q11 _ M q9 q10 q15) q25)) :);
                    have q30 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q18 q29 (ofMatrix M) (fun i => ⟨PUnit.unit, q2 (q8.run (q15.run (q25.run i)))⟩) (fun i =>
                    Matrix.map (q9 (q15.run (q25.run i))) (MonoidAlgebra.single 1)) q27 q28 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _ (@Transfer.Prog.models_push _ _ _ q18 q29 A _ _ q27
                    (@Rep.reidx _ q18 _ A q16 q17 q25)) :); have q55 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 K) q11 q29 (matrix A) (fun i => ⟨PUnit.unit, q2 (q8.run (q15.run (q25.run i)))⟩)
                    (fun i => Matrix.map (q16 (q25.run i)) fun a => DFunLike.coe a.coeff 1) q27 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℝ) q32 _ (htM (matrix A)) _ (fun i => rowHt (Matrix.map (q16 (q25.run i)) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q25.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ 3 _
                    (fun i => Nat.cast 3) q57 (@Transfer.tr_std q25.stage ℝ (Nat.cast 3)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q34 _ (fun i => rowHt (Matrix.map (q16 (q25.run i)) fun a =>
                    DFunLike.coe a.coeff 1) + Nat.cast 3) (@Transfer.Prog.models_empty q25.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q58) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (std ε) _ (fun i => ε) q59
                    (@Transfer.tr_std q25.stage ℝ ε) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q31 _ (fun i => 4 * HR.rad K + rdLog K / 2 + 2) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std _ ℝ _) :);
                    have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q35 _ (fun i => (rowHt (Matrix.map (q16 (q25.run i)) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε) q61 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q60) :);
                    have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q31 q35) _ q62 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q64 _ (fun i => 4 * HR.rad K + rdLog K / 2 + 2 + (rowHt
                    (Matrix.map (q16 (q25.run i)) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε) q30 q63 :); have q66 := (@Transfer.Prog.tr_readProp q25.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
                    (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
                    (MonoidAlgebra K G)) (fun ρ => ℝ) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q18 q29 (ofMatrix M)) q64) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run
                    (q25.run i)))⟩, Matrix.map (q9 (q15.run (q25.run i))) (MonoidAlgebra.single 1)⟩, 4 * HR.rad K + rdLog K / 2 + 2 + (rowHt (Matrix.map (q16 (q25.run i)) fun a => DFunLike.coe a.coeff 1) + Nat.cast 3) / ε⟩) q65 :);
                    have q68 := (Transfer.finish (Bdd (G := G) (ofMatrix M) q64) _ q66 (fun (q67 : ShelfModel.Sample) => q0 _ (q26 q67)) :); (Transfer.doneBase q25.stage _ q68 :) :); (Transfer.dischargeProof _ _ _ b _ q24 q69 :) :);
                    (Transfer.discharge _ _ q18 _ _ q14 q70 :) :); (Transfer.discharge _ _ q11 _ _ q7 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :)
                  exact Transfer.doneClose _ _ q74); rename_i qc2 _ qc0; clear S qc2 ne A qc0 short_kernel h p c cb M cn m ok b r; intro S M A b)
    intro i j g v
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split; exact b i j v; simp; positivity
  refine ⟨ofMatrix M, ⟨(pure_ofMatrix _).supp, ?_, ?_⟩, pure_ofMatrix _, ?_, ?_⟩
  · classical
    (suffices q0 : ∀ {S : Type} (M : Matrix S S K), Square.Integral M → ∀ (i j : S) (g : G), IsIntegral ℤ (DFunLike.coe (Matrix.map M (MonoidAlgebra.single 1) i j).coeff g) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _ _ _
        have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q5 :);
          have q22 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) K) (q9 : Rep q7.stage M q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
          (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 K) (HMatrix S S K) _ M _ q8 q10 q9 :);
          have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Square.Integral ρ.2) _ _ q11 :); have q21 := (fun (q13 : Reidx q7.stage) (q14 : ∀ (i : ShelfModel.Sample), Square.Integral (q8 (q13.run i))) =>
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :);
          have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q15 (@Rep.reidx _ _ _ M q8 q9 q13)) :); have q17 := (@Transfer.Prog.models_push q13.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (ofMatrix M) (fun i => ⟨PUnit.unit, q2 (q7.run
          (q13.run i))⟩) (fun i => Matrix.map (q8 (q13.run i)) (MonoidAlgebra.single 1)) q15 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q17 :);
          have q20 := (Transfer.finish (Integral (G := G) (ofMatrix M)) _ q18 (fun (q19 : ShelfModel.Sample) => q0 _ (q14 q19)) :); (Transfer.doneBase q13.stage _ q20 :) :); (Transfer.dischargeProof _ _ _ ok _ q12 q21 :) :);
          (Transfer.discharge _ _ (HMatrix S S K) _ _ q6 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
        exact Transfer.doneClose _ _ q26); rename_i qc2 _ qc0; clear S qc2 ne A qc0 short_kernel h p c cb M cn m ok b r bd; intro S M ok)
    intro i j g
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split; exact ok i j; exact isIntegral_zero
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := logHouse (G := G) (ofMatrix M)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.two q6
     have q8 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast n) fun h => q3) (Tropic.fork q6 2 (fun h => c) fun h => Tropic.Op.sub q6 q3 c) }) 2 c 7 rfl rfl
     have q9 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast n) fun h => q3) (Tropic.fork q6 2 (fun h => c) fun h => Tropic.Op.sub q6 q3 c) }) 3 (Tropic.Op.sub q6 q3 c) 7 rfl rfl
     have q10 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 c)) (Tropic.Op.leSub q6 q3 c) (Bdd.logHouse_le bd cn)
     have q14 := @logHouse_nonneg S _ G _ qi2 qi3 qi4 (ofMatrix M)
     have q20 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast n) fun h => q3) (Tropic.fork q6 2 (fun h => c) fun h => Tropic.Op.sub q6 q3 c) }) 0 (hnatCast n) 7 rfl rfl
     have q21 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast n) fun h => q3) (Tropic.fork q6 2 (fun h => c) fun h => Tropic.Op.sub q6 q3 c) }) 1 q3 7 rfl rfl
     have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast n) fun h => q3) (Tropic.fork q6 2 (fun h => c) fun h => Tropic.Op.sub q6 q3 c) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q25 := fun (q1 : ¬Grow 2 q3 (hnatCast n)) => have q16 := (fun (q13 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z q6 q7 q3 (hnatCast n) q1 (Tropic.Step.sign_zero q6 q3 q14 q13) :); have q18 := (fun
       (q4 : ¬Tropic.Cmp q6 q7 q3 c) => have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q8 q4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
       (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 q10) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) c _ (@Tropic.spot_intro q6 _ 2 c 7 rfl rfl) q3 _
       (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 c))) _ q11 :); (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast n) fun h => q3) (Tropic.fork q6 2 (fun h => c) fun h =>
       Tropic.Op.sub q6 q3 c) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q12 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :) :);
       have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 q7 q3 (hnatCast n) q1) :); have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q7 q7 c _ q8 _ _ q20 cb q19
       (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 _ q7 q7 q3 _ q21 c _ q8 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 q7 q3 (hnatCast n) q1) (@Tropic.Mag.rootMark q6 q7)) :);
       have q24 := (Tropic.Mag.forceOut _ _ _ q7 _ _ q20 _ _ q21 q1 (Tropic.Step.cmp_link q6 q7 c (hnatCast n) cb q19) _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
     exact Classical.byContradiction q25)
  · rw [←p.ofMatrix_matrix, ←ofMatrix_mul,m,ofMatrix_zero]
  · apply ((HasSt.of_std _).le ((rank_hasSt _).add (rank_hasSt _))).mpr
    rw [←add_div, ←rk_matrix (ofMatrix _), matrix_ofMatrix]
    exact .of_le ((le_div_iff₀ card_cast_pos).mpr r)

theorem rat_kernel {ε : ℝ} (he : 0 < ε) (h : A.Rat n) (p : A.Pure) :
    ∃ B : Op S K G, B.Rat n ∧ B.Pure ∧ A*B = 0 ∧ 1-ε ≤ A.rank + B.rank := by
  obtain ⟨x,hx,_,g⟩ := h
  obtain ⟨B,b,q,k,r⟩ := short_kernel he g ((pure_scalar x).mul p)
  refine ⟨B,b.rat,q,?_, r.trans (add_le_add ?_ le_rfl)⟩
  · replace k := congrArg (scalar x⁻¹ * ·) k
    rw [mul_zero, ←mul_assoc, ←mul_assoc, ←scalar_mul, inv_mul_cancel₀ hx,
      scalar_one, one_mul] at k
    exact k
  · exact (pure_scalar x).rank_mul_le_right p

end OAI.NumberTheory.ShaFiniteness.Op.Short
