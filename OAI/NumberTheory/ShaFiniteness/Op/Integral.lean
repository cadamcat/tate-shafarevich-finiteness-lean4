-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Support
public import OAI.NumberTheory.RankCircuits.Place.Basic

/-! # Integrality of operators -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {p : Nat.Primes} {v : FinEmb K p}

/-- Entries are 0 or appear in the other operator. -/
def From {S' : NSA.Obj.{0}} {G' : Type} (A : Op S K G) (B : Op S' K G') : Prop :=
  ∀ i j g, A.coeff i j g = 0 ∨ ∃ i' j' g', A.coeff i j g = B.coeff i' j' g'

theorem piece_from (A : Op S K G) (g : G) : (A.piece g).From A := by
  intro i j h; rw [coeff_piece]; split
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl rfl

theorem From.integral {S' : NSA.Obj.{0}} {G' : Type} {C : Op S' K G'}
    (h : A.From C) (k : C.Integral) : A.Integral := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {S' : Type} {C : Matrix S' S' (MonoidAlgebra K G')}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (A i j).coeff g = DFunLike.coe
     (C i' j').coeff g') → (∀ (i j : S') (g : G'), IsIntegral ℤ (DFunLike.coe (C i j).coeff g)) → ∀ (i j : S) (g : G), IsIntegral ℤ (DFunLike.coe (A i j).coeff g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q104 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q102 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q8.stage S' q12) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ q12 (@Transfer.Prog.models_empty q8.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ q12 q14 q13 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G')) _ _ q15 :); have q100 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q12 (q17.run i)) (q12 (q17.run i))
        (MonoidAlgebra K G')) (q19 : Rep q17.stage C q18) => have q81 := (fun (q20 : Obj.El S) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q21.run i)))) (q23 : Rep q21.stage q20 q22) => have q79 := (fun
        (q24 : Obj.El S) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q21.run (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q17) q21) q25 :);
        have q77 := (fun (q28 : Hy G) (q29 : Reidx q25.stage) (q30 : ShelfModel.Sample → G) (q31 : Rep q29.stage q28 q30) => have q32 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _
        (@Rep.reidx _ q11 _ A q9 q10 q17) q21) q25) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q17.run (q21.run (q25.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage)
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q21) q25) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q17.run
        (q21.run (q25.run (q29.run i))))) q33 q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q20 _ (fun i => q22 (q25.run (q29.run i))) q34 (@Rep.reidx _ S _ q20 _ (@Rep.reidx _ S _ q20 q22 q23 q25) q29) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q24 _ (fun i => q26 (q29.run i)) q35 (@Rep.reidx _ S _ q24 q26 q27 q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q28 _ q30 q36 q31 :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q20 q24 q28) _ q37 :); have q39 := (Transfer.tr_eq _ _ (coeff A q20 q24 q28) _ _ _ q38 (@Transfer.tr_std q29.stage K 0) :); have q75 := (fun
        (q41 : Obj.El S') (q42 : Reidx q29.stage) (q43 : (i : ShelfModel.Sample) → q12 (q17.run (q21.run (q25.run (q29.run (q42.run i)))))) (q44 : Rep q42.stage q41 q43) => have q64 := (Rep.reidx (@Rep.reidx _ _ _ C _ (@Rep.reidx _ _ _ C _
        (@Rep.reidx _ _ _ C q18 q19 q21) q25) q29) q42 :); have q73 := (fun (q45 : Obj.El S') (q46 : Reidx q42.stage) (q47 : (i : ShelfModel.Sample) → q12 (q17.run (q21.run (q25.run (q29.run (q42.run (q46.run i)))))))
        (q48 : Rep q46.stage q45 q47) => have q53 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q21) q25) q29) q42) q46 :); have q56 := (Rep.reidx
        (@Rep.reidx _ S _ q20 _ (@Rep.reidx _ S _ q20 _ (@Rep.reidx _ S _ q20 q22 q23 q25) q29) q42) q46 :); have q71 := (fun (q49 : Hy G') (q50 : Reidx q46.stage) (q51 : ShelfModel.Sample → G') (q52 : Rep q50.stage q49 q51) =>
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q17.run (q21.run (q25.run (q29.run (q42.run (q46.run (q50.run i))))))))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q53 q50) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q17.run (q21.run (q25.run (q29.run (q42.run (q46.run (q50.run i)))))))) q54 (@Rep.reidx _ q11 _ A _
        (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ q32 q42) q46) q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q20 _ (fun i => q22 (q25.run (q29.run (q42.run (q46.run (q50.run i)))))) q55
        (Rep.reidx q56 q50) :); have q58 := (Rep.reidx (@Rep.reidx _ S _ q24 _ (@Rep.reidx _ S _ q24 _ (@Rep.reidx _ S _ q24 q26 q27 q29) q42) q46) q50 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q24 _ (fun i => q26
        (q29.run (q42.run (q46.run (q50.run i))))) q57 q58 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q42) q46) q50 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q28 _ (fun i => q30 (q42.run (q46.run
        (q50.run i)))) q59 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q20 q24 q28) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ (fun i => q12 (q17.run (q21.run (q25.run
        (q29.run (q42.run (q46.run (q50.run i)))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ S' _ (@Rep.reidx _ q4 _ S' _ (@Rep.reidx _ q4 _ S' _ (Rep.reidx q40 q29) q42) q46) q50) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G')) (opObj S' K G') _ C _ (fun i => q18 (q21.run (q25.run (q29.run (q42.run (q46.run (q50.run i))))))) q63 (Rep.reidx (Rep.reidx q64 q46) q50) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S' _ q41 _ (fun i => q43 (q46.run (q50.run i))) q65 (@Rep.reidx _ S' _ q41 _ (@Rep.reidx _ S' _ q41 q43 q44 q46) q50) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S' _ q45 _ (fun i => q47 (q50.run i)) q66 (@Rep.reidx _ S' _ q45 q47 q48 q50) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => G') (fixed G') _ q49 _ q51 q67 q52 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S' K G' qi1 C q41 q45 q49) _ q68 :); (Transfer.tr_eq _ _ (coeff A q20 q24 q28) (coeff C q41 q45 q49) _ _ q62 q69 :) :); (@Transfer.tr_ex q46.stage (fixed G') (fun i => G') (fun g' =>
        coeff A q20 q24 q28 = coeff C q41 q45 g') (fun i g' => DFunLike.coe (q9 (q17.run (q21.run (q25.run (q29.run (q42.run (q46.run i)))))) (q22 (q25.run (q29.run (q42.run (q46.run i))))) (q26 (q29.run (q42.run (q46.run i))))).coeff (q30
        (q42.run (q46.run i))) = DFunLike.coe (q18 (q21.run (q25.run (q29.run (q42.run (q46.run i))))) (q43 (q46.run i)) (q47 i)).coeff g') (@Transfer.tr_std q46.stage Type G') q71 :) :); (Transfer.tr_ex _ _ (fun j' =>
        ∃ g', coeff A q20 q24 q28 = coeff C q41 j' g') (fun i j' => ∃ g', DFunLike.coe (q9 (q17.run (q21.run (q25.run (q29.run (q42.run i))))) (q22 (q25.run (q29.run (q42.run i)))) (q26 (q29.run (q42.run i)))).coeff (q30
        (q42.run i)) = DFunLike.coe (q18 (q21.run (q25.run (q29.run (q42.run i)))) (q43 i) j').coeff g') (@Rep.reidx _ q4 _ S' _ (Rep.reidx q40 q29) q42) q73 :) :); have q76 := (Transfer.tr_ex _ _ (fun i' =>
        ∃ j' g', coeff A q20 q24 q28 = coeff C i' j' g') (fun i i' => ∃ j' g', DFunLike.coe (q9 (q17.run (q21.run (q25.run (q29.run i)))) (q22 (q25.run (q29.run i))) (q26 (q29.run i))).coeff (q30 i) = DFunLike.coe (q18 (q21.run (q25.run
        (q29.run i))) i' j').coeff g') (Rep.reidx q40 q29) q75 :); (Transfer.tr_or _ _ _ _ q39 q76 :) :); (Transfer.tr_all _ _ (fun g => coeff A q20 q24 g = 0 ∨ ∃ i' j' g', coeff A q20 q24 g = coeff C i' j' g') (fun i g => DFunLike.coe (q9
        (q17.run (q21.run (q25.run i))) (q22 (q25.run i)) (q26 i)).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run (q21.run (q25.run i))) (q22 (q25.run i)) (q26 i)).coeff g = DFunLike.coe (q18 (q21.run (q25.run i)) i' j').coeff g')
        (@Transfer.tr_std q25.stage Type G) q77 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), coeff A q20 j g = 0 ∨ ∃ i' j' g', coeff A q20 j g = coeff C i' j' g') (fun i j => ∀ (g : G), DFunLike.coe (q9 (q17.run (q21.run i))
        (q22 i) j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run (q21.run i)) (q22 i) j).coeff g = DFunLike.coe (q18 (q21.run i) i' j').coeff g') (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q21) q79 :) :);
        have q82 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), coeff A i j g = 0 ∨ ∃ i' j' g', coeff A i j g = coeff C i' j' g') (fun i i_1 => ∀ (j : q2 (q8.run (q17.run i))) (g : G), DFunLike.coe (q9
        (q17.run i) i_1 j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run i) i_1 j).coeff g = DFunLike.coe (q18 i i' j').coeff g') (Rep.reidx (Rep.reidx q3 q8) q17) q81 :); have q99 := (fun (q83 : Reidx q17.stage)
        (q84 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q17.run (q83.run i)))) (g : G), DFunLike.coe (q9 (q17.run (q83.run i)) i_1 j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run (q83.run i)) i_1 j).coeff g = DFunLike.coe (q18
        (q83.run i) i' j').coeff g') => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ (fun i => q12 (q17.run (q83.run i))) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx q13 q17) q83) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G')) (opObj S' K G') _ C _ (fun i => q18 (q83.run i)) q85 (@Rep.reidx _ _ _ C q18 q19 q83) :); have q87 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : G'), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q86 :); have q98 := (fun (q88 : Reidx q83.stage) (q89 : ∀ (i : ShelfModel.Sample) (i_1 j : q12 (q17.run (q83.run (q88.run i)))) (g : G'), IsIntegral ℤ
        (DFunLike.coe (q18 (q83.run (q88.run i)) i_1 j).coeff g)) => have q90 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q83) q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
        (q17.run (q83.run (q88.run i))))) (@Transfer.Prog.models_empty q88.stage) q90 :); have q92 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q17) q83) q88 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q17.run (q83.run (q88.run i)))) q91 q92 :); have q94 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe
        (ρ.2 i j).coeff g)) _ _ q93 :); have q96 := (fun (q95 : ShelfModel.Sample) => q0 (q84 (q88.run q95)) (q89 q95) :); (Transfer.doneBase q88.stage _ (Transfer.finish (Integral A) _ q94 q96) :) :);
        (Transfer.dischargeProof _ _ _ k _ q87 q98 :) :); (Transfer.dischargeProof _ _ _ h _ q82 q99 :) :); (Transfer.discharge _ _ (opObj S' K G') _ _ q16 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage
        (Type 1) Type) q102 :) :); (Transfer.discharge _ _ q11 _ _ q7 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q105 :)
      exact Transfer.doneClose _ _ q107); rename_i qc0; clear S qc0 A integral S' C h k; intro S A S' C h k)
  intro i j g
  rcases h i j g with e|⟨_,_,_,e⟩ <;> rw [e]
  · exact isIntegral_zero
  · exact k ..

theorem From.integralAt {S' : NSA.Obj.{0}} {G' : Type} {C : Op S' K G'}
    (h : A.From C) (k : C.IntegralAt v) : A.IntegralAt v := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {S' : Type} {C : Matrix S' S' (MonoidAlgebra K G')}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (A i j).coeff g = DFunLike.coe
     (C i' j').coeff g') → (∀ (i j : S') (g : G'), ‖DFunLike.coe v (DFunLike.coe (C i j).coeff g)‖ ≤ 1) → ∀ (i j : S) (g : G), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      let q20 := opObj S' K G'
      have q88 := primeFact p
      have q89 := FinEmb._proof_1 p
      have q90 := FinEmb._proof_2 p
      have q91 := FinEmb._proof_3 p
      have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q108 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q106 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q8.stage S' q12) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ q12 (@Transfer.Prog.models_empty q8.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ q12 q14 q13 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G')) _ _ q15 :); have q105 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q12 (q17.run i)) (q12 (q17.run i))
        (MonoidAlgebra K G')) (q19 : Rep q17.stage C q18) => have q82 := (fun (q21 : Obj.El S) (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q80 := (fun
        (q25 : Obj.El S) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q22.run (q26.run i))))) (q28 : Rep q26.stage q25 q27) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q17) q22) q26 :);
        have q78 := (fun (q29 : Hy G) (q30 : Reidx q26.stage) (q31 : ShelfModel.Sample → G) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _
        (@Rep.reidx _ q11 _ A q9 q10 q17) q22) q26) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q17.run (q22.run (q26.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage)
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q22) q26) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q17.run
        (q22.run (q26.run (q30.run i))))) q34 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q21 _ (fun i => q23 (q26.run (q30.run i))) q35 (@Rep.reidx _ S _ q21 _ (@Rep.reidx _ S _ q21 q23 q24 q26) q30) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q25 _ (fun i => q27 (q30.run i)) q36 (@Rep.reidx _ S _ q25 q27 q28 q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q29 _ q31 q37 q32 :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q21 q25 q29) _ q38 :); have q40 := (Transfer.tr_eq _ _ (coeff A q21 q25 q29) _ _ _ q39 (@Transfer.tr_std q30.stage K 0) :); have q76 := (fun
        (q42 : Obj.El S') (q43 : Reidx q30.stage) (q44 : (i : ShelfModel.Sample) → q12 (q17.run (q22.run (q26.run (q30.run (q43.run i)))))) (q45 : Rep q43.stage q42 q44) => have q65 := (Rep.reidx (@Rep.reidx _ q20 _ C _
        (@Rep.reidx _ q20 _ C _ (@Rep.reidx _ q20 _ C q18 q19 q22) q26) q30) q43 :); have q74 := (fun (q46 : Obj.El S') (q47 : Reidx q43.stage) (q48 : (i : ShelfModel.Sample) → q12 (q17.run (q22.run (q26.run (q30.run (q43.run
        (q47.run i))))))) (q49 : Rep q47.stage q46 q48) => have q54 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q22) q26) q30) q43) q47 :);
        have q57 := (Rep.reidx (@Rep.reidx _ S _ q21 _ (@Rep.reidx _ S _ q21 _ (@Rep.reidx _ S _ q21 q23 q24 q26) q30) q43) q47 :); have q72 := (fun (q50 : Hy G') (q51 : Reidx q47.stage) (q52 : ShelfModel.Sample → G')
        (q53 : Rep q51.stage q50 q52) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q17.run (q22.run (q26.run (q30.run (q43.run (q47.run (q51.run i)))))))))
        (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q54 q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q17.run (q22.run (q26.run (q30.run (q43.run (q47.run
        (q51.run i)))))))) q55 (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ q33 q43) q47) q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q21 _ (fun i => q23 (q26.run (q30.run (q43.run
        (q47.run (q51.run i)))))) q56 (Rep.reidx q57 q51) :); have q59 := (Rep.reidx (@Rep.reidx _ S _ q25 _ (@Rep.reidx _ S _ q25 _ (@Rep.reidx _ S _ q25 q27 q28 q30) q43) q47) q51 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q25 _ (fun i => q27 (q30.run (q43.run (q47.run (q51.run i))))) q58 q59 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q32 q43) q47) q51 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q29 _
        (fun i => q31 (q43.run (q47.run (q51.run i)))) q60 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q21 q25 q29) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _
        (fun i => q12 (q17.run (q22.run (q26.run (q30.run (q43.run (q47.run (q51.run i)))))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ q4 _ S' _ (@Rep.reidx _ q4 _ S' _ (@Rep.reidx _ q4 _ S' _
        (Rep.reidx q41 q30) q43) q47) q51) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G')) q20 _ C _ (fun i => q18 (q22.run (q26.run (q30.run (q43.run (q47.run (q51.run i))))))) q64 (Rep.reidx
        (Rep.reidx q65 q47) q51) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S' _ q42 _ (fun i => q44 (q47.run (q51.run i))) q66 (@Rep.reidx _ S' _ q42 _ (@Rep.reidx _ S' _ q42 q44 q45 q47) q51) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S' _ q46 _ (fun i => q48 (q51.run i)) q67 (@Rep.reidx _ S' _ q46 q48 q49 q51) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => G') (fixed G') _ q50 _ q52 q68 q53 :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S' K G' qi1 C q42 q46 q50) _ q69 :); (Transfer.tr_eq _ _ (coeff A q21 q25 q29) (coeff C q42 q46 q50) _ _ q63 q70 :) :); (@Transfer.tr_ex q47.stage (fixed G') (fun i =>
        G') (fun g' => coeff A q21 q25 q29 = coeff C q42 q46 g') (fun i g' => DFunLike.coe (q9 (q17.run (q22.run (q26.run (q30.run (q43.run (q47.run i)))))) (q23 (q26.run (q30.run (q43.run (q47.run i))))) (q27 (q30.run (q43.run
        (q47.run i))))).coeff (q31 (q43.run (q47.run i))) = DFunLike.coe (q18 (q22.run (q26.run (q30.run (q43.run (q47.run i))))) (q44 (q47.run i)) (q48 i)).coeff g') (@Transfer.tr_std q47.stage Type G') q72 :) :); (Transfer.tr_ex _ _
        (fun j' => ∃ g', coeff A q21 q25 q29 = coeff C q42 j' g') (fun i j' => ∃ g', DFunLike.coe (q9 (q17.run (q22.run (q26.run (q30.run (q43.run i))))) (q23 (q26.run (q30.run (q43.run i)))) (q27 (q30.run (q43.run i)))).coeff (q31
        (q43.run i)) = DFunLike.coe (q18 (q22.run (q26.run (q30.run (q43.run i)))) (q44 i) j').coeff g') (@Rep.reidx _ q4 _ S' _ (Rep.reidx q41 q30) q43) q74 :) :); have q77 := (Transfer.tr_ex _ _ (fun i' =>
        ∃ j' g', coeff A q21 q25 q29 = coeff C i' j' g') (fun i i' => ∃ j' g', DFunLike.coe (q9 (q17.run (q22.run (q26.run (q30.run i)))) (q23 (q26.run (q30.run i))) (q27 (q30.run i))).coeff (q31 i) = DFunLike.coe (q18 (q22.run (q26.run
        (q30.run i))) i' j').coeff g') (Rep.reidx q41 q30) q76 :); (Transfer.tr_or _ _ _ _ q40 q77 :) :); (Transfer.tr_all _ _ (fun g => coeff A q21 q25 g = 0 ∨ ∃ i' j' g', coeff A q21 q25 g = coeff C i' j' g') (fun i g => DFunLike.coe (q9
        (q17.run (q22.run (q26.run i))) (q23 (q26.run i)) (q27 i)).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run (q22.run (q26.run i))) (q23 (q26.run i)) (q27 i)).coeff g = DFunLike.coe (q18 (q22.run (q26.run i)) i' j').coeff g')
        (@Transfer.tr_std q26.stage Type G) q78 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), coeff A q21 j g = 0 ∨ ∃ i' j' g', coeff A q21 j g = coeff C i' j' g') (fun i j => ∀ (g : G), DFunLike.coe (q9 (q17.run (q22.run i))
        (q23 i) j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run (q22.run i)) (q23 i) j).coeff g = DFunLike.coe (q18 (q22.run i) i' j').coeff g') (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q22) q80 :) :);
        have q83 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), coeff A i j g = 0 ∨ ∃ i' j' g', coeff A i j g = coeff C i' j' g') (fun i i_1 => ∀ (j : q2 (q8.run (q17.run i))) (g : G), DFunLike.coe (q9
        (q17.run i) i_1 j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run i) i_1 j).coeff g = DFunLike.coe (q18 i i' j').coeff g') (Rep.reidx (Rep.reidx q3 q8) q17) q82 :); have q104 := (fun (q84 : Reidx q17.stage)
        (q85 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q17.run (q84.run i)))) (g : G), DFunLike.coe (q9 (q17.run (q84.run i)) i_1 j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run (q84.run i)) i_1 j).coeff g = DFunLike.coe (q18
        (q84.run i) i' j').coeff g') => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ (fun i => q12 (q17.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q13 q17) q84) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G')) q20 _ C _ (fun i => q18 (q84.run i)) q86 (@Rep.reidx _ q20 _ C q18 q19 q84) :); have q92 := (@Transfer.Prog.tr_readProp q84.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G')) (fun ρ => ∀ (i j : ρ.1.2) (g : G'), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G')) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S') C) (fun i => ⟨⟨PUnit.unit, q12 (q17.run (q84.run i))⟩, q18 (q84.run i)⟩) q87 :); have q103 := (fun (q93 : Reidx q84.stage)
        (q94 : ∀ (i : ShelfModel.Sample) (i_1 j : q12 (q17.run (q84.run (q93.run i)))) (g : G'), ‖DFunLike.coe v (DFunLike.coe (q18 (q84.run (q93.run i)) i_1 j).coeff g)‖ ≤ 1) => have q95 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q17) q84) q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q17.run (q84.run (q93.run i))))) (@Transfer.Prog.models_empty q93.stage) q95 :); have q97 := (Rep.reidx
        (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q17) q84) q93 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q17.run (q84.run (q93.run i)))) q96 q97 :);
        have q99 := (@Transfer.Prog.tr_readProp q93.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q17.run (q84.run (q93.run i))))⟩, q9 (q17.run
        (q84.run (q93.run i)))⟩) q98 :); have q101 := (fun (q100 : ShelfModel.Sample) => q0 (q85 (q93.run q100)) (q94 q100) :); (Transfer.doneBase q93.stage _ (Transfer.finish (IntegralAt v A) _ q99 q101) :) :);
        (Transfer.dischargeProof _ _ _ k _ q92 q103 :) :); (Transfer.dischargeProof _ _ _ h _ q83 q104 :) :); (Transfer.discharge _ _ q20 _ _ q16 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage
        (Type 1) Type) q106 :) :); (Transfer.discharge _ _ q11 _ _ q7 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q109 :)
      exact Transfer.doneClose _ _ q111); rename_i qc0; clear S qc0 A integralAt S' C h k; intro S A S' C h k)
  intro i j g
  rcases h i j g with e|⟨_,_,_,e⟩ <;> rw [e]
  · simp
  · exact k ..

def Binary (A : Op S K G) : Prop := ∀ i j g, A.coeff i j g = 0 ∨ A.coeff i j g = 1

theorem binary_zero : (0 : Op S K G).Binary := fun _ _ _ => .inl (coeff_zero ..)
theorem binary_one : (1 : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_one]; split <;> simp
theorem binary_mask (f : IPred S) : (mask f : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_mask]; split <;> simp
theorem binary_gate (g : G) : (gate g : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_gate]; split <;> simp

private theorem mul_mem_aux {I : Type} [Fintype I] (R : Subring K)
    (A B : Matrix I I (MonoidAlgebra K G))
    (h : ∀ i j g, (A i j).coeff g ∈ R) (k : ∀ i j g, (B i j).coeff g ∈ R) :
    ∀ i j g, ((A * B) i j).coeff g ∈ R := by
  intro i j g
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_mem fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  exact sum_mem fun _ _ => mul_mem (h ..) (k ..)

theorem Binary.integral (h : A.Binary) : A.Integral := by
  unfold Binary at h
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g = 0 ∨ DFunLike.coe (A i j).coeff g = 1) → ∀ (i j : S) (g : G), IsIntegral ℤ (DFunLike.coe (A i j).coeff g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q46 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q36 := (fun (q10 : Obj.El S)
        (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run i))) (q13 : Rep q11.stage q10 q12) => have q34 := (fun (q14 : Obj.El S) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run
        (q15.run i)))) (q17 : Rep q15.stage q14 q16) => have q32 := (fun (q18 : Hy G) (q19 : Reidx q15.stage) (q20 : ShelfModel.Sample → G) (q21 : Rep q19.stage q18 q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q11) q15) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q11.run (q15.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q22 :);
        have q24 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q11) q15) q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q11.run (q15.run
        (q19.run i)))) q23 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q10 _ (fun i => q12 (q15.run (q19.run i))) q25 (Rep.reidx (Rep.reidx q13 q15) q19) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q14 _ (fun i => q16 (q19.run i)) q26 (Rep.reidx q17 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q18 _ q20 q27 q21 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 A q10 q14 q18) _ q28 :); have q30 := (Transfer.tr_eq _ _ (coeff A q10 q14 q18) _ _ _ q29 (@Transfer.tr_std q19.stage K 0) :); have q31 := (Transfer.tr_eq _ _ (coeff A q10 q14 q18) _ _ _ q29
        (@Transfer.tr_std q19.stage K 1) :); (Transfer.tr_or _ _ _ _ q30 q31 :) :); (Transfer.tr_all _ _ (fun g => coeff A q10 q14 g = 0 ∨ coeff A q10 q14 g = 1) (fun i g => DFunLike.coe (q8 (q11.run (q15.run i)) (q12 (q15.run i))
        (q16 i)).coeff g = 0 ∨ DFunLike.coe (q8 (q11.run (q15.run i)) (q12 (q15.run i)) (q16 i)).coeff g = 1) (@Transfer.tr_std q15.stage Type G) q32 :) :); (Transfer.tr_all _ _ (fun j =>
        ∀ (g : Hy G), coeff A q10 j g = 0 ∨ coeff A q10 j g = 1) (fun i j => ∀ (g : G), DFunLike.coe (q8 (q11.run i) (q12 i) j).coeff g = 0 ∨ DFunLike.coe (q8 (q11.run i) (q12 i) j).coeff g = 1) (Rep.reidx (Rep.reidx q3 q7) q11) q34 :) :);
        have q37 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), coeff A i j g = 0 ∨ coeff A i j g = 1) (fun i i_1 => ∀ (j : q2 (q7.run i)) (g : G), DFunLike.coe (q8 i i_1 j).coeff g = 0 ∨ DFunLike.coe
        (q8 i i_1 j).coeff g = 1) (Rep.reidx q3 q7) q36 :); have q45 := (fun (q38 : Reidx q7.stage) (q39 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q38.run i))) (g : G), DFunLike.coe (q8 (q38.run i) i_1 j).coeff g = 0 ∨ DFunLike.coe
        (q8 (q38.run i) i_1 j).coeff g = 1) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
        (Rep.reidx q3 q7) q38) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q38.run i)) q40 (@Rep.reidx _ _ _ A q8 q9 q38) :);
        have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q41 :); have q44 := (Transfer.finish (Integral A) _ q42 (fun (q43 : ShelfModel.Sample) => q0
        (q39 q43)) :); (Transfer.doneBase q38.stage _ q44 :) :); (Transfer.dischargeProof _ _ _ h _ q37 q45 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
      exact Transfer.doneClose _ _ q49); rename_i qc0; clear S qc0 A integral h; intro S A h)
  intro i j g
  rcases h i j g with e|e <;> rw [e]
  · exact isIntegral_zero
  · exact isIntegral_one

@[simp] theorem integral_zero : (0 : Op S K G).Integral := binary_zero.integral
@[simp] theorem integral_one : (1 : Op S K G).Integral := binary_one.integral
@[simp] theorem integral_mask (f : IPred S) : (mask f : Op S K G).Integral :=
  (binary_mask f).integral
@[simp] theorem integral_gate (g : G) : (gate g : Op S K G).Integral := (binary_gate g).integral

theorem Integral.add (h : A.Integral) (k : B.Integral) : (A+B).Integral := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Matrix x11 x11 (MonoidAlgebra K G)}, (∀ (i j : x11) (g : G), IsIntegral ℤ (DFunLike.coe (x12 i j).coeff g)) → ∀ {x14 : Matrix x11 x11 (MonoidAlgebra K G)}, (∀ (i j : x11) (g : G), IsIntegral ℤ
     (DFunLike.coe (x14 i j).coeff g)) → ∀ (i : x11), ∀ (j : x11), ∀ (g : G), @IsIntegral ℤ K _ _ _ (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HAdd.hAdd (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11
     (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (@instHAdd (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.add x11 x11 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma
     (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))))))) x12 x14 i j)) g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q28 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd A B
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q43 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q13 :); have q42 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run i))) (g : G), IsIntegral ℤ (DFunLike.coe (q9
        (q15.run i) i_1 j).coeff g)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) q17 (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q18 :); have q41 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run (q20.run i)))) (q2 (q8.run (q15.run (q20.run i)))) (MonoidAlgebra K G))
        (q22 : Rep q20.stage B q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ B _ q21 q23 q22 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q24 :); have q40 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run (q20.run (q26.run i))))) (g : G), IsIntegral ℤ (DFunLike.coe
        (q21 (q26.run i) i_1 j).coeff g)) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run
        (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run (q26.run i))))) q30 q29 :); have q32 := (Rep.reidx
        (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q15) q20) q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q9 (q15.run (q20.run
        (q26.run i)))) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q21 (q26.run i)) q33 (@Rep.reidx _ q11 _ B q21 q22 q26) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ (A + B) _ (fun i => q9 (q15.run (q20.run (q26.run i))) + q21 (q26.run i)) q30 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q34) :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q16 (q20.run (q26.run q37))) (q27 q37) :);
        (Transfer.doneBase q26.stage _ (Transfer.finish (Integral (A + B)) _ q36 q38) :) :); (Transfer.dischargeProof _ _ _ k _ q25 q40 :) :); (Transfer.discharge _ _ q11 _ _ q19 q41 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q42 :) :);
        (Transfer.discharge _ _ q11 _ _ q7 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
      exact Transfer.doneClose _ _ q46); rename_i qc0; clear S qc0 A B add h k; intro S A h B k); exact fun i j g => (h i j g).add (k i j g)

theorem Integral.neg (h : A.Integral) : (-A).Integral := by
  (suffices q0 : ∀ {x9 : Type}, ∀ {x10 : Matrix x9 x9 (MonoidAlgebra K G)}, (∀ (i j : x9) (g : G), IsIntegral ℤ (DFunLike.coe (x10 i j).coeff g)) → ∀ (i : x9), ∀ (j : x9), ∀ (g : G), @IsIntegral ℤ K _ _ _ (@DFunLike.coe (G →₀ K) G (fun x =>
     K) _ (@MonoidAlgebra.coeff K G _ (@Neg.neg (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.neg x9 x9 (MonoidAlgebra K G) (@NegZeroClass.toNeg (MonoidAlgebra K G) (@SubNegZeroMonoid.toNegZeroClass (MonoidAlgebra K G)
     (@SubtractionMonoid.toSubNegZeroMonoid (MonoidAlgebra K G) (@SubtractionCommMonoid.toSubtractionMonoid (MonoidAlgebra K G) (@AddCommGroup.toDivisionAddCommMonoid (MonoidAlgebra K G) (@Ring.toAddCommGroup
     (MonoidAlgebra K G) _))))))) x10 i j)) g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q16 := @HMatrix.instNegEl._proof_1 S S (MonoidAlgebra K G) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg A
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage)
        (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run i))) (g : G), IsIntegral ℤ (DFunLike.coe (q8 (q13.run i) i_1 j).coeff g)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _
        (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q15 (Rep.reidx (Rep.reidx q3 q7) q13)) (@Rep.reidx _ _ _ A q8 q9 q13)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (-A) _
        (fun i => -q8 (q13.run i)) q15 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q18 :); have q21 := (Transfer.finish (Integral (-A)) _ q19 (fun
        (q20 : ShelfModel.Sample) => q0 (q14 q20)) :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q22 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
      exact Transfer.doneClose _ _ q26); rename_i qc0; clear S qc0 A neg h; intro S A h); exact fun i j g => (h i j g).neg

theorem Integral.sub (h : A.Integral) (k : B.Integral) : (A-B).Integral :=
  sub_eq_add_neg A B ▸ h.add k.neg

theorem Integral.mul (h : A.Integral) (k : B.Integral) : (A*B).Integral := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Matrix x11 x11 (MonoidAlgebra K G)}, (∀ (i j : x11) (g : G), IsIntegral ℤ (DFunLike.coe (x12 i j).coeff g)) → ∀ {x14 : Matrix x11 x11 (MonoidAlgebra K G)}, (∀ (i j : x11) (g : G), IsIntegral ℤ
     (DFunLike.coe (x14 i j).coeff g)) → ∀ (capture : Fintype x11), ∀ (i : x11), ∀ (j : x11), ∀ (g : G), @IsIntegral ℤ K _ _ _ (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x11 x11
     (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x11 x11 x11 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
     (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x12 x14 i j)) g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q31 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q51 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q13 :); have q50 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run i))) (g : G), IsIntegral ℤ (DFunLike.coe (q9
        (q15.run i) i_1 j).coeff g)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i))) q17 (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q18 :); have q49 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run (q20.run i)))) (q2 (q8.run (q15.run (q20.run i)))) (MonoidAlgebra K G))
        (q22 : Rep q20.stage B q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ B _ q21 q23 q22 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q24 :); have q48 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run (q20.run (q26.run i))))) (g : G), IsIntegral ℤ (DFunLike.coe
        (q21 (q26.run i) i_1 j).coeff g)) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) q26 :); have q46 := (fun (q28 : Reidx q26.stage) (q29 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q15.run (q20.run
        (q26.run (q28.run i))))))) (q30 : Rep q28.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q15.run (q20.run (q26.run (q28.run i))))))) idxFin q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run (q26.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) q26) q28) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q20.run (q26.run (q28.run i)))))) q32 (Rep.reidx q33 q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q8.run (q15.run (q20.run (q26.run (q28.run i)))))) q34 (Rep.reidx q33 q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q29 q35 q30 :); have q37 := (Rep.reidx
        (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q15) q20) q26) q28 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S
        (MonoidAlgebra K G)) _ A _ (fun i => q9 (q15.run (q20.run (q26.run (q28.run i))))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _
        (fun i => q21 (q26.run (q28.run i))) q38 (@Rep.reidx _ q11 _ B _ (@Rep.reidx _ q11 _ B q21 q22 q26) q28) :); have q40 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (A * B) (fun i => ⟨PUnit.unit, q2 (q8.run (q15.run (q20.run (q26.run (q28.run i)))))⟩) (fun i => q9 (q15.run (q20.run (q26.run
        (q28.run i)))) * q21 (q26.run (q28.run i))) q32 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q39) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q40 :);
        have q44 := (fun (q42 : ShelfModel.Sample) => q0 (q16 (q20.run (q26.run (q28.run q42)))) (q27 (q28.run q42)) (q29 q42) :); (Transfer.doneBase q28.stage _ (Transfer.finish (Integral (A * B)) _ q41 q44) :) :); (Transfer.discharge _ _
        (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) q26))) q46 :) :);
        (Transfer.dischargeProof _ _ _ k _ q25 q48 :) :); (Transfer.discharge _ _ q11 _ _ q19 q49 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q50 :) :); (Transfer.discharge _ _ q11 _ _ q7 q51 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
      exact Transfer.doneClose _ _ q54); rename_i qc0; clear S qc0 A B mul h k; intro S A h B k capture)
  exact mul_mem_aux (integralClosure ℤ K).toSubring A B h k

theorem Integral.integralAt (h : A.Integral) (v : FinEmb K p) : A.IntegralAt v := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), IsIntegral ℤ (DFunLike.coe (A i j).coeff g)) → ∀ (i j : S) (g : G), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      have q15 := primeFact p
      have q16 := FinEmb._proof_1 p
      have q17 := FinEmb._proof_2 p
      have q18 := FinEmb._proof_3 p
      have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q11 :); have q24 := (fun (q13 : Reidx q7.stage)
        (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run i))) (g : G), IsIntegral ℤ (DFunLike.coe (q8 (q13.run i) i_1 j).coeff g)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8
        (q13.run i)) q19 (@Rep.reidx _ _ _ A q8 q9 q13) :); have q21 := (@Transfer.Prog.tr_readProp q13.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v
        (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩) q20 :); have q23 := (Transfer.finish (IntegralAt v A) _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q14 q22)) :);
        (Transfer.doneBase q13.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q24 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
      exact Transfer.doneClose _ _ q28); rename_i qc0; clear S qc0 A integralAt h; intro S A h)
  exact fun i j g => finEmb_norm_le_one v ⟨_, h i j g⟩

@[simp] theorem integralAt_zero : (0 : Op S K G).IntegralAt v := integral_zero.integralAt v
@[simp] theorem integralAt_one : (1 : Op S K G).IntegralAt v := integral_one.integralAt v

theorem IntegralAt.add (h : A.IntegralAt v) (k : B.IntegralAt v) : (A+B).IntegralAt v := by
  (suffices q0 : ∀ {x13 : Type}, ∀ {x14 : Matrix x13 x13 (MonoidAlgebra K G)}, (∀ (i j : x13) (g : G), ‖DFunLike.coe v (DFunLike.coe (x14 i j).coeff g)‖ ≤ 1) → ∀ {x16 : Matrix x13 x13 (MonoidAlgebra K G)}, (∀ (i j : x13)
     (g : G), ‖DFunLike.coe v (DFunLike.coe (x16 i j).coeff g)‖ ≤ 1) → ∀ (i : x13), ∀ (j : x13), ∀ (g : G), @LE.le ℝ _ (@norm (Cp p) _ (@DFunLike.coe (FinEmb K p) K (fun x => Cp p) _ v (@DFunLike.coe (G →₀ K) G (fun x => K) _
     (@MonoidAlgebra.coeff K G _ (@HAdd.hAdd (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@instHAdd (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.add x13 x13
     (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring
     (MonoidAlgebra K G) _))))))) x14 x16 i j)) g))) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q14 := primeFact p
      have q15 := FinEmb._proof_1 p
      have q16 := FinEmb._proof_2 p
      have q17 := FinEmb._proof_3 p
      let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q33 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd A B
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q48 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q12 q10 :); have q19 := (@Transfer.Prog.tr_readProp q8.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 q18 A) (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q9 i⟩) q13 :); have q47 := (fun (q20 : Reidx q8.stage) (q21 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run i))) (g : G), ‖DFunLike.coe v (DFunLike.coe
        (q9 (q20.run i) i_1 j).coeff g)‖ ≤ 1) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q8) q20) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run i))) q22 (Rep.reidx (Rep.reidx q3 q8) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q23 :); have q46 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q20.run (q25.run i)))) (q2 (q8.run (q20.run (q25.run i)))) (MonoidAlgebra K G))
        (q27 : Rep q25.stage B q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q20) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ B _ q26 q28 q27 :); have q30 := (@Transfer.Prog.tr_readProp q25.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 q18 B) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run i)))⟩, q26 i⟩) q29 :); have q45 := (fun (q31 : Reidx q25.stage) (q32 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run (q25.run
        (q31.run i))))) (g : G), ‖DFunLike.coe v (DFunLike.coe (q26 (q31.run i) i_1 j).coeff g)‖ ≤ 1) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run
        (q31.run i))))) q35 q34 :); have q37 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q20) q25) q31 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S
        (MonoidAlgebra K G)) _ A _ (fun i => q9 (q20.run (q25.run (q31.run i)))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q26
        (q31.run i)) q38 (@Rep.reidx _ q11 _ B q26 q27 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ (A + B) _ (fun i => q9 (q20.run (q25.run (q31.run i))) + q26 (q31.run i)) q35
        (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q39) :); have q41 := (@Transfer.Prog.tr_readProp q31.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe
        (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q18 (A + B)) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run (q31.run i))))⟩, q9 (q20.run (q25.run
        (q31.run i))) + q26 (q31.run i)⟩) q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q21 (q25.run (q31.run q42))) (q32 q42) :); (Transfer.doneBase q31.stage _ (Transfer.finish (IntegralAt v (A + B)) _ q41 q43) :) :);
        (Transfer.dischargeProof _ _ _ k _ q30 q45 :) :); (Transfer.discharge _ _ q11 _ _ q24 q46 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q47 :) :); (Transfer.discharge _ _ q11 _ _ q7 q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
      exact Transfer.doneClose _ _ q51); rename_i qc0; clear S qc0 A B add h k; intro S A h B k)
  intro i j g
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h ..) (k ..))

theorem IntegralAt.neg (h : A.IntegralAt v) : (-A).IntegralAt v := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Matrix x11 x11 (MonoidAlgebra K G)}, (∀ (i j : x11) (g : G), ‖DFunLike.coe v (DFunLike.coe (x12 i j).coeff g)‖ ≤ 1) → ∀ (i : x11), ∀ (j : x11), ∀ (g : G), @LE.le ℝ _ (@norm (Cp p) _ (@DFunLike.coe
     (FinEmb K p) K (fun x => Cp p) _ v (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@Neg.neg (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.neg x11 x11 (MonoidAlgebra K G) (@NegZeroClass.toNeg (MonoidAlgebra K G)
     (@SubNegZeroMonoid.toNegZeroClass (MonoidAlgebra K G) (@SubtractionMonoid.toSubNegZeroMonoid (MonoidAlgebra K G) (@SubtractionCommMonoid.toSubtractionMonoid (MonoidAlgebra K G) (@AddCommGroup.toDivisionAddCommMonoid (MonoidAlgebra K G)
     (@Ring.toAddCommGroup (MonoidAlgebra K G) _))))))) x12 i j)) g))) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q10 := primeFact p
      have q11 := FinEmb._proof_1 p
      have q12 := FinEmb._proof_2 p
      have q13 := FinEmb._proof_3 p
      have q20 := @HMatrix.instNegEl._proof_1 S S (MonoidAlgebra K G) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg A
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q27 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q14 q9 :); have q16 := (@Transfer.Prog.tr_readProp q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe
        (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A)
        (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q15 :); have q26 := (fun (q17 : Reidx q7.stage) (q18 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q17.run i))) (g : G), ‖DFunLike.coe v (DFunLike.coe (q8
        (q17.run i) i_1 j).coeff g)‖ ≤ 1) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
        (Rep.reidx q3 q7) q17) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ q20 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q19 (Rep.reidx (Rep.reidx q3 q7) q17))
        (@Rep.reidx _ _ _ A q8 q9 q17)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (-A) _ (fun i => -q8 (q17.run i)) q19 q21 :);
        have q23 := (@Transfer.Prog.tr_readProp q17.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (-A)) (fun i => ⟨⟨PUnit.unit, q2 (q7.run
        (q17.run i))⟩, -q8 (q17.run i)⟩) q22 :); have q25 := (Transfer.finish (IntegralAt v (-A)) _ q23 (fun (q24 : ShelfModel.Sample) => q0 (q18 q24)) :); (Transfer.doneBase q17.stage _ q25 :) :);
        (Transfer.dischargeProof _ _ _ h _ q16 q26 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
      exact Transfer.doneClose _ _ q30); rename_i qc0; clear S qc0 A neg h; intro S A h)
  simpa

theorem IntegralAt.sub (h : A.IntegralAt v) (k : B.IntegralAt v) : (A-B).IntegralAt v :=
  sub_eq_add_neg A B ▸ h.add k.neg

theorem IntegralAt.mul (h : A.IntegralAt v) (k : B.IntegralAt v) : (A*B).IntegralAt v := by
  (suffices q0 : ∀ {x13 : Type}, ∀ {x14 : Matrix x13 x13 (MonoidAlgebra K G)}, (∀ (i j : x13) (g : G), ‖DFunLike.coe v (DFunLike.coe (x14 i j).coeff g)‖ ≤ 1) → ∀ {x16 : Matrix x13 x13 (MonoidAlgebra K G)}, (∀ (i j : x13)
     (g : G), ‖DFunLike.coe v (DFunLike.coe (x16 i j).coeff g)‖ ≤ 1) → ∀ (capture : Fintype x13), ∀ (i : x13), ∀ (j : x13), ∀ (g : G), @LE.le ℝ _ (@norm (Cp p) _ (@DFunLike.coe (FinEmb K p) K (fun x => Cp p) _ v (@DFunLike.coe (G →₀ K) G
     (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring
     (MonoidAlgebra K G) _))) x14 x16 i j)) g))) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      have q14 := primeFact p
      have q15 := FinEmb._proof_1 p
      have q16 := FinEmb._proof_2 p
      have q17 := FinEmb._proof_3 p
      let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q36 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q56 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q12 q10 :); have q19 := (@Transfer.Prog.tr_readProp q8.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 q18 A) (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q9 i⟩) q13 :); have q55 := (fun (q20 : Reidx q8.stage) (q21 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run i))) (g : G), ‖DFunLike.coe v (DFunLike.coe
        (q9 (q20.run i) i_1 j).coeff g)‖ ≤ 1) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q8) q20) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run i))) q22 (Rep.reidx (Rep.reidx q3 q8) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q23 :); have q54 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q20.run (q25.run i)))) (q2 (q8.run (q20.run (q25.run i)))) (MonoidAlgebra K G))
        (q27 : Rep q25.stage B q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q20) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ B _ q26 q28 q27 :); have q30 := (@Transfer.Prog.tr_readProp q25.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 q18 B) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run i)))⟩, q26 i⟩) q29 :); have q53 := (fun (q31 : Reidx q25.stage) (q32 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run (q25.run
        (q31.run i))))) (g : G), ‖DFunLike.coe v (DFunLike.coe (q26 (q31.run i) i_1 j).coeff g)‖ ≤ 1) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) q31 :); have q51 := (fun (q33 : Reidx q31.stage)
        (q34 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q20.run (q25.run (q31.run (q33.run i))))))) (q35 : Rep q33.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q20.run (q25.run (q31.run
        (q33.run i))))))) idxFin q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q31.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ S _
        (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) q31) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q31.run (q33.run i)))))) q37
        (Rep.reidx q38 q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q31.run (q33.run i)))))) q39 (Rep.reidx q38 q33) :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q34 q40 q35 :); have q42 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q20) q25) q31) q33 :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q9 (q20.run (q25.run (q31.run (q33.run i))))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q26 (q31.run (q33.run i))) q43 (@Rep.reidx _ q11 _ B _ (@Rep.reidx _ q11 _ B q26 q27 q31) q33) :);
        have q45 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q18 (A * B) (fun i => ⟨PUnit.unit, q2 (q8.run (q20.run (q25.run (q31.run (q33.run i)))))⟩) (fun i => q9
        (q20.run (q25.run (q31.run (q33.run i)))) * q26 (q31.run (q33.run i))) q37 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q44) :); have q46 := (@Transfer.Prog.tr_readProp q33.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q18 (A * B)) (fun i =>
        ⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run (q31.run (q33.run i)))))⟩, q9 (q20.run (q25.run (q31.run (q33.run i)))) * q26 (q31.run (q33.run i))⟩) q45 :); have q49 := (fun (q47 : ShelfModel.Sample) => q0 (q21 (q25.run (q31.run
        (q33.run q47)))) (q32 (q33.run q47)) (q34 q47) :); (Transfer.doneBase q33.stage _ (Transfer.finish (IntegralAt v (A * B)) _ q46 q49) :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ q18 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) q31))) q51 :) :); (Transfer.dischargeProof _ _ _ k _ q30 q53 :) :);
        (Transfer.discharge _ _ q11 _ _ q24 q54 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q55 :) :); (Transfer.discharge _ _ q11 _ _ q7 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
      exact Transfer.doneClose _ _ q59); rename_i qc0; clear S qc0 A B mul h k; intro S A h B k capture)
  exact mul_mem_aux ((cpInt p).toSubring.comap v) A B h k

theorem Local.add (h : A.Local v) (k : B.Local v) : (A+B).Local v :=
  ⟨h.supp.add k.supp, h.integral.add k.integral⟩

theorem Local.neg (h : A.Local v) : (-A).Local v := ⟨h.supp.neg, h.integral.neg⟩

theorem Local.sub (h : A.Local v) (k : B.Local v) : (A-B).Local v :=
  ⟨h.supp.sub k.supp, h.integral.sub k.integral⟩

theorem Local.mul (h : A.Local v) (k : B.Local v) : (A*B).Local v :=
  ⟨h.supp.mul k.supp, h.integral.mul k.integral⟩

def hIntegral (x : Hy K) : Prop := Transfer.Prog.readProp ((_ : PUnit.{1}) × K) (fun ρ => IsIntegral ℤ (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty x)

def vn (v : FinEmb K p) (x : Hy K) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × K) (fun ρ => ℝ) (fun ρ => ‖DFunLike.coe v (delta% ρ.2)‖) (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty x) (fixed ℝ) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _ _ _
                                                have q5 := primeFact p
                                                have q6 := FinEmb._proof_1 p
                                                have q7 := FinEmb._proof_2 p
                                                have q8 := FinEmb._proof_3 p
                                                have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ‖DFunLike.coe v ρ.2‖) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                                  (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q10 :)
                                                exact Transfer.doneClose _ _ q12))

theorem integral_iff : A.Integral ↔ ∀ i j g, hIntegral (A.coeff i j g) := by (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), IsIntegral ℤ (DFunLike.coe (A i j).coeff g)) ↔ ∀ (i j : S)
                                                                                (g : G), IsIntegral ℤ (DFunLike.coe (A i j).coeff g) from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 _ _
                                                                                 have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q5 :);
                                                                                   have q44 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) =>
                                                                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                                                                   (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ q8 q10 q9 :);
                                                                                   have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q11 :); have q39 := (fun
                                                                                   (q13 : Obj.El S) (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i))) (q16 : Rep q14.stage q13 q15) => have q37 := (fun
                                                                                   (q17 : Obj.El S) (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) =>
                                                                                   have q35 := (fun (q21 : Hy G) (q22 : Reidx q18.stage) (q23 : ShelfModel.Sample → G) (q24 : Rep q22.stage q21 q23) => have q25 := (Rep.reidx (Rep.reidx
                                                                                   (Rep.reidx (Rep.reidx q3 q7) q14) q18) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run
                                                                                   (q14.run (q18.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ _ _ A _
                                                                                   (@Rep.reidx _ _ _ A q8 q9 q14) q18) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _
                                                                                   (fun i => q8 (q14.run (q18.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q13 _ (fun i => q15 (q18.run
                                                                                   (q22.run i))) q28 (Rep.reidx (Rep.reidx q16 q18) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q17 _ (fun i => q19
                                                                                   (q22.run i)) q29 (Rep.reidx q20 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q21 _ q23 q30 q24 :);
                                                                                   have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q13 q17 q21) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => K)
                                                                                   (fixed K) _ (coeff A q13 q17 q21) _ (fun i => DFunLike.coe (q8 (q14.run (q18.run (q22.run i))) (q15 (q18.run (q22.run i))) (q19 (q22.run i))).coeff (q23 i))
                                                                                   (@Transfer.Prog.models_empty q22.stage) q32 :); (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q33 :) :); (@Transfer.tr_all q18.stage (fixed G)
                                                                                   (fun i => G) (fun g => hIntegral (coeff A q13 q17 g)) (fun i g => IsIntegral ℤ (DFunLike.coe (q8 (q14.run (q18.run i)) (q15 (q18.run i)) (q19 i)).coeff g))
                                                                                   (@Transfer.tr_std q18.stage Type G) q35 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), hIntegral (coeff A q13 j g)) (fun i j => ∀ (g : G), IsIntegral ℤ
                                                                                   (DFunLike.coe (q8 (q14.run i) (q15 i) j).coeff g)) (Rep.reidx (Rep.reidx q3 q7) q14) q37 :) :); have q40 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S)
                                                                                   (g : Hy G), hIntegral (coeff A i j g)) (fun i i_1 => ∀ (j : q2 (q7.run i)) (g : G), IsIntegral ℤ (DFunLike.coe (q8 i i_1 j).coeff g))
                                                                                   (Rep.reidx q3 q7) q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q7.run q41)) (q8 q41) :); have q43 := (Transfer.finish _ _ (Transfer.tr_iff
                                                                                   (Integral A) _ _ _ q12 q40) q42 :); (Transfer.doneBase q7.stage _ q43 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q44 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
                                                                                 exact Transfer.doneClose _ _ q47); rename_i qc0; clear S qc0 A integral_iff; intro S A); rfl

theorem integralAt_iff : A.IntegralAt v ↔ ∀ i j g, vn v (A.coeff i j g) ≤ 1 := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ 1) ↔ ∀ (i j : S) (g : G), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      let q10 := opObj S K G
      have q13 := primeFact p
      have q14 := FinEmb._proof_1 p
      have q15 := FinEmb._proof_2 p
      have q16 := FinEmb._proof_3 p
      have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q60 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q10 _ A _ q8 q11 q9 :); have q17 := (@Transfer.Prog.tr_readProp q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe
        (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fun i =>
        ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q12 :); have q55 := (fun (q18 : Obj.El S) (q19 : Reidx q7.stage) (q20 : (i : ShelfModel.Sample) → q2 (q7.run (q19.run i))) (q21 : Rep q19.stage q18 q20) => have q53 := (fun (q22 : Obj.El S)
        (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q7.run (q19.run (q23.run i)))) (q25 : Rep q23.stage q22 q24) => have q51 := (fun (q26 : Hy G) (q27 : Reidx q23.stage) (q28 : ShelfModel.Sample → G)
        (q29 : Rep q27.stage q26 q28) => have q37 := (fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → K) (q32 : Rep q30 (coeff A q18 q22 q26) q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => K)
        (fixed K) _ (coeff A q18 q22 q26) _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ‖DFunLike.coe v ρ.2‖) _ (fixed ℝ) _ q33 (@Transfer.tr_std q30 Type ℝ) :);
        (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type K) q35 :) :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q19) q23) q27 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q19.run (q23.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q38 :); have q40 := (Rep.reidx
        (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q19) q23) q27 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q19.run (q23.run (q27.run i)))) q39 q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q18 _ (fun i => q20 (q23.run (q27.run i))) q41 (Rep.reidx (Rep.reidx q21 q23) q27) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q22 _ (fun i => q24
        (q27.run i)) q42 (Rep.reidx q25 q27) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q26 _ q28 q43 q29 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q18 q22 q26) _ q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A q18 q22 q26) _ (fun i => DFunLike.coe (q8 (q19.run (q23.run (q27.run i))) (q20 (q23.run (q27.run i))) (q24 (q27.run i))).coeff (q28 i))
        (@Transfer.Prog.models_empty q27.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (vn v (coeff A q18 q22 q26)) _
        (fun i => ‖DFunLike.coe v (DFunLike.coe (q8 (q19.run (q23.run (q27.run i))) (q20 (q23.run (q27.run i))) (q24 (q27.run i))).coeff (q28 i))‖) (@Transfer.Prog.models_empty q27.stage) q47 :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q48 (@Transfer.tr_std q27.stage ℝ 1) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :) :); (@Transfer.tr_all q23.stage (fixed G) (fun i => G) (fun g => vn v
        (coeff A q18 q22 g) ≤ 1) (fun i g => ‖DFunLike.coe v (DFunLike.coe (q8 (q19.run (q23.run i)) (q20 (q23.run i)) (q24 i)).coeff g)‖ ≤ 1) (@Transfer.tr_std q23.stage Type G) q51 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), vn v
        (coeff A q18 j g) ≤ 1) (fun i j => ∀ (g : G), ‖DFunLike.coe v (DFunLike.coe (q8 (q19.run i) (q20 i) j).coeff g)‖ ≤ 1) (Rep.reidx (Rep.reidx q3 q7) q19) q53 :) :); have q56 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S)
        (g : Hy G), vn v (coeff A i j g) ≤ 1) (fun i i_1 => ∀ (j : q2 (q7.run i)) (g : G), ‖DFunLike.coe v (DFunLike.coe (q8 i i_1 j).coeff g)‖ ≤ 1) (Rep.reidx q3 q7) q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => @q0 (q2
        (q7.run q57)) (q8 q57) :); have q59 := (Transfer.finish _ _ (Transfer.tr_iff (IntegralAt v A) _ _ _ q17 q56) q58 :); (Transfer.doneBase q7.stage _ q59 :) :); (Transfer.discharge _ _ q10 _ _ q6 q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q61 :)
      exact Transfer.doneClose _ _ q63); rename_i qc0; clear S qc0 A integralAt_iff; intro S A); rfl

theorem integral_scalar {x : Hy K} (hx : hIntegral x) : (scalar x : Op S K G).Integral :=
  integral_iff.mpr fun _ _ _ => by
    rw [coeff_scalar]; split
    · exact hx
    · (suffices q0 : @IsIntegral ℤ K _ _ _ 0 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ _ _ _ _ _
          have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
          have q3 := Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ 0 _ (fun i => 0) q2 (@Transfer.tr_std ShelfModel.Stage.first K 0)
          have q4 := Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q3
          exact Transfer.finish (@hIntegral K _ 0) _ q4 (fun (q1 : ShelfModel.Sample) => q0))); exact isIntegral_zero

theorem integralAt_scalar {x : Hy K} (hx : vn v x ≤ 1) : (scalar x : Op S K G).IntegralAt v :=
  integralAt_iff.mpr fun _ _ _ => by
    rw [coeff_scalar]; split
    · exact hx
    · (suffices q0 : ‖DFunLike.coe v 0‖ ≤ 1 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ _ _ _ _ _
          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
          have q6 := primeFact p
          have q7 := FinEmb._proof_1 p
          have q8 := FinEmb._proof_2 p
          have q9 := FinEmb._proof_3 p
          have q13 := fun (q2 : ShelfModel.Stage) => have q11 := (fun (q3 : ShelfModel.Sample → K) (q4 : @Rep q2 (fixed K) (fun i => K) 0 q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ 0 _ q3
            (@Transfer.Prog.models_empty q2) q4 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ‖DFunLike.coe v ρ.2‖) _ (fixed ℝ) _ q5 (@Transfer.tr_std q2 Type ℝ) :); (Transfer.doneBase q2 _ q10 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 Type K) q11 :)
          have q14 := Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first K 0)
          have q15 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14
          have q16 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (vn v 0) _ (fun i => ‖DFunLike.coe v 0‖) q1 q15
          have q17 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
          have q18 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17
          exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); simp

theorem integral_scalar_iff [Nonempty S] {x : Hy K} :
    (scalar x : Op S K G).Integral ↔ hIntegral x := by
  inhabit S.El
  exact ⟨fun h => by simpa [coeff_scalar] using integral_iff.mp h default default 1,
    integral_scalar⟩

theorem integralAt_scalar_iff [Nonempty S] {x : Hy K} :
    (scalar x : Op S K G).IntegralAt v ↔ vn v x ≤ 1 := by
  inhabit S.El
  exact ⟨fun h => by simpa [coeff_scalar] using integralAt_iff.mp h default default 1,
    integralAt_scalar⟩

theorem Good.integralAt {n : ℕˢ} (h : A.Good n) (v : FinEmb K p) : A.IntegralAt v :=
  h.integral.integralAt v

theorem Good.local {n : ℕˢ} (h : A.Good n) (v : FinEmb K p) : A.Local v :=
  ⟨h.supp, h.integralAt v⟩

end OAI.NumberTheory.ShaFiniteness.Op
