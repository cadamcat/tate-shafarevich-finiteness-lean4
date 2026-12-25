-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Integral

/-! # Internal operator costs -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {x y : ℝˢ}

theorem Bdd.mono (h : A.Bdd x) (e : x ≤ y) : A.Bdd y := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {x : ℝ}, (∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp x) → ∀ {y : ℝ}, x ≤ y → ∀ (i j : S) (g : G)
     (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      let q10 := opObj S K G
      let q16 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q40 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q10 _ A _ q8 q13 q9 :); have q38 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q7.stage x q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q11 q14 q12 :);
        have q17 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) q16 x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q11 i⟩) q15 :);
        have q37 := (fun (q18 : Reidx q7.stage) (q19 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q18.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 (q18.run i) i_1 j).coeff g)‖ ≤ Real.exp (q11 (q18.run i))) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q11 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q12 q18) :); have q35 := (fun (q20 : ShelfModel.Sample → ℝ)
        (q21 : Rep q18.stage y q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q20 q22 q21 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q34 := (fun
        (q25 : Reidx q18.stage) (q26 : ∀ (i : ShelfModel.Sample), q11 (q18.run (q25.run i)) ≤ q20 (q25.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q18.run
        (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q18) q25) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q18.run
        (q25.run i))) q27 (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q18) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q20 (q25.run i)) q28 (Rep.reidx q21 q25) :);
        have q30 := (@Transfer.Prog.tr_readProp q25.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) q16 y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q18.run (q25.run i)))⟩, q8 (q18.run
        (q25.run i))⟩, q20 (q25.run i)⟩) q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q19 (q25.run q31)) (q26 q31) :); (Transfer.doneBase q25.stage _ (Transfer.finish (Bdd A y) _ q30 q32) :) :);
        (Transfer.dischargeProof _ _ _ e _ q24 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q35 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type ℝ) q38 :) :); (Transfer.discharge _ _ q10 _ _ q6 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
      exact Transfer.doneClose _ _ q43); rename_i qc0; clear S qc0 A x y mono h e; intro S A x h y e)
  exact fun _ _ _ _ => (h ..).trans (Real.exp_le_exp.mpr e)

theorem Bdd.logHouse_le (h : A.Bdd x) (hx : 0 ≤ x) : A.logHouse ≤ x := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {x : ℝ}, (∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (A i j).coeff g)‖ ≤ Real.exp x) → 0 ≤ x → sInf {c | 0 ≤ c ∧ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp c} ≤ x from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q36 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q12 q9 :); have q34 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage x q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q10 q13 q11 :);
        have q15 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q10 i⟩) q14 :); have q33 := (fun
        (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q16.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 (q16.run i) i_1 j).coeff g)‖ ≤ Real.exp (q10 (q16.run i))) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℝ 0) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _
        (fun i => q10 (q16.run i)) q18 (Rep.reidx q11 q16) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q32 := (fun (q21 : Reidx q16.stage) (q22 : ∀ (i : ShelfModel.Sample), 0 ≤ q10 (q16.run
        (q21.run i))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q16.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q16) q21) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q16.run (q21.run i))) q23 (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q8 q9 q16) q21) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 S K G qi1 A) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (logHouse A) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q7.run (q16.run (q21.run i)))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 (q16.run (q21.run i)) i_1 j).coeff g)‖ ≤ Real.exp c}) (@Transfer.Prog.models_empty q21.stage) q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q10 (q16.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q11 q16) q21) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :);
        have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q17 (q21.run q29)) (q22 q29) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeProof _ _ _ hx _ q20 q32 :) :);
        (Transfer.dischargeProof _ _ _ h _ q15 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q34 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
      exact Transfer.doneClose _ _ q39); rename_i qc0; clear S qc0 A x logHouse_le h hx; intro S A x h hx)
  exact csInf_le ⟨0, fun _ he => he.1⟩ ⟨hx, h⟩

theorem Binary.bdd (h : A.Binary) : A.Bdd 0 := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g = 0 ∨ DFunLike.coe (A i j).coeff g = 1) → ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (A i j).coeff g)‖ ≤ Real.exp 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _
      let q10 := opObj S K G
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q48 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q37 := (fun (q11 : Obj.El S)
        (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → q2 (q7.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q35 := (fun (q15 : Obj.El S) (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → q2 (q7.run (q12.run
        (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q33 := (fun (q19 : Hy G) (q20 : Reidx q16.stage) (q21 : ShelfModel.Sample → G) (q22 : Rep q20.stage q19 q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q12) q16) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q12.run (q16.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :);
        have q25 := (Rep.reidx (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q12) q16) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q12.run (q16.run
        (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q11 _ (fun i => q13 (q16.run (q20.run i))) q26 (Rep.reidx (Rep.reidx q14 q16) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q15 _ (fun i => q17 (q20.run i)) q27 (Rep.reidx q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 A q11 q15 q19) _ q29 :); have q31 := (Transfer.tr_eq _ _ (coeff A q11 q15 q19) _ _ _ q30 (@Transfer.tr_std q20.stage K 0) :); have q32 := (Transfer.tr_eq _ _ (coeff A q11 q15 q19) _ _ _ q30
        (@Transfer.tr_std q20.stage K 1) :); (Transfer.tr_or _ _ _ _ q31 q32 :) :); (Transfer.tr_all _ _ (fun g => coeff A q11 q15 g = 0 ∨ coeff A q11 q15 g = 1) (fun i g => DFunLike.coe (q8 (q12.run (q16.run i)) (q13 (q16.run i))
        (q17 i)).coeff g = 0 ∨ DFunLike.coe (q8 (q12.run (q16.run i)) (q13 (q16.run i)) (q17 i)).coeff g = 1) (@Transfer.tr_std q16.stage Type G) q33 :) :); (Transfer.tr_all _ _ (fun j =>
        ∀ (g : Hy G), coeff A q11 j g = 0 ∨ coeff A q11 j g = 1) (fun i j => ∀ (g : G), DFunLike.coe (q8 (q12.run i) (q13 i) j).coeff g = 0 ∨ DFunLike.coe (q8 (q12.run i) (q13 i) j).coeff g = 1) (Rep.reidx (Rep.reidx q3 q7) q12) q35 :) :);
        have q38 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), coeff A i j g = 0 ∨ coeff A i j g = 1) (fun i i_1 => ∀ (j : q2 (q7.run i)) (g : G), DFunLike.coe (q8 i i_1 j).coeff g = 0 ∨ DFunLike.coe
        (q8 i i_1 j).coeff g = 1) (Rep.reidx q3 q7) q37 :); have q47 := (fun (q39 : Reidx q7.stage) (q40 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q39.run i))) (g : G), DFunLike.coe (q8 (q39.run i) i_1 j).coeff g = 0 ∨ DFunLike.coe
        (q8 (q39.run i) i_1 j).coeff g = 1) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx
        (Rep.reidx q3 q7) q39) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q39.run i)) q41 (@Rep.reidx _ q10 _ A q8 q9 q39) :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q42 (@Transfer.tr_std q39.stage ℝ 0) :); have q44 := (@Transfer.Prog.tr_readProp q39.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ =>
        ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) 0) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run
        (q39.run i))⟩, q8 (q39.run i)⟩, 0⟩) q43 :); have q46 := (Transfer.finish (Bdd A 0) _ q44 (fun (q45 : ShelfModel.Sample) => q0 (q40 q45)) :); (Transfer.doneBase q39.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ h _ q38 q47 :) :);
        (Transfer.discharge _ _ q10 _ _ q6 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
      exact Transfer.doneClose _ _ q51); rename_i qc0; clear S qc0 A bdd h; intro S A h)
  intro i j g v
  rcases h i j g with e|e <;> rw [e] <;> simp

variable [NumberField K]

private theorem house_spec (A : Op S K G) : 0 ≤ A.logHouse ∧ A.Bdd A.logHouse := by
  have hf : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Type) (fun ρ => Finite (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S)) := by
    let f := HIdx.idxFin (I := S)
    exact Transfer.doneClose _ _ fun _ => Transfer.dischargeFixed _ _ (GermKit.U.standard (Type _)) S (Type _) (Transfer.tr_std _ _) fun y h =>
      Transfer.discharge _ _ _ f (fun i => Fintype (y i))
        (Transfer.Prog.rep_readType _ (fun ρ : (_ : PUnit.{1}) × Type _ => Fintype ρ.2) _ _
          (Transfer.Prog.models_push PUnit.{1} (fun _ => Type _) _ Transfer.Prog.empty S (fun _ => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y' _ =>
        Transfer.doneBase _ _ (Transfer.finish _ _
          (Transfer.Prog.tr_readProp _ (fun ρ : (_ : PUnit.{1}) × Type _ => Finite ρ.2) _ _
            (Transfer.Prog.models_push PUnit.{1} (fun _ => Type _) _ Transfer.Prog.empty S (fun _ => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r)))
          fun i => @Finite.of_fintype _ (y' i))
  (suffices q0 : ∀ {S : Type}, Finite S → ∀ (A : Matrix S S (MonoidAlgebra K G)), 0 ≤ sInf {c | 0 ≤ c ∧ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp c} ∧ ∀ (i j : S) (g : G)
     (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp (sInf {c | 0 ≤ c ∧ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp c}) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q25 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run i))) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q6 (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q7 :); have q24 := (fun (q9 : Reidx q4.stage)
        (q10 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q9.run i))) (q2 (q4.run (q9.run i))) (MonoidAlgebra K G)) (q11 : Rep q9.stage A q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 0) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 S K G qi1 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q10 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx _ _ _ S _ (Rep.reidx q3 q4) q9)) q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (logHouse A) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q4.run (q9.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q10 i i_1 j).coeff g)‖ ≤ Real.exp c}) q12 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ q10 q16 q11 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (logHouse A) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q4.run (q9.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q10 i i_1 j).coeff g)‖ ≤ Real.exp c}) q17 q13 :); have q19 := (@Transfer.Prog.tr_readProp q9.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (logHouse A)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
        (q9.run i))⟩, q10 i⟩, sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q4.run (q9.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q10 i i_1 j).coeff g)‖ ≤ Real.exp c}⟩) q18 :); have q20 := (Transfer.tr_and _ (Bdd A
        (logHouse A)) _ _ q15 q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q5 (q9.run q21)) (q10 q21) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.discharge _ _
        (opObj S K G) _ _ q8 q24 :) :); (Transfer.dischargeProof _ _ _ hf _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q25 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
      exact Transfer.doneClose _ _ q29); rename_i qc1 _; clear S qc1 house_spec A hf; intro S hf A)
  let s := {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c}
  change sInf s ∈ s
  refine IsClosed.csInf_mem ?_ ?_ ⟨0, fun _ hc => hc.1⟩
  · unfold s
    rw [Set.ofPred_and]
    refine isClosed_Ici.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g =>
      isClosed_iInter fun _ => isClosed_le continuous_const Real.continuous_exp
  obtain ⟨M, h⟩ := Finite.exists_le fun t :
      (Σ i : S, Σ j : S, (A i j).coeff.support) × Arch K => ‖t.2 ((A t.1.1 t.1.2.1).coeff t.1.2.2)‖
  refine ⟨max 0 M, le_max_left _ _, fun i j g v => ?_⟩
  by_cases e : (A i j).coeff g = 0
  · simp [e, Real.exp_nonneg]
  refine le_trans (h (⟨i,j,g, Finsupp.mem_support_iff.mpr e⟩, v)) ?_
  linarith [Real.add_one_le_exp (max 0 M), le_max_right (0 : ℝ) M]

theorem bdd_logHouse (A : Op S K G) : A.Bdd A.logHouse := (house_spec A).2
theorem logHouse_nonneg (A : Op S K G) : 0 ≤ A.logHouse := (house_spec A).1

theorem logHouse_le_iff : A.logHouse ≤ x ↔ 0 ≤ x ∧ A.Bdd x :=
  ⟨fun e => ⟨A.logHouse_nonneg.trans e, A.bdd_logHouse.mono e⟩,
   fun ⟨h,k⟩ => k.logHouse_le h⟩

theorem From.bdd {S' : NSA.Obj.{0}} {G' : Type} {C : Op S' K G'}
    (h : A.From C) (k : C.Bdd x) : A.Bdd x := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {S' : Type} {C : Matrix S' S' (MonoidAlgebra K G')}, (∀ (i j : S) (g : G), DFunLike.coe (A i j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (A i j).coeff g = DFunLike.coe
     (C i' j').coeff g') → ∀ {x : ℝ}, (∀ (i j : S') (g : G') (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (C i j).coeff g)‖ ≤ Real.exp x) → ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp x from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      let q20 := opObj S' K G'
      have q113 := fun (q1 : ShelfModel.Stage) => have q111 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q110 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q108 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q8.stage S' q12) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ q12 (@Transfer.Prog.models_empty q8.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ q12 q14 q13 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G')) _ _ q15 :); have q107 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q12 (q17.run i)) (q12 (q17.run i))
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
        (q17.run i) i_1 j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run i) i_1 j).coeff g = DFunLike.coe (q18 i i' j').coeff g') (Rep.reidx (Rep.reidx q3 q8) q17) q82 :); have q106 := (fun (q84 : Reidx q17.stage)
        (q85 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q17.run (q84.run i)))) (g : G), DFunLike.coe (q9 (q17.run (q84.run i)) i_1 j).coeff g = 0 ∨ ∃ i' j' g', DFunLike.coe (q9 (q17.run (q84.run i)) i_1 j).coeff g = DFunLike.coe (q18
        (q84.run i) i' j').coeff g') => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S' _ (fun i => q12 (q17.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q13 q17) q84) :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G')) q20 _ C _ (fun i => q18 (q84.run i)) q88 (@Rep.reidx _ q20 _ C q18 q19 q84) :); have q104 := (fun (q86 : ShelfModel.Sample → ℝ)
        (q87 : Rep q84.stage x q86) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q86 q89 q87 :); have q91 := (@Transfer.Prog.tr_readProp q84.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G')) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G') (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G')) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G')) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S') C) x) (fun i =>
        ⟨⟨⟨PUnit.unit, q12 (q17.run (q84.run i))⟩, q18 (q84.run i)⟩, q86 i⟩) q90 :); have q103 := (fun (q92 : Reidx q84.stage) (q93 : ∀ (i : ShelfModel.Sample) (i_1 j : q12 (q17.run (q84.run (q92.run i)))) (g : G')
        (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q18 (q84.run (q92.run i)) i_1 j).coeff g)‖ ≤ Real.exp (q86 (q92.run i))) => have q94 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q84) q92 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q17.run (q84.run (q92.run i))))) (@Transfer.Prog.models_empty q92.stage) q94 :); have q96 := (Rep.reidx (@Rep.reidx _ q11 _ A _
        (@Rep.reidx _ q11 _ A q9 q10 q17) q84) q92 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q17.run (q84.run (q92.run i)))) q95 q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q86 (q92.run i)) q97 (Rep.reidx q87 q92) :); have q99 := (@Transfer.Prog.tr_readProp q92.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run
        (q17.run (q84.run (q92.run i))))⟩, q9 (q17.run (q84.run (q92.run i)))⟩, q86 (q92.run i)⟩) q98 :); have q101 := (fun (q100 : ShelfModel.Sample) => q0 (q85 (q92.run q100)) (q93 q100) :); (Transfer.doneBase q92.stage _ (Transfer.finish
        (Bdd A x) _ q99 q101) :) :); (Transfer.dischargeProof _ _ _ k _ q91 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage Type ℝ) q104 :) :); (Transfer.dischargeProof _ _ _ h _ q83 q106 :) :);
        (Transfer.discharge _ _ q20 _ _ q16 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) Type) q108 :) :); (Transfer.discharge _ _ q11 _ _ q7 q110 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q111 :)
      exact Transfer.doneClose _ _ q113); rename_i qc1 _; clear S qc1 A x bdd S' C h k; intro S A S' C h x k)
  intro i j g v
  rcases h i j g with e|⟨_,_,_,e⟩ <;> rw [e]
  · simp [Real.exp_nonneg]
  · exact k ..

theorem From.logHouse_le {S' : NSA.Obj.{0}} {G' : Type} [Group G'] [HIdx S'] {C : Op S' K G'}
    (h : A.From C) : A.logHouse ≤ C.logHouse :=
  (h.bdd C.bdd_logHouse).logHouse_le C.logHouse_nonneg

theorem Binary.logHouse (h : A.Binary) : A.logHouse = 0 :=
  (h.bdd.logHouse_le le_rfl).antisymm A.logHouse_nonneg

@[simp] theorem logHouse_neg (A : Op S K G) : (-A).logHouse = A.logHouse := by
  (suffices q0 : ∀ {x9 : Type}, ∀ (x10 : Matrix x9 x9 (MonoidAlgebra K G)), @Eq ℝ (@sInf ℝ _ (@Set.ofPred ℝ (fun (c : ℝ) => @And (0 ≤ c) (∀ (i : x9), ∀ (j : x9), ∀ (g : G), ∀ (v : Arch K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch K) K
     (fun x => ℂ) _ v (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@Neg.neg (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.neg x9 x9 (MonoidAlgebra K G) (@NegZeroClass.toNeg (MonoidAlgebra K G)
     (@SubNegZeroMonoid.toNegZeroClass (MonoidAlgebra K G) (@SubtractionMonoid.toSubNegZeroMonoid (MonoidAlgebra K G) (@SubtractionCommMonoid.toSubtractionMonoid (MonoidAlgebra K G) (@AddCommGroup.toDivisionAddCommMonoid (MonoidAlgebra K G)
     (@Ring.toAddCommGroup (MonoidAlgebra K G) _))))))) x10 i j)) g))) (Real.exp c))))) (sInf {c | 0 ≤ c ∧ ∀ (i j : x9) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (x10 i j).coeff g)‖ ≤ Real.exp c}) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 _
      have q11 := @HMatrix.instNegEl._proof_1 S S (MonoidAlgebra K G) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg A
      have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q20 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q8
        (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q10 (Rep.reidx q3 q7)) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (-A) _ (fun i => -q8 i) q10 q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 S K G qi1 (-A)) _ q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 S K G qi1 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q8 q10 q9) :);
        have q16 := (Transfer.tr_eq _ _ (logHouse (-A)) (logHouse A) _ _ q14 q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => @q0 (q2 (q7.run q17)) (q8 q17) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q16 q18) :) :);
        (Transfer.discharge _ _ (opObj S K G) _ _ q6 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
      exact Transfer.doneClose _ _ q23); rename_i qc1 _; clear S qc1 logHouse_neg A; intro S A); simp

theorem Bdd.neg (h : A.Bdd x) : (-A).Bdd x := by (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Matrix x11 x11 (MonoidAlgebra K G)}, ∀ {x13 : ℝ}, (∀ (i j : x11) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
                                                    (x12 i j).coeff g)‖ ≤ Real.exp x13) → ∀ (i : x11), ∀ (j : x11), ∀ (g : G), ∀ (v : Arch K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch K) K (fun x => ℂ) _ v (@DFunLike.coe (G →₀ K) G
                                                    (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@Neg.neg (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.neg x11 x11 (MonoidAlgebra K G) (@NegZeroClass.toNeg (MonoidAlgebra K G)
                                                    (@SubNegZeroMonoid.toNegZeroClass (MonoidAlgebra K G) (@SubtractionMonoid.toSubNegZeroMonoid (MonoidAlgebra K G) (@SubtractionCommMonoid.toSubtractionMonoid (MonoidAlgebra K G)
                                                    (@AddCommGroup.toDivisionAddCommMonoid (MonoidAlgebra K G) (@Ring.toAddCommGroup (MonoidAlgebra K G) _))))))) x12 i j)) g))) (Real.exp x13) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 qi2 qi3 _
                                                     have q19 := @HMatrix.instNegEl._proof_1 S S (MonoidAlgebra K G) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg A
                                                     have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                       (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :);
                                                       have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q5 :); have q29 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2
                                                       (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
                                                       (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
                                                       (opObj S K G) _ A _ q8 q12 q9 :); have q27 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage x q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                       (fixed ℝ) _ x _ q10 q13 q11 :); have q15 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ =>
                                                       ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
                                                       (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q10 i⟩) q14 :); have q26 := (fun
                                                       (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q16.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 (q16.run i) i_1 j).coeff g)‖ ≤ Real.exp
                                                       (q10 (q16.run i))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage)
                                                       (Rep.reidx (Rep.reidx q3 q7) q16) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q18
                                                       (Rep.reidx (Rep.reidx q3 q7) q16)) (@Rep.reidx _ _ _ A q8 q9 q16)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (-A) _
                                                       (fun i => -q8 (q16.run i)) q18 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q10 (q16.run i)) q21 (Rep.reidx q11 q16) :);
                                                       have q23 := (@Transfer.Prog.tr_readProp q16.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G)
                                                       (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ)
                                                       (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty S) (-A)) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q16.run i))⟩, -q8 (q16.run i)⟩, q10 (q16.run i)⟩) q22 :); have q25 := (Transfer.finish
                                                       (Bdd (-A) x) _ q23 (fun (q24 : ShelfModel.Sample) => q0 (q17 q24)) :); (Transfer.doneBase q16.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q26 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q27 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q29 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
                                                     exact Transfer.doneClose _ _ q32); rename_i qc1 _; clear S qc1 A x neg h; intro S A x h); simpa

theorem Bdd.add (h : A.Bdd x) (k : B.Bdd y) : (A+B).Bdd (max x y + 1) := by
  (suffices q0 : ∀ {x14 : Type}, ∀ {x15 : Matrix x14 x14 (MonoidAlgebra K G)}, ∀ {x16 : ℝ}, (∀ (i j : x14) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (x15 i j).coeff g)‖ ≤ Real.exp x16) → ∀ {x18 : Matrix x14 x14 (MonoidAlgebra K G)}, ∀ {x19 : ℝ}, (∀ (i j : x14) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (x18 i j).coeff g)‖ ≤ Real.exp x19) → ∀ (i : x14), ∀ (j : x14), ∀ (g : G), ∀ (v : Arch K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch K) K (fun x => ℂ) _ v (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _
     (@HAdd.hAdd (Matrix x14 x14 (MonoidAlgebra K G)) (Matrix x14 x14 (MonoidAlgebra K G)) (Matrix x14 x14 (MonoidAlgebra K G)) (@instHAdd (Matrix x14 x14 (MonoidAlgebra K G)) (@Matrix.add x14 x14 (MonoidAlgebra K G) (@AddCommMagma.toAdd
     (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring
     (MonoidAlgebra K G) _))))))) x15 x18 i j)) g))) (Real.exp (max x16 x19 + 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 _
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      let q14 := fixed ℝ
      let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q36 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd A B
      let q51 := max x y + 1
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q64 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q15 q10 :); have q62 := (fun (q12 : ShelfModel.Sample → ℝ)
        (q13 : Rep q8.stage x q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ x _ q12 q16 q13 :); have q19 := (@Transfer.Prog.tr_readProp q8.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q18 A) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run i)⟩, q9 i⟩, q12 i⟩) q17 :); have q61 := (fun (q20 : Reidx q8.stage)
        (q21 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q20.run i) i_1 j).coeff g)‖ ≤ Real.exp (q12 (q20.run i))) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q8) q20) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
        (q20.run i))) q22 (Rep.reidx (Rep.reidx q3 q8) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q23 :); have q60 := (fun (q25 : Reidx q20.stage)
        (q26 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q20.run (q25.run i)))) (q2 (q8.run (q20.run (q25.run i)))) (MonoidAlgebra K G)) (q27 : Rep q25.stage B q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q8.run (q20.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 _ B _ q26 q30 q27 :); have q58 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q25.stage y q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ y _ q28 q31 q29 :);
        have q33 := (@Transfer.Prog.tr_readProp q25.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 q18 B) y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run i)))⟩, q26 i⟩, q28 i⟩) q32 :); have q57 := (fun (q34 : Reidx q25.stage) (q35 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run (q25.run
        (q34.run i))))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q26 (q34.run i) i_1 j).coeff g)‖ ≤ Real.exp (q28 (q34.run i))) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) q34 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q34.run i))))) q38 q37 :); have q40 := (Rep.reidx (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A q9 q10 q20) q25) q34 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q9 (q20.run (q25.run (q34.run i)))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))
        (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q26 (q34.run i)) q41 (@Rep.reidx _ q11 _ B q26 q27 q34) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ (A + B) _ (fun i => q9
        (q20.run (q25.run (q34.run i))) + q26 (q34.run i)) q38 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q42) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q20) q25) q34 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ x _ (fun i => q12 (q20.run (q25.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ y _ (fun i => q28 (q34.run i)) q45 (Rep.reidx q29 q34) :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax x y) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (max x y) _ (fun i => max (q12 (q20.run (q25.run (q34.run i)))) (q28
        (q34.run i))) (@Transfer.Prog.models_empty q34.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ 1 _ (fun i => 1) q48 (@Transfer.tr_std q34.stage ℝ 1) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd (max x y) 1) _ q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q51 _ (fun i => max (q12 (q20.run (q25.run (q34.run i)))) (q28 (q34.run i)) + 1) q43 q50 :);
        have q53 := (@Transfer.Prog.tr_readProp q34.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 q18 (A + B)) q51) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run (q34.run i))))⟩, q9 (q20.run (q25.run (q34.run i))) + q26 (q34.run i)⟩, max (q12 (q20.run (q25.run (q34.run i)))) (q28
        (q34.run i)) + 1⟩) q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 (q21 (q25.run (q34.run q54))) (q35 q54) :); (Transfer.doneBase q34.stage _ (Transfer.finish (Bdd (A + B) q51) _ q53 q55) :) :);
        (Transfer.dischargeProof _ _ _ k _ q33 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q58 :) :); (Transfer.discharge _ _ q11 _ _ q24 q60 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q61 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q62 :) :); (Transfer.discharge _ _ q11 _ _ q7 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :)
      exact Transfer.doneClose _ _ q67); rename_i qc1 _; clear S qc1 A B x y add h k; intro S A x h B y k)
  intro i j g v
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (h ..) (k ..)).trans ?_)
  rw [Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (le_max_left x y), Real.exp_le_exp.mpr (le_max_right x y),
    Real.add_one_le_exp 1, Real.exp_pos (max x y)]

private lemma norm_sum_aux {ι : Type} (s : Finset ι) {f : ι → ℂ} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ Real.exp b) (h : ∀ i, ‖f i‖ ≤ Real.exp a) :
    ‖∑ i ∈ s, f i‖ ≤ Real.exp (a + b) := by
  refine (norm_sum_le_of_le _ fun i _ => h i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)

theorem Bdd.mul (h : A.Bdd x) (k : B.Bdd y) {s : Finset G} (hs : A.Supported s) :
    (A*B).Bdd (x + y + std (s.card : ℝ) + hlog (hcard S)) := by
  (suffices q0 : ∀ {x16 : Type}, ∀ {x17 : Matrix x16 x16 (MonoidAlgebra K G)}, ∀ {x18 : ℝ}, (∀ (i j : x16) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (x17 i j).coeff g)‖ ≤ Real.exp x18) → ∀ {x20 : Matrix x16 x16 (MonoidAlgebra K G)}, ∀ {x21 : ℝ}, (∀ (i j : x16) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (x20 i j).coeff g)‖ ≤ Real.exp x21) → (∀ (i j : x16)
     (g : G), DFunLike.coe (x17 i j).coeff g ≠ 0 → g ∈ SetLike.coe s) → ∀ (capture : Fintype x16), ∀ (i : x16), ∀ (j : x16), ∀ (g : G), ∀ (v : Arch K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch K) K (fun x => ℂ) _ v (@DFunLike.coe
     (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x16 x16 (MonoidAlgebra K G)) (Matrix x16 x16 (MonoidAlgebra K G)) (Matrix x16 x16 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x16 x16 x16
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring
     (MonoidAlgebra K G) _))) x17 x20 i j)) g))) (Real.exp (x18 + x21 + Nat.cast (Finset.card s) + Real.log (Nat.cast (Nat.card x16)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 _
      let q4 := GermKit.U.standard Type
      let q11 := opObj S K G
      let q14 := fixed ℝ
      let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q46 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A B
      let q54 := x + y + std (Nat.cast (Finset.card s))
      let q55 : (Hy ℝ) := hnatCast (hcard S)
      have q56 := @instAddHy._proof_1 ℝ Real.instAdd q54 (hlog q55)
      have q57 := @instAddHy._proof_1 ℝ Real.instAdd (x + y) (std (Nat.cast (Finset.card s)))
      let q73 := q54 + hlog q55
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q90 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage A q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ q9 q15 q10 :); have q88 := (fun (q12 : ShelfModel.Sample → ℝ)
        (q13 : Rep q8.stage x q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ x _ q12 q16 q13 :); have q19 := (@Transfer.Prog.tr_readProp q8.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q18 A) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run i)⟩, q9 i⟩, q12 i⟩) q17 :); have q87 := (fun (q20 : Reidx q8.stage)
        (q21 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q9 (q20.run i) i_1 j).coeff g)‖ ≤ Real.exp (q12 (q20.run i))) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q8) q20) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
        (q20.run i))) q22 (Rep.reidx (Rep.reidx q3 q8) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q23 :); have q86 := (fun (q25 : Reidx q20.stage)
        (q26 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q20.run (q25.run i)))) (q2 (q8.run (q20.run (q25.run i)))) (MonoidAlgebra K G)) (q27 : Rep q25.stage B q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q8.run (q20.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 _ B _ q26 q30 q27 :); have q84 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q25.stage y q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ y _ q28 q31 q29 :);
        have q33 := (@Transfer.Prog.tr_readProp q25.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q11 q18 B) y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run i)))⟩, q26 i⟩, q28 i⟩) q32 :); have q83 := (fun (q34 : Reidx q25.stage) (q35 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run (q25.run
        (q34.run i))))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q26 (q34.run i) i_1 j).coeff g)‖ ≤ Real.exp (q28 (q34.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q20) q25) q34 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q36 :); have q38 := (Rep.reidx (@Rep.reidx _ q11 _ A _
        (@Rep.reidx _ q11 _ A q9 q10 q20) q25) q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 _ A _ (fun i => q9 (q20.run (q25.run (q34.run i)))) q37 q38 :);
        have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ SetLike.coe s) _ _ q39 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q20) q25) q34 :); have q82 := (fun
        (q41 : Reidx q34.stage) (q42 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q20.run (q25.run (q34.run (q41.run i)))))) (g : G), DFunLike.coe (q9 (q20.run (q25.run (q34.run (q41.run i)))) i_1 j).coeff g ≠ 0 → g ∈ SetLike.coe s) =>
        have q80 := (fun (q43 : Reidx q41.stage) (q44 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i)))))))) (q45 : Rep q43.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype
        (q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i)))))))) idxFin q44) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i)))))))
        (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q36 q41) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q34.run (q41.run
        (q43.run i))))))) q47 (Rep.reidx (@Rep.reidx _ q4 _ S _ q36 q41) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i))))))) q48 (Rep.reidx
        (@Rep.reidx _ q4 _ S _ q36 q41) q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q44 q49 q45 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q9 (q20.run (q25.run (q34.run (q41.run (q43.run i)))))) q50 (@Rep.reidx _ q11 _ A _ (@Rep.reidx _ q11 _ A _ q38 q41) q43) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q26 (q34.run (q41.run (q43.run i)))) q51 (@Rep.reidx _ q11 _ B _
        (@Rep.reidx _ q11 _ B _ (@Rep.reidx _ q11 _ B q26 q27 q34) q41) q43) :); have q53 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q18 (A * B) (fun i =>
        ⟨PUnit.unit, q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i))))))⟩) (fun i => q9 (q20.run (q25.run (q34.run (q41.run (q43.run i))))) * q26 (q34.run (q41.run (q43.run i)))) q47
        (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ x _ (fun i => q12 (q20.run (q25.run (q34.run (q41.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx
        (Rep.reidx q58 q41) q43) :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q34) q41) q43 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ y _ (fun i => q28 (q34.run (q41.run (q43.run i)))) q59 q60 :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x y) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (x + y) _ (fun i => q12 (q20.run (q25.run (q34.run (q41.run
        (q43.run i))))) + q28 (q34.run (q41.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q62 :); have q64 := (@Transfer.tr_std q43.stage ℝ (Nat.cast (Finset.card s)) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ (std (Nat.cast (Finset.card s))) _ (fun i => Nat.cast (Finset.card s)) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q54 _ (fun i => q12 (q20.run (q25.run (q34.run (q41.run (q43.run i))))) + q28
        (q34.run (q41.run (q43.run i))) + Nat.cast (Finset.card s)) (@Transfer.Prog.models_empty q43.stage) (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q65) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q47 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i)))))))) (@Transfer.Prog.models_empty q43.stage) q67 :);
        have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q55 _ (fun i => Nat.cast (Nat.card (q2 (q8.run (q20.run (q25.run
        (q34.run (q41.run (q43.run i))))))))) (@Transfer.Prog.models_empty q43.stage) q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q55) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _
        (hlog q55) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i)))))))))) q66 q71 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q73 _ (fun i => q12 (q20.run (q25.run
        (q34.run (q41.run (q43.run i))))) + q28 (q34.run (q41.run (q43.run i))) + Nat.cast (Finset.card s) + Real.log (Nat.cast (Nat.card (q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i)))))))))) q53
        (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q72) :); have q75 := (@Transfer.Prog.tr_readProp q43.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G)
        (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q11 q18 (A * B)) q73) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q20.run (q25.run (q34.run (q41.run (q43.run i))))))⟩, q9 (q20.run (q25.run (q34.run (q41.run (q43.run i))))) * q26 (q34.run
        (q41.run (q43.run i)))⟩, q12 (q20.run (q25.run (q34.run (q41.run (q43.run i))))) + q28 (q34.run (q41.run (q43.run i))) + Nat.cast (Finset.card s) + Real.log (Nat.cast (Nat.card (q2 (q8.run (q20.run (q25.run (q34.run (q41.run
        (q43.run i)))))))))⟩) q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => q0 (q21 (q25.run (q34.run (q41.run (q43.run q76))))) (q35 (q41.run (q43.run q76))) (q42 (q43.run q76)) (q44 q76) :); (Transfer.doneBase q43.stage _
        (Transfer.finish (Bdd (A * B) q73) _ q75 q78) :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ q18 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ S _ q36 q41))) q80 :) :); (Transfer.dischargeProof _ _ _ hs _ q40 q82 :) :); (Transfer.dischargeProof _ _ _ k _ q33 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q84 :) :);
        (Transfer.discharge _ _ q11 _ _ q24 q86 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q88 :) :); (Transfer.discharge _ _ q11 _ _ q7 q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
      exact Transfer.doneClose _ _ q93); rename_i qc1 _; clear S qc1 A B x y mul h k hs; intro S A x h B y k hs capture)
  intro i j g v
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum,
    Nat.card_eq_fintype_card]
  have : Nonempty S := ⟨i⟩
  refine norm_sum_aux _ (by rw [Finset.card_univ, Real.exp_log (by positivity)]) ?_
  intro l
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
  have sub : (A i l).coeff.support ⊆ s := fun g hg => hs i l g (Finsupp.mem_support_iff.mp hg)
  have le := Finset.card_le_card sub
  refine norm_sum_aux _ ((Nat.cast_le.mpr le).trans ?_) ?_
  · linarith [Real.add_one_le_exp s.card]
  intro g'
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (h ..) (k ..) (norm_nonneg _) (Real.exp_nonneg _)

def archBdd (a : Hy K) (x : ℝˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × K) × ℝ) (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v (delta% (delta% ρ.1).2)‖ ≤ Real.exp (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × K) (fun ρ => ℝ) (fixed ℝ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty a) x)

theorem bdd_iff : A.Bdd x ↔ ∀ i j g, archBdd (A.coeff i j g) x := by (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {x : ℝ}, (∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
                                                                        (A i j).coeff g)‖ ≤ Real.exp x) ↔ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp x from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 _ _ _
                                                                         let q10 := opObj S K G
                                                                         have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type) (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                           (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q5 :); have q52 := (fun
                                                                           (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) =>
                                                                           have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                                                           (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ q8 q13 q9 :); have q50 := (fun
                                                                           (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q7.stage x q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q11 q14 q12 :);
                                                                           have q16 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G)
                                                                           (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
                                                                           (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q11 i⟩) q15 :);
                                                                           have q45 := (fun (q17 : Obj.El S) (q18 : Reidx q7.stage) (q19 : (i : ShelfModel.Sample) → q2 (q7.run (q18.run i))) (q20 : Rep q18.stage q17 q19) => have q43 := (fun
                                                                           (q21 : Obj.El S) (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q7.run (q18.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q41 := (fun
                                                                           (q25 : Hy G) (q26 : Reidx q22.stage) (q27 : ShelfModel.Sample → G) (q28 : Rep q26.stage q25 q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                           (Rep.reidx q3 q7) q18) q22) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q18.run (q22.run
                                                                           (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Rep.reidx (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q18) q22) q26 :);
                                                                           have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q18.run (q22.run (q26.run i)))) q30 q31 :);
                                                                           have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q17 _ (fun i => q19 (q22.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q20 q22) q26) :);
                                                                           have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q21 _ (fun i => q23 (q26.run i)) q33 (Rep.reidx q24 q26) :); have q35 := (Transfer.Prog.models_push _
                                                                           (fun ρ => G) (fixed G) _ q25 _ q27 q34 q28 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A q17 q21 q25) _ q35 :);
                                                                           have q37 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A q17 q21 q25) _ (fun i => DFunLike.coe (q8 (q18.run (q22.run (q26.run i))) (q19 (q22.run
                                                                           (q26.run i))) (q23 (q26.run i))).coeff (q27 i)) (@Transfer.Prog.models_empty q26.stage) q36 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q18) q22) q26 :);
                                                                           have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q11 (q18.run (q22.run (q26.run i)))) q37 q38 :); (Transfer.Prog.tr_readProp _
                                                                           (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q39 :) :); (Transfer.tr_all _ _ (fun g => archBdd (coeff A q17 q21 g) x) (fun i g =>
                                                                           ∀ (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 (q18.run (q22.run i)) (q19 (q22.run i)) (q23 i)).coeff g)‖ ≤ Real.exp (q11 (q18.run (q22.run i))))
                                                                           (@Transfer.tr_std q22.stage Type G) q41 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), archBdd (coeff A q17 j g) x) (fun i j => ∀ (g : G)
                                                                           (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 (q18.run i) (q19 i) j).coeff g)‖ ≤ Real.exp (q11 (q18.run i))) (Rep.reidx (Rep.reidx q3 q7) q18) q43 :) :);
                                                                           have q46 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S) (g : Hy G), archBdd (coeff A i j g) x) (fun i i_1 => ∀ (j : q2 (q7.run i)) (g : G)
                                                                           (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 i i_1 j).coeff g)‖ ≤ Real.exp (q11 i)) (Rep.reidx q3 q7) q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => @q0
                                                                           (q2 (q7.run q47)) (q8 q47) (q11 q47) :); have q49 := (Transfer.finish _ _ (Transfer.tr_iff (Bdd A x) _ _ _ q16 q46) q48 :); (Transfer.doneBase q7.stage _ q49 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q50 :) :); (Transfer.discharge _ _ q10 _ _ q6 q52 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :)
                                                                         exact Transfer.doneClose _ _ q55); rename_i qc1 _; clear S qc1 A x bdd_iff; intro S A x); rfl

theorem bdd_scalar {a : Hy K} (ha : archBdd a x) : (scalar a : Op S K G).Bdd x :=
  bdd_iff.mpr fun _ _ _ => by
    rw [coeff_scalar]; split
    · exact ha
    · (suffices q0 : ∀ {x : ℝ} (v : Arch K), ‖DFunLike.coe v 0‖ ≤ Real.exp x from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ _ _ _ _ _ _
          have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 K 0) :); have q9 := (fun
            (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q5 :); have q8 := (Transfer.finish (@archBdd K _ 0 x) _ q6 (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :)
          exact Transfer.doneClose _ _ q11); clear x bdd_scalar ha; intro x); simp [Real.exp_nonneg]

theorem bdd_scalar_iff [Nonempty S] {a : Hy K} :
    (scalar a : Op S K G).Bdd x ↔ archBdd a x := by
  inhabit S.El
  exact ⟨fun h => by simpa [coeff_scalar] using bdd_iff.mp h default default 1, bdd_scalar⟩

theorem Bdd.scalar_mul (h : A.Bdd x) {a : Hy K} (ha : archBdd a y) :
    (scalar a * A).Bdd (y+x) := by
  refine bdd_iff.mpr fun i j g => ?_
  rw [coeff_scalar_mul]
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {x : ℝ}, (∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (A i j).coeff g)‖ ≤ Real.exp x) → ∀ {a : K} {y : ℝ}, (∀ (v : Arch K), ‖DFunLike.coe v a‖ ≤ Real.exp y) → ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (a * DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp (y + x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      let q10 := opObj S K G
      have q37 := @instMulHy._proof_1 K instDistribOfSemiring.toMul a (coeff A i j g)
      have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q73 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q10 _ A _ q8 q13 q9 :); have q71 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q7.stage x q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q11 q14 q12 :);
        have q16 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q11 i⟩) q15 :); have q70 := (fun (q17 : Reidx q7.stage)
        (q18 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q17.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q8 (q17.run i) i_1 j).coeff g)‖ ≤ Real.exp (q11 (q17.run i))) => have q68 := (fun (q19 : ShelfModel.Sample → K)
        (q20 : Rep q17.stage a q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ a _ q19 (@Transfer.Prog.models_empty q17.stage) q20 :); have q66 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q17.stage y q21) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q21 q23 q22 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q24 :); have q65 := (fun
        (q26 : Reidx q17.stage) (q27 : ∀ (i : ShelfModel.Sample) (v : Arch K), ‖DFunLike.coe v (q19 (q26.run i))‖ ≤ Real.exp (q21 (q26.run i))) => have q63 := (fun (q28 : Reidx q26.stage) (q29 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run
        (q26.run (q28.run i))))) (q30 : Rep q28.stage i q29) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q26) q28 :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q17) q26) q28 :); have q62 := (fun
        (q32 : Reidx q28.stage) (q33 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run (q26.run (q28.run (q32.run i)))))) (q34 : Rep q32.stage j q33) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q26) q28) q32 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ a _ (fun i => q19 (q26.run (q28.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q38 :); have q40 := (Rep.reidx (@Rep.reidx _ q10 _ A _
        (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q17) q26) q28) q32 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run (q26.run (q28.run (q32.run i))))))
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ S _ q31 q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q17.run (q26.run (q28.run
        (q32.run i))))) q41 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q29 (q32.run i)) q42 (@Rep.reidx _ S _ i q29 q30 q32) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ j _ q33 q43 q34 :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q26) q28) q32 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q21 (q26.run (q28.run (q32.run i))))
        (@Transfer.Prog.models_empty q32.stage) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q11 (q17.run (q26.run (q28.run (q32.run i))))) q50 (Rep.reidx q51 q32) :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd y x) _ q52 :); have q60 := (fun (q35 : ShelfModel.Sample → G) (q36 : Rep q32.stage g q35) => have q45 := (Transfer.Prog.models_push _ (fun ρ => G)
        (fixed G) _ g _ q35 q44 q36 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A i j g) _ (fun i => DFunLike.coe
        (q8 (q17.run (q26.run (q28.run (q32.run i)))) (q29 (q32.run i)) (q33 i)).coeff (q35 i)) q39 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (a * coeff A i j g) _ (fun i => q19 (q26.run (q28.run
        (q32.run i))) * DFunLike.coe (q8 (q17.run (q26.run (q28.run (q32.run i)))) (q29 (q32.run i)) (q33 i)).coeff (q35 i)) (@Transfer.Prog.models_empty q32.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q47) :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (y + x) _ (fun i => q21 (q26.run (q28.run (q32.run i))) + q11 (q17.run (q26.run (q28.run (q32.run i))))) q48 q53 :); have q55 := (Transfer.Prog.tr_readProp _
        (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q54 :); have q58 := (fun (q56 : ShelfModel.Sample) => q0 (q18 (q26.run (q28.run (q32.run q56)))) (q27 (q28.run (q32.run q56))) (q29 (q32.run q56)) (q33 q56)
        (q35 q56) :); have q59 := (Transfer.finish (archBdd (a * coeff A i j g) (y + x)) _ q55 q58 :); (Transfer.doneBase q32.stage _ q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32.stage Type G) q60 :) :);
        (Transfer.discharge _ _ _ _ _ q31 q62 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q26) q63 :) :); (Transfer.dischargeProof _ _ _ ha _ q25 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q17.stage Type ℝ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type K) q68 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type ℝ) q71 :) :); (Transfer.discharge _ _ q10 _ _ q6 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
      exact Transfer.doneClose _ _ q76); rename_i qc1 _; clear S qc1 A x y scalar_mul h a ha i j g; intro S A x h a y ha i j g)
  intro v
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (ha _) (h ..) (norm_nonneg _) (Real.exp_nonneg _)

end OAI.NumberTheory.ShaFiniteness.Op
