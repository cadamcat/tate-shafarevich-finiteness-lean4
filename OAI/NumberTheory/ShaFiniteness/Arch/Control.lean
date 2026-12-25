-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Op.Rat

/-!
# Controlled gate operators
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas Classical

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
variable (g : S ⟶ᵢ fixed G)

lemma coeff_control (i j : S) (h : Hy G) :
    (control g : Op S K G).coeff i j h = if i = j ∧ g i = h then 1 else 0 := by
  split_ifs with e <;> (first
                        | (suffices q0 : ∀ {S : Type} (i j : S) (g : S → G) (h : G), i = j ∧ g i = h → ∀ (capture : DecidableEq S), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (Matrix.diagonal (fun (i : S) => MonoidAlgebra.single (g i) (OfNat.ofNat (nat_lit 1))) i j)) h = OfNat.ofNat (nat_lit 1) from (by
                              rename_i qi1 qi2 qi3
                              set_option backward.isDefEq.respectTransparency false in
                              have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q52 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                (q6 : Rep q4.stage i q5) => have q50 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7.stage Type G) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q48 := (fun
                                (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run i))) → G) (q15 : Rep q13.stage g q14) => have q18 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q7) q13)
                                (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                                (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q19 (@Transfer.tr_std q13.stage Type G) :);
                                have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed G)) _ g _ q14 q20 q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q5 (q7.run
                                (q13.run i))) q21 (Rep.reidx (Rep.reidx q6 q7) q13) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed G) g i) _ q22 :); have q46 := (fun (q16 : ShelfModel.Sample → G)
                                (q17 : Rep q13.stage h q16) => have q24 := (Transfer.tr_and _ _ _ _ q18 (Transfer.tr_eq _ _ (ieval g i) _ _ _ q23 q17) :); have q45 := (fun (q25 : Reidx q13.stage) (q26 : ∀ (i : ShelfModel.Sample), q5 (q7.run
                                (q13.run (q25.run i))) = q8 (q13.run (q25.run i)) ∧ q14 (q25.run i) (q5 (q7.run (q13.run (q25.run i)))) = q16 (q25.run i)) => have q43 := (fun (q27 : Reidx q25.stage)
                                (q28 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run (q13.run (q25.run (q27.run i))))))) (q29 : Rep q27.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run
                                (q13.run (q25.run (q27.run i))))))) idxDec q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q25.run (q27.run i))))))
                                (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q25) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q28 q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) (Arr S (fixed G)) _ g _ (fun i => q14 (q25.run (q27.run i))) q31 (@Rep.reidx _ _ _ g _
                                (@Rep.reidx _ _ _ g q14 q15 q25) q27) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@control._proof_1 S qi1 K G qi2 qi3 g) _ q32 :); have q34 := (@Transfer.Prog.models_push q27.stage
                                ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (control g) (fun i =>
                                ⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q25.run (q27.run i)))))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single (q14 (q25.run (q27.run i)) i_1) 1) q30 q33 :);
                                have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q5 (q7.run (q13.run (q25.run (q27.run i))))) q34 (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i _ (Rep.reidx
                                (Rep.reidx q6 q7) q13) q25) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q8 (q13.run (q25.run (q27.run i)))) q35 (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j _
                                (Rep.reidx q9 q13) q25) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ (fun i => q16 (q25.run (q27.run i))) q36 (Rep.reidx (Rep.reidx q17 q25) q27) :);
                                have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi2 (control g) i j h) _ q37 :); have q39 := (Transfer.tr_eq _ _ (coeff (control g) i j h) _ _ _ q38 (@Transfer.tr_std q27.stage K 1) :);
                                have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _ _ _ (q26 (q27.run q40)) (q28 q40) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx
                                (Rep.reidx q3 q4) q7) q13) q25))) q43 :) :); (Transfer.dischargeProof _ _ _ e _ q24 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type G) q46 :) :); (Transfer.discharge _ _ (Arr S
                                (fixed G)) _ _ q12 q48 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q50 :) :); (Transfer.discharge _ _ _ _ _ q3 q52 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :)
                              exact Transfer.doneClose _ _ q55); rename_i qi1 _ _; clear S qi1 g coeff_control i j h e; intro S i j g h e capture)
                        | (suffices q0 : ∀ {S : Type} (i j : S) (g : S → G) (h : G), ¬(i = j ∧ g i = h) → ∀ (capture : DecidableEq S), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (Matrix.diagonal (fun (i : S) => MonoidAlgebra.single (g i) (OfNat.ofNat (nat_lit 1))) i j)) h = OfNat.ofNat (nat_lit 0) from (by
                              rename_i qi1 qi2 qi3
                              set_option backward.isDefEq.respectTransparency false in
                              have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                (q6 : Rep q4.stage i q5) => have q51 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7.stage Type G) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q49 := (fun
                                (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run i))) → G) (q15 : Rep q13.stage g q14) => have q18 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q7) q13)
                                (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                                (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q19 (@Transfer.tr_std q13.stage Type G) :);
                                have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed G)) _ g _ q14 q20 q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q5 (q7.run
                                (q13.run i))) q21 (Rep.reidx (Rep.reidx q6 q7) q13) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed G) g i) _ q22 :); have q47 := (fun (q16 : ShelfModel.Sample → G)
                                (q17 : Rep q13.stage h q16) => have q24 := (Transfer.tr_and _ _ _ _ q18 (Transfer.tr_eq _ _ (ieval g i) _ _ _ q23 q17) :); have q45 := (fun (q25 : Reidx q13.stage) (q26 : ∀ (i : ShelfModel.Sample), ¬(q5
                                (q7.run (q13.run (q25.run i))) = q8 (q13.run (q25.run i)) ∧ q14 (q25.run i) (q5 (q7.run (q13.run (q25.run i)))) = q16 (q25.run i))) => have q43 := (fun (q27 : Reidx q25.stage)
                                (q28 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run (q13.run (q25.run (q27.run i))))))) (q29 : Rep q27.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run
                                (q13.run (q25.run (q27.run i))))))) idxDec q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q25.run (q27.run i))))))
                                (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q25) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q28 q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) (Arr S (fixed G)) _ g _ (fun i => q14 (q25.run (q27.run i))) q31 (@Rep.reidx _ _ _ g _
                                (@Rep.reidx _ _ _ g q14 q15 q25) q27) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@control._proof_1 S qi1 K G qi2 qi3 g) _ q32 :); have q34 := (@Transfer.Prog.models_push q27.stage
                                ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (control g) (fun i =>
                                ⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q25.run (q27.run i)))))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single (q14 (q25.run (q27.run i)) i_1) 1) q30 q33 :);
                                have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q5 (q7.run (q13.run (q25.run (q27.run i))))) q34 (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i _ (Rep.reidx
                                (Rep.reidx q6 q7) q13) q25) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q8 (q13.run (q25.run (q27.run i)))) q35 (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j _
                                (Rep.reidx q9 q13) q25) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ (fun i => q16 (q25.run (q27.run i))) q36 (Rep.reidx (Rep.reidx q17 q25) q27) :);
                                have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi2 (control g) i j h) _ q37 :); have q39 := (Transfer.tr_eq _ _ (coeff (control g) i j h) _ _ _ q38 (@Transfer.tr_std q27.stage K 0) :);
                                have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _ _ _ (q26 (q27.run q40)) (q28 q40) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx
                                (Rep.reidx q3 q4) q7) q13) q25))) q43 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_not _ _ q24) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type G) q47 :) :);
                                (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q12 q49 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q51 :) :); (Transfer.discharge _ _ _ _ _ q3 q53 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
                              exact Transfer.doneClose _ _ q56); rename_i qi1 _ _; clear S qi1 g coeff_control i j h e; intro S i j g h e capture))
  · rcases e with ⟨rfl, rfl⟩; simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all

lemma binary_control : (control g : Op S K G).Binary := by
  intro i j h
  rw [coeff_control]
  split <;> simp

lemma cost_control [NumberField K] (n : ℕˢ) :
    (control g : Op S K G).cost n = 0 := (binary_control g).cost _

lemma supported_control_iff {s : Set G} :
    (control g : Op S K G).Supported s ↔ (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → G)) (fun ρ => ∀ (i : (delta% (delta% ρ.1).2)), (delta% ρ.2) i ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      (delta% ρ.2) → G) (Arr S (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g)) := by
  (suffices q0 : ∀ {S : Type} (capture : DecidableEq S) (g : S → G), (∀ (i j : S) (g_1 : G), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (Matrix.diagonal (fun (i : S) => MonoidAlgebra.single (g i) (OfNat.ofNat
     (nat_lit 1))) i j)) g_1 ≠ OfNat.ofNat (nat_lit 0) → g_1 ∈ s) ↔ ∀ (i : S), g i ∈ s from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q26 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q7 (@Transfer.tr_std q4.stage Type G) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q24 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → G) (q12 : Rep q10.stage g q11) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@control._proof_1 S qi1 K G qi2 qi3 g) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ q11 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13 (@Rep.reidx _ _ _ _ q5 q6 q10)) q12) :);
        have q15 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S)
        (control g) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single (q11 i i_1) 1) q13 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) (Arr S (fixed G)) _ g _ q11 q13 q12 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : ρ.1.2), ρ.2 i ∈ s) _ _ q17 :); have q19 := (Transfer.tr_iff (Supported (K := K) (control g) s) _ _ _ q16 q18 :); have q22 := (fun (q20 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q20))) (q5 (q10.run q20)) (q11 q20) :);
        (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q19 q22) :) :); (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q9 q24 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
      exact Transfer.doneClose _ _ q30); rename_i qi1 _ _; clear S qi1 g supported_control_iff; intro S capture g)
  constructor
  · exact fun h i => h i i _ (by simp)
  · intro h i j a e
    rw [Matrix.diagonal_apply] at e
    split at e <;> simp [Finsupp.single_apply] at e
    subst a; exact h _

lemma coeff_control_mul (B : Op S K G) (i j : S) (h : Hy G) :
    (control g * B).coeff i j h = B.coeff i j ((g i)⁻¹ * h) := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : DecidableEq x12), ∀ (x15 : x12 → G), ∀ (x16 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x17 : x12), ∀ (x18 : x12), ∀ (x19 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x =>
     K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (Matrix.diagonal fun i => MonoidAlgebra.single
     (x15 i) 1) x16 x17 x18)) x19) (DFunLike.coe (x16 x17 x18).coeff ((x15 x17)⁻¹ * x19)) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q31 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi1 (control g) B
      let q48 := (ieval g i)⁻¹ * h
      have q52 := @instMulHy._proof_1 G qi3.toMulOneClass.toMul ((ieval g i)⁻¹) h
      have q53 := @instInvHy._proof_1 G DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv (ieval g i)
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q81 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q79 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7.stage Type G) :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q77 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run i))) → G) (q15 : Rep q13.stage g q14) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) q16 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q18 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q17 :); have q76 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q7.run (q13.run (q19.run i))))) (q2 (q4.run (q7.run (q13.run (q19.run i)))))
        (MonoidAlgebra K G)) (q21 : Rep q19.stage B q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q19 :); have q75 := (fun (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run
        (q13.run (q19.run (q23.run i)))))) (q25 : Rep q23.stage i q24) => have q35 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q5 q6 q7) q13) q19) q23 :); have q73 := (fun (q26 : Reidx q23.stage)
        (q27 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run i))))))) (q28 : Rep q26.stage j q27) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run i))))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q22 q23) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run i))))))) q32 (Rep.reidx (@Rep.reidx _ _ _ S _ q22 q23) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run i))))))) q33 (Rep.reidx (@Rep.reidx _ _ _ S _ q22 q23) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj S) _ idxFin _ (fun i => q5 (q7.run (q13.run (q19.run (q23.run (q26.run i)))))) q34 (Rep.reidx q35 q26) :); have q37 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q13) q19) q23) q26 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q8 (q13.run (q19.run (q23.run (q26.run i))))) q32 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) (Arr S
        (fixed G)) _ g _ (fun i => q14 (q19.run (q23.run (q26.run i)))) q38 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q14 q15 q19) q23) q26) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (@control._proof_1 S qi1 K G qi2 qi3 g) _ q39 :); have q41 := (@Transfer.Prog.models_push q26.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))
        (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin)
        (control g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run i))))))⟩, q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run i))))))⟩, q2 (q4.run (q7.run (q13.run (q19.run (q23.run
        (q26.run i))))))⟩, q5 (q7.run (q13.run (q19.run (q23.run (q26.run i)))))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single (q14 (q19.run (q23.run (q26.run i))) i_1) 1) q36 q40 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q20 (q23.run (q26.run i))) q41 (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q20 q21 q23) q26) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (control g * B) _ (fun i => (Matrix.diagonal fun i_1 => MonoidAlgebra.single (q14 (q19.run (q23.run (q26.run i))) i_1) 1) * q20
        (q23.run (q26.run i))) q32 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q42) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q24 (q26.run i)) q43 (@Rep.reidx _ S _ i q24 q25 q26) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q27 q44 q28 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ B _ (fun i => q20 (q23.run (q26.run i))) q32
        (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q20 q21 q23) q26) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q24 (q26.run i)) q49 (Rep.reidx q25 q26) :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) S _ j _ q27 q50 q28 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q32 (@Transfer.tr_std q26.stage Type G) :); have q55 := (Rep.reidx
        (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q14 q15 q19) q23) q26 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed G)) _ g _ (fun i => q14 (q19.run (q23.run (q26.run i)))) q54 q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q24 (q26.run i)) q56 (Rep.reidx q25 q26) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed G) g i) _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ (ieval g i) _ (fun i => q14 (q19.run (q23.run (q26.run i))) (q24 (q26.run i))) (@Transfer.Prog.models_empty q26.stage) q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ ((ieval g i)⁻¹) _ (fun i => (q14 (q19.run (q23.run (q26.run i))) (q24 (q26.run i)))⁻¹) (@Transfer.Prog.models_empty q26.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q59) :); have q71 := (fun (q29 : ShelfModel.Sample → G) (q30 : Rep q26.stage h q29) => have q46 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q29 q45 q30 :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi2 (control g * B) i j h) _ q46 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q29 q60 q30 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => G) (fixed G) _ q48 _ (fun i => (q14 (q19.run (q23.run (q26.run i))) (q24 (q26.run i)))⁻¹ * q29 i) q51 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q61) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi2 B i j q48) _ q62 :); have q64 := (Transfer.tr_eq _ _ (coeff (control g * B) i j h) (coeff B i j q48) _ _ q47 q63 :);
        have q69 : (∀ (q65 : ShelfModel.Sample), Eq (α := K) (DFunLike.coe (β := fun (x : G) => K) (HMul.hMul (α := Matrix (q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run q65))))))) (q2 (q4.run (q7.run (q13.run (q19.run (q23.run
          (q26.run q65))))))) (MonoidAlgebra K G)) (β := Matrix (q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run q65))))))) (q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run q65))))))) (MonoidAlgebra K G)) (Matrix.diagonal fun
          (i : q2 (q4.run (q7.run (q13.run (q19.run (q23.run (q26.run q65))))))) => MonoidAlgebra.single (q14 (q19.run (q23.run (q26.run q65))) i) (OfNat.ofNat (nat_lit 1))) (q20 (q23.run (q26.run q65))) (q24 (q26.run q65)) (q27 q65)).coeff
          (q29 q65) : K) (DFunLike.coe (β := fun (x : G) => K) (q20 (q23.run (q26.run q65)) (q24 (q26.run q65)) (q27 q65)).coeff ((q14 (q19.run (q23.run (q26.run q65))) (q24 (q26.run q65)))⁻¹ * q29 q65) : K)) := (fun
        (q65 : ShelfModel.Sample) => let q66 := (q19.run (q23.run (q26.run q65)) :); let q67 := (q7.run (q13.run q66) :); (@q0 (q2 (q4.run q67)) (q5 q67) (q8 (q13.run q66)) (q14 q66) (q20 (q23.run (q26.run q65))) (q24 (q26.run q65))
        (q27 q65) (q29 q65) :) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q64 q69) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type G) q71 :) :); (Transfer.discharge _ _ _ _ _
        (@Rep.reidx _ _ _ S _ q22 q23) q73 :) :); (Transfer.discharge _ _ _ _ _ q22 q75 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q18 q76 :) :); (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q12 q77 :) :); (Transfer.discharge _ _
        (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q4))) q79 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :)
      exact Transfer.doneClose _ _ q85); rename_i qi1 _ _; clear S qi1 g coeff_control_mul B i j h; intro S capture capture g B i j h)
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_mul_apply, one_mul]

lemma coeff_mul_control (B : Op S K G) (i j : S) (h : Hy G) :
    (B * control g).coeff i j h = B.coeff i j (h * (g j)⁻¹) := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x15 : DecidableEq x12), ∀ (x16 : x12 → G), ∀ (x17 : x12), ∀ (x18 : x12), ∀ (x19 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x =>
     K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x14 (Matrix.diagonal fun i => MonoidAlgebra.single
     (x16 i) 1) x17 x18)) x19) (DFunLike.coe (x14 x17 x18).coeff (x19 * (x16 x18)⁻¹)) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q31 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi1 B (control g)
      let q48 := h * (ieval g j)⁻¹
      have q49 := @instMulHy._proof_1 G qi3.toMulOneClass.toMul h ((ieval g j)⁻¹)
      have q51 := @instInvHy._proof_1 G DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv (ieval g j)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q80 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q79 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
        (MonoidAlgebra K G)) (q12 : Rep q10.stage B q11) => have q77 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q10.run (q13.run i))))) (q15 : Rep q13.stage (I := DecEqObj S) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q10.run (q13.run i))))) idxDec q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run i))))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q16
        (@Transfer.tr_std q13.stage Type G) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q75 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run
        (q19.run i)))) → G) (q21 : Rep q19.stage g q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q19 :); have q74 := (fun (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run
        (q13.run (q19.run (q23.run i)))))) (q25 : Rep q23.stage i q24) => have q35 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q5 q6 q10) q13) q19) q23 :); have q72 := (fun (q26 : Reidx q23.stage)
        (q27 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run i))))))) (q28 : Rep q26.stage j q27) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run i))))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q22 q23) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run i))))))) q32 (Rep.reidx (@Rep.reidx _ _ _ S _ q22 q23) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run i))))))) q33 (Rep.reidx (@Rep.reidx _ _ _ S _ q22 q23) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q13.run (q19.run (q23.run (q26.run i)))))) q34 (Rep.reidx q35 q26) :); have q37 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _
        (@Rep.reidx _ _ _ B q11 q12 q13) q19) q23) q26 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q11 (q13.run (q19.run (q23.run
        (q26.run i))))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q14 (q19.run (q23.run (q26.run i)))) q32 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q14 q15 q19) q23) q26) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) (Arr S (fixed G)) _ g _ (fun i => q20 (q23.run (q26.run i))) q39 (@Rep.reidx _ _ _ g _
        (@Rep.reidx _ _ _ g q20 q21 q23) q26) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@control._proof_1 S qi1 K G qi2 qi3 g) _ q40 :); have q42 := (@Transfer.Prog.models_push q26.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G))
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) B) (control g) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q19.run
        (q23.run (q26.run i))))))⟩, q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run i))))))⟩, q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run i))))))⟩, q5 (q10.run (q13.run (q19.run (q23.run (q26.run i)))))⟩, q11 (q13.run
        (q19.run (q23.run (q26.run i))))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single (q20 (q23.run (q26.run i)) i_1) 1) q38 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ (B * control g) _ (fun i => q11 (q13.run (q19.run (q23.run (q26.run i)))) * Matrix.diagonal fun i_1 => MonoidAlgebra.single (q20 (q23.run (q26.run i)) i_1) 1) q32 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q42) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q24 (q26.run i)) q43 (@Rep.reidx _ S _ i q24 q25 q26) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q27 q44 q28 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q32 (@Transfer.tr_std q26.stage Type G) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S
        (fixed G)) _ g _ (fun i => q20 (q23.run (q26.run i))) q52 (Rep.reidx (@Rep.reidx _ _ _ g q20 q21 q23) q26) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q27 q53 q28 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed G) g j) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ (ieval g j) _ (fun i => q20 (q23.run (q26.run i)) (q27 i))
        (@Transfer.Prog.models_empty q26.stage) q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ B _ (fun i => q11 (q13.run (q19.run (q23.run (q26.run i))))) q32 q37 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q24 (q26.run i)) q58 (Rep.reidx q25 q26) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q27 q59 q28 :); have q70 := (fun
        (q29 : ShelfModel.Sample → G) (q30 : Rep q26.stage h q29) => have q46 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q29 q45 q30 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi2
        (B * control g) i j h) _ q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q29 (@Transfer.Prog.models_empty q26.stage) q30 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _
        ((ieval g j)⁻¹) _ (fun i => (q20 (q23.run (q26.run i)) (q27 i))⁻¹) q50 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q48 _ (fun i => q29 i * (q20 (q23.run
        (q26.run i)) (q27 i))⁻¹) q60 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q57) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi2 B i j q48) _ q61 :); have q63 := (Transfer.tr_eq _ _ (coeff
        (B * control g) i j h) (coeff B i j q48) _ _ q47 q62 :); have q68 : (∀ (q64 : ShelfModel.Sample), Eq (α := K) (DFunLike.coe (β := fun (x : G) => K) (HMul.hMul (α := Matrix (q2 (q4.run (q10.run (q13.run (q19.run (q23.run
                                                                   (q26.run q64))))))) (q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run q64))))))) (MonoidAlgebra K G)) (β := Matrix (q2 (q4.run (q10.run (q13.run (q19.run (q23.run
                                                                   (q26.run q64))))))) (q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run q64))))))) (MonoidAlgebra K G)) (q11 (q13.run (q19.run (q23.run (q26.run q64)))))
                                                                   (Matrix.diagonal fun (i : q2 (q4.run (q10.run (q13.run (q19.run (q23.run (q26.run q64))))))) => MonoidAlgebra.single (q20 (q23.run (q26.run q64)) i) (OfNat.ofNat
                                                                   (nat_lit 1))) (q24 (q26.run q64)) (q27 q64)).coeff (q29 q64) : K) (DFunLike.coe (β := fun (x : G) => K) (q11 (q13.run (q19.run (q23.run (q26.run q64)))) (q24 (q26.run q64))
                                                                   (q27 q64)).coeff (q29 q64 * (q20 (q23.run (q26.run q64)) (q27 q64))⁻¹) : K)) := (fun (q64 : ShelfModel.Sample) => let q65 := (q19.run (q23.run (q26.run q64)) :);
        let q66 := (q10.run (q13.run q65) :); (@q0 (q2 (q4.run q66)) (q5 q66) (q11 (q13.run q65)) (q14 q65) (q20 (q23.run (q26.run q64))) (q24 (q26.run q64)) (q27 q64) (q29 q64) :) :); (Transfer.doneBase q26.stage _
        (Transfer.finish _ _ q63 q68) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type G) q70 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ _ _ S _ q22 q23) q72 :) :);
        (Transfer.discharge _ _ _ _ _ q22 q74 :) :); (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q18 q75 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx q3 q4) q10))) q77 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q9 q79 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
      exact Transfer.doneClose _ _ q84); rename_i qi1 _ _; clear S qi1 g coeff_mul_control B i j h; intro S capture B capture g i j h)
  rw [Matrix.mul_diagonal, MonoidAlgebra.coeff_mul_single_apply, mul_one]

lemma control_mul (g' : S ⟶ᵢ fixed G) :
    control g * control g' = (control (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → G)) × ((delta% (delta% ρ.1).2) → G)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → G) (fun ρ i =>
      (delta% (delta% ρ.1).2) i * (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → G)) (fun ρ => (delta% (delta% ρ.1).2) → G) (Arr S (fixed G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      (delta% ρ.2) → G) (Arr S (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g) g') (Arr S (fixed G)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q10 := Arr S (fixed G)
                                           have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q4
                                             (@Transfer.tr_std q1 Type G) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q24 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → G)
                                             (q9 : Rep q7.stage g q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                             (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q11 (@Transfer.tr_std q7.stage Type G) :);
                                             have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q23 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i)) → G)
                                             (q16 : Rep q14.stage g' q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
                                             (Rep.reidx (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q10 _ g _ (fun i => q8 (q14.run i)) q17 (Rep.reidx q9 q14) :);
                                             have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) q10 _ g' _ q15 q18 q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i =>
                                             G) q17 (@Transfer.tr_std q14.stage Type G) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q14.stage
                                             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) × (ρ.1.2 → G)) (fun ρ => ρ.1.1.2 → G) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ =>
                                             ρ.1.2 → G) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g) g') q10
                                             (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run i))⟩, q8 (q14.run i)⟩, q15 i⟩) q19 q21 :); (Transfer.doneBase q14.stage _ q22 :) :); (Transfer.discharge _ _ q10 _ _ q13 q23 :) :);
                                             (Transfer.discharge _ _ q10 _ _ q6 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
                                           exact Transfer.doneClose _ _ q27))) : Op S K G) := by
  (suffices q0 : ∀ {x9 : Type}, ∀ (capture : Fintype x9), ∀ (x11 : DecidableEq x9), ∀ (x12 : x9 → G), ∀ (x13 : x9 → G), @Eq (Matrix x9 x9 (MonoidAlgebra K G)) (@HMul.hMul (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix x9 x9 (MonoidAlgebra K G))
     (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x9 x9 x9 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
     (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (Matrix.diagonal fun i => MonoidAlgebra.single (x12 i) 1) (Matrix.diagonal fun i => MonoidAlgebra.single (x13 i) 1)) (Matrix.diagonal fun i =>
     MonoidAlgebra.single ((fun i => x12 i * x13 i) i) 1) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      let q16 := Arr S (fixed G)
      have q23 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi1 (control g) (control g')
      let q35 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) g) g'
      have q61 := fun (q36 : ShelfModel.Stage) => have q59 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 S q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q37
        (@Transfer.Prog.models_empty q36) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q39 (@Transfer.tr_std q36 Type G) :); have q41 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q58 := (fun (q42 : Reidx q36) (q43 : (i : ShelfModel.Sample) → q37 (q42.run i) → G) (q44 : Rep q42.stage g q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q37 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q38 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i =>
        G) q45 (@Transfer.tr_std q42.stage Type G) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q57 := (fun (q48 : Reidx q42.stage) (q49 : (i : ShelfModel.Sample) → q37 (q42.run (q48.run i)) → G)
        (q50 : Rep q48.stage g' q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q37 (q42.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx
        (Rep.reidx q38 q42) q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q16 _ g _ (fun i => q43 (q48.run i)) q51 (Rep.reidx q44 q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → G) q16 _ g' _ q49 q52 q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q51 (@Transfer.tr_std q48.stage Type G) :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (@Transfer.Prog.fits q48.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) × (ρ.1.2 → G)) (fun ρ => ρ.1.1.2 → G) (fun ρ i =>
        ρ.1.2 i * ρ.2 i) q35 q16 (fun i => ⟨⟨⟨PUnit.unit, q37 (q42.run (q48.run i))⟩, q43 (q48.run i)⟩, q49 i⟩) q53 q55 :); (Transfer.doneBase q48.stage _ q56 :) :); (Transfer.discharge _ _ q16 _ _ q47 q57 :) :);
        (Transfer.discharge _ _ q16 _ _ q41 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q59 :)
      have q62 := Transfer.doneClose _ _ q61
      let q63 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) × (ρ.1.2 → G)) (fun ρ => ρ.1.1.2 → G) (fun ρ i => ρ.1.2 i * ρ.2 i) q35 q16 q62
      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q75 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q73 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7.stage Type G) :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q72 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run i))) → G) (q15 : Rep q13.stage g q14) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q17 (@Transfer.tr_std q13.stage Type G) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
        have q71 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q13.run (q20.run i)))) → G) (q22 : Rep q20.stage g' q21) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q7) q13) q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q20.run i))))) q25 q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q13.run (q20.run i))))) q26 q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q5 (q7.run (q13.run
        (q20.run i)))) q27 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q5 q6 q7) q13) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q8 (q13.run
        (q20.run i))) q25 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q13) q20) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) q16 _ g _ (fun i => q14 (q20.run i)) q29 (Rep.reidx q15 q20) :);
        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@control._proof_1 S qi1 K G qi2 qi3 g) _ q30 :); have q32 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (control g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run
        (q20.run i))))⟩, q5 (q7.run (q13.run (q20.run i)))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single (q14 (q20.run i) i_1) 1) q28 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@control._proof_1 S qi1 K G qi2 qi3 g') _ (@Transfer.Prog.models_push _ _ _ q16 _ g' _ q21 q29 q22) :); have q34 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G))
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (control g)) (control g') (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run
        (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q2 (q4.run (q7.run (q13.run (q20.run i))))⟩, q5 (q7.run (q13.run (q20.run i)))⟩, Matrix.diagonal fun i_1 => MonoidAlgebra.single (q14 (q20.run i) i_1) 1⟩) (fun i =>
        Matrix.diagonal fun i_1 => MonoidAlgebra.single (q21 i i_1) 1) q32 q33 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) q16 _ q63 _ (fun i i_1 => q14 (q20.run i) i_1 * q21 i i_1) q29
        (@Transfer.Prog.rep_read _ _ _ _ q35 q16 q62 _ (@Transfer.Prog.models_push _ _ _ q16 _ g' _ q21 (@Transfer.Prog.models_push _ _ _ q16 _ g _ _ q25 (Rep.reidx q15 q20)) q22)) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@control._proof_1 S qi1 K G qi2 qi3 q63) _ q64 :); have q66 := (Transfer.tr_eq (opObj S K G) _ (control g * control g') (control q63) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q34) q65 :); have q69 := (fun
        (q67 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q13.run (q20.run q67))))) (q5 (q7.run (q13.run (q20.run q67)))) (q8 (q13.run (q20.run q67))) (q14 (q20.run q67)) (q21 q67) :); (Transfer.doneBase q20.stage _
        (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ q16 _ _ q19 q71 :) :); (Transfer.discharge _ _ q16 _ _ q12 q72 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q4))) q73 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :)
      exact Transfer.doneClose _ _ q79); rename_i qi1 _ _; clear S qi1 g control_mul g'; intro S capture capture g g')
  simp [Matrix.diagonal_mul_diagonal, MonoidAlgebra.single_mul_single]

lemma control_const (g : G) :
    (control (Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → G) (fun ρ x => g) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (Arr S (fixed G)) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q4 (@Transfer.tr_std q1 Type G) :);
                    have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (fun ρ x => g) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                    (GermKit.U.standard Type) Transfer.Prog.empty S) (Arr S (fixed G)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q8 :)
                  exact Transfer.doneClose _ _ q10))) : Op S K G) = (gate g : Op S K G) := by
  (suffices q0 : ∀ {S : Type} (capture : DecidableEq S), Eq (α := Matrix S S (MonoidAlgebra K G)) (Matrix.diagonal fun (i : S) => MonoidAlgebra.single ((fun (x : S) => g) i) (OfNat.ofNat (nat_lit 1))) (Matrix.diagonal fun (x : S) =>
     MonoidAlgebra.single g (OfNat.ofNat (nat_lit 1))) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q16 := fun (q7 : ShelfModel.Stage) => have q14 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 S q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7 Type G) :); have q12 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (fun ρ x => g) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (Arr S
        (fixed G)) (fun i => ⟨PUnit.unit, q8 i⟩) q10 q12 :); (Transfer.doneBase q7 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q14 :)
      have q17 := Transfer.doneClose _ _ q16
      let q18 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (fun ρ x => g) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (Arr S (fixed G)) q17
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q19 q6 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G)
        (Arr S (fixed G)) _ q18 _ (fun i x => g) q20 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q19) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@control._proof_1 S qi1 K G qi2 qi3 q18) _ q21 :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 S K G qi2 qi3 qi1 g) _ q20 :); have q24 := (Transfer.tr_eq _ _ (control q18) (gate g) _ _ q22 q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q4.run q25))
        (q5 q25) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2
        (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
      exact Transfer.doneClose _ _ q32); rename_i qi1 _ _; clear S qi1 control_const; intro S capture); rfl

lemma control_mask_commute (p : IPred S) :
    Commute (control g) (mask p : Op S K G) := by
  apply Op.ext
  intro i j h
  rw [coeff_mask_mul, coeff_mul_mask, coeff_control]
  by_cases e : i = j
  · subst j; rfl
  simp [e]

lemma inflate_control {T : Obj.{0}} [HIdx T] (x : HP T S) :
    inflate x (control g) = (control (icomp g (hpGet x)) : Op T K G) := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Type}, ∀ (x13 : Port x11 x12), ∀ (capture : DecidableEq x12), ∀ (x15 : x12 → G), ∀ (x16 : DecidableEq x11), @Eq (Matrix x11 x11 (MonoidAlgebra K G)) (@Port.infM x11 x12
     (MonoidAlgebra K G) x13 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (Matrix.diagonal fun i => MonoidAlgebra.single (x15 i) 1)) (Matrix.diagonal fun i => MonoidAlgebra.single ((x15 ∘ x13.get) i) 1) from (by
      rename_i qi1 qi2 qi3 qi4
      set_option backward.isDefEq.respectTransparency false in
      have q38 := @control._proof_1 T qi4 K G qi2 qi3 (icomp g (hpGet x))
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 T q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q58 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q57 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q55 := (fun
        (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → DecidableEq (q4 (q9.run (q12.run i)))) (q14 : Rep q12.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q4 (q9.run (q12.run i)))) idxDec q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q9) q12) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q15 (@Transfer.tr_std q12.stage Type G) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
        have q53 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q4 (q9.run (q12.run (q18.run i))) → G) (q20 : Rep q18.stage g q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _
        (fun i => q2 (q9.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q21 :);
        have q52 := (fun (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → DecidableEq (q2 (q9.run (q12.run (q18.run (q23.run i)))))) (q25 : Rep q23.stage (I := DecEqObj T) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q9.run
        (q12.run (q18.run (q23.run i)))))) idxDec q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q18) q23 :); have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q18) q23 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2 (q9.run (q12.run (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run (q12.run (q18.run (q23.run i))))) q28 q26 :); have q30 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q12) q18) q23 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP T S) _ x _ (fun i => q10 (q12.run (q18.run (q23.run i)))) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q4 (q9.run (q12.run (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q13 (q18.run
        (q23.run i))) q32 (Rep.reidx (Rep.reidx q14 q18) q23) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) (Arr S (fixed G)) _ g _ (fun i => q19 (q23.run i)) q33 (Rep.reidx q20 q23) :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@control._proof_1 S qi1 K G qi2 qi3 g) _ q34 :); have q36 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP T S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) S) x) (control g) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q18.run (q23.run i))))⟩, q4 (q9.run (q12.run
        (q18.run (q23.run i))))⟩, q10 (q12.run (q18.run (q23.run i)))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single (q19 (q23.run i) i_1) 1) q31 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@inflate._proof_1 T S K G qi2 x (control g)) _ q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 T S x) _ q31 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _
        (fun i => G) q29 (@Transfer.tr_std q23.stage Type G) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed G)) _ g _ (fun i => q19 (q23.run i)) q40 (Rep.reidx q20 q23) :);
        have q42 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr T S) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed G)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) S) (fixed G)) g) (hpGet x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run
        (q12.run (q18.run (q23.run i))))⟩, q4 (q9.run (q12.run (q18.run (q23.run i))))⟩, G⟩, q19 (q23.run i)⟩) (fun i => (q10 (q12.run (q18.run (q23.run i)))).get) q41 q39 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
        (@icomp._proof_1 T S (fixed G) g (hpGet x)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj T) _ idxDec _ q24 q28 q25 :); have q45 := (@Transfer.Prog.models_push q23.stage
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → G) (Arr T (fixed G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj T) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty T) idxDec) (icomp g (hpGet x)) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q18.run (q23.run i))))⟩, q24 i⟩) (fun i => q19 (q23.run i) ∘ (q10 (q12.run (q18.run
        (q23.run i)))).get) q44 q43 :); have q46 := (Transfer.tr_eq _ _ (inflate x (control g)) (control (icomp g (hpGet x))) _ _ q37 (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q45) :);
        have q50 : (∀ (q47 : ShelfModel.Sample), Eq (α := Matrix (q2 (q9.run (q12.run (q18.run (q23.run q47))))) (q2 (q9.run (q12.run (q18.run (q23.run q47))))) (MonoidAlgebra K G)) (Port.infM (q10 (q12.run (q18.run (q23.run q47))))
          (Matrix.diagonal fun (i : q4 (q9.run (q12.run (q18.run (q23.run q47))))) => MonoidAlgebra.single (q19 (q23.run q47) i) (OfNat.ofNat (nat_lit 1)))) (Matrix.diagonal fun (i : q2 (q9.run (q12.run (q18.run (q23.run q47))))) =>
          MonoidAlgebra.single ((q19 (q23.run q47) ∘ Port.get (q10 (q12.run (q18.run (q23.run q47))))) i) (OfNat.ofNat (nat_lit 1)))) := (fun (q47 : ShelfModel.Sample) => let q48 := (q12.run (q18.run (q23.run q47)) :); (@q0 (q2
        (q9.run q48)) (q4 (q9.run q48)) (q10 q48) (q13 (q18.run (q23.run q47))) (q19 (q23.run q47)) (q24 q47) :) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q46 q50) :) :); (Transfer.discharge _ _ (DecEqObj T) _ _ q22 q52 :) :);
        (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q17 q53 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ S q4 q5 q9))) q55 :) :); (Transfer.discharge _ _ (HP T S) _ _ q8 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); rename_i qi1 _ _ qi4; clear S qi1 g inflate_control T qi4 x; intro T S x capture g capture)
  exact x.vary_diagonal _

lemma control_mul_inv :
    control g * (control (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → G)) (fun ρ => (delta% (delta% ρ.1).2) → G) (fun ρ i => ((delta% ρ.2) i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → G)
      (Arr S (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g) (Arr S (fixed G)) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q4 (@Transfer.tr_std q1 Type G) :);
                                have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → G) (q9 : Rep q7.stage g q8) =>
                                have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7.stage Type G) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) (Arr S (fixed G)) _ g _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G))
                                (fun ρ => ρ.1.2 → G) (fun ρ i => (ρ.2 i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (Arr S (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                (GermKit.U.standard Type) Transfer.Prog.empty S) g) (Arr S (fixed G)) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (Arr S
                                (fixed G)) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                              exact Transfer.doneClose _ _ q19))) : Op S K G) = (1 : Op S K G) := by
  rw [control_mul, ← gate_one, ← control_const]
  congr 1
  (suffices q0 : ∀ {S : Type} (g : S → G), (fun i => g i * (fun i => (g i)⁻¹) i) = fun x => 1 from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Arr S (fixed G)
      let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g
      have q44 := fun (q27 : ShelfModel.Stage) => have q42 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q27 S q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q28
        (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q30 (@Transfer.tr_std q27 Type G) :); have q32 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q41 := (fun (q33 : Reidx q27) (q34 : (i : ShelfModel.Sample) → q28 (q33.run i) → G) (q35 : Rep q33.stage g q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q28 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q29 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i =>
        G) q36 (@Transfer.tr_std q33.stage Type G) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q10 _ g _ q34 q36 q35 :);
        have q40 := (@Transfer.Prog.fits q33.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) (fun ρ i => (ρ.2 i)⁻¹) q26 q10 (fun i => ⟨⟨PUnit.unit, q28 (q33.run i)⟩, q34 i⟩) q39 q38 :);
        (Transfer.doneBase q33.stage _ q40 :) :); (Transfer.discharge _ _ q10 _ _ q32 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q42 :)
      have q45 := Transfer.doneClose _ _ q44
      let q46 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) (fun ρ i => (ρ.2 i)⁻¹) q26 q10 q45
      have q57 := fun (q11 : ShelfModel.Stage) => have q55 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q12
        (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q14 (@Transfer.tr_std q11 Type G) :); have q16 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q54 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → q12 (q17.run i) → G) (q19 : Rep q17.stage g q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i =>
        G) q20 (@Transfer.tr_std q17.stage Type G) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q53 := (fun (q23 : Reidx q17.stage) (q24 : (i : ShelfModel.Sample) → q12 (q17.run (q23.run i)) → G)
        (q25 : Rep q23.stage q46 q24) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q12 (q17.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
        (Rep.reidx q13 q17) q23) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q10 _ g _ (fun i => q18 (q23.run i)) q47 (Rep.reidx q19 q23) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → G) q10 _ q46 _ q24 q48 q25 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q47 (@Transfer.tr_std q23.stage Type G) :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) × (ρ.1.2 → G)) (fun ρ => ρ.1.1.2 → G) (fun ρ i =>
        ρ.1.2 i * ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) q10 q26 q46) q10 (fun i => ⟨⟨⟨PUnit.unit, q12 (q17.run (q23.run i))⟩, q18 (q23.run i)⟩, q24 i⟩) q49 q51 :);
        (Transfer.doneBase q23.stage _ q52 :) :); (Transfer.discharge _ _ q10 _ _ q22 q53 :) :); (Transfer.discharge _ _ q10 _ _ q16 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q55 :)
      have q72 := fun (q63 : ShelfModel.Stage) => have q70 := (fun (q64 : ShelfModel.Sample → Type) (q65 : Rep q63 S q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q64
        (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q66 (@Transfer.tr_std q63 Type G) :); have q68 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q69 := (@Transfer.Prog.fits q63 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (fun ρ x => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q10
        (fun i => ⟨PUnit.unit, q64 i⟩) q66 q68 :); (Transfer.doneBase q63 _ q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 1) Type) q70 :)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q4 (@Transfer.tr_std q1 Type G) :); have q6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q77 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → G) (q9 : Rep q7.stage g q8) => have q58 := (Transfer.Prog.rep_read _ _ _ _ _ q45 _
        (@Transfer.Prog.models_push _ _ _ q10 _ g _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q7)) q9) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q10 _ g _ q8 q59 q9 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) q10 _ q46 _ (fun i i_1 => (q8 i i_1)⁻¹) q60 q58 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q61 :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q59 :); have q75 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q7.run q74)) (q8 q74) :); have q76 := (Transfer.finish _ _
        (Transfer.tr_eq _ _ _ _ _ _ q62 q73) q75 :); (Transfer.doneBase q7.stage _ q76 :) :); (Transfer.discharge _ _ q10 _ _ q6 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
      exact Transfer.doneClose _ _ q80); rename_i qc1 _ _; clear S qc1 g control_mul_inv; intro S g); simp

lemma control_inv_mul :
    (control (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → G)) (fun ρ => (delta% (delta% ρ.1).2) → G) (fun ρ i => ((delta% ρ.2) i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → G) (Arr S
      (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g) (Arr S (fixed G)) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q4 (@Transfer.tr_std q1 Type G) :);
                    have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → G) (q9 : Rep q7.stage g q8) =>
                    have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                    (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7.stage Type G) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                    have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) (Arr S (fixed G)) _ g _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) (fun ρ i =>
                    (ρ.2 i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (Arr S (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g) (Arr S (fixed G)) (fun i =>
                    ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q6 q15 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                  exact Transfer.doneClose _ _ q19))) : Op S K G) * control g = (1 : Op S K G) := by
  rw [control_mul, ← gate_one, ← control_const]
  congr 1
  (suffices q0 : ∀ {S : Type} (g : S → G), (fun i => (fun i => (g i)⁻¹) i * g i) = fun x => 1 from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Arr S (fixed G)
      let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g
      have q38 := fun (q21 : ShelfModel.Stage) => have q36 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q21 S q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q24 (@Transfer.tr_std q21 Type G) :); have q26 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q35 := (fun (q27 : Reidx q21) (q28 : (i : ShelfModel.Sample) → q22 (q27.run i) → G) (q29 : Rep q27.stage g q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q22 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q23 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i =>
        G) q30 (@Transfer.tr_std q27.stage Type G) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q10 _ g _ q28 q30 q29 :);
        have q34 := (@Transfer.Prog.fits q27.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) (fun ρ i => (ρ.2 i)⁻¹) q20 q10 (fun i => ⟨⟨PUnit.unit, q22 (q27.run i)⟩, q28 i⟩) q33 q32 :);
        (Transfer.doneBase q27.stage _ q34 :) :); (Transfer.discharge _ _ q10 _ _ q26 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q36 :)
      have q39 := Transfer.doneClose _ _ q38
      let q40 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) (fun ρ i => (ρ.2 i)⁻¹) q20 q10 q39
      have q57 := fun (q11 : ShelfModel.Stage) => have q55 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q12
        (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q14 (@Transfer.tr_std q11 Type G) :); have q16 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q54 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → q12 (q17.run i) → G) (q19 : Rep q17.stage q40 q18) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i =>
        G) q41 (@Transfer.tr_std q17.stage Type G) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q53 := (fun (q44 : Reidx q17.stage) (q45 : (i : ShelfModel.Sample) → q12 (q17.run (q44.run i)) → G)
        (q46 : Rep q44.stage g q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q12 (q17.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx
        (Rep.reidx q13 q17) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q10 _ q40 _ (fun i => q18 (q44.run i)) q47 (Rep.reidx q19 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → G) q10 _ g _ q45 q48 q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q47 (@Transfer.tr_std q44.stage Type G) :); have q51 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (@Transfer.Prog.fits q44.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) × (ρ.1.2 → G)) (fun ρ => ρ.1.1.2 → G) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) q40) g) q10 (fun i => ⟨⟨⟨PUnit.unit, q12 (q17.run (q44.run i))⟩, q18 (q44.run i)⟩, q45 i⟩) q49 q51 :); (Transfer.doneBase q44.stage _ q52 :) :);
        (Transfer.discharge _ _ q10 _ _ q43 q53 :) :); (Transfer.discharge _ _ q10 _ _ q16 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q55 :)
      have q71 := fun (q62 : ShelfModel.Stage) => have q69 := (fun (q63 : ShelfModel.Sample → Type) (q64 : Rep q62 S q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q63
        (@Transfer.Prog.models_empty q62) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q65 (@Transfer.tr_std q62 Type G) :); have q67 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q68 := (@Transfer.Prog.fits q62 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (fun ρ x => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q10
        (fun i => ⟨PUnit.unit, q63 i⟩) q65 q67 :); (Transfer.doneBase q62 _ q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q69 :)
      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q4 (@Transfer.tr_std q1 Type G) :); have q6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q76 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → G) (q9 : Rep q7.stage g q8) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) q10 _ q40 _ (fun i i_1 => (q8 i i_1)⁻¹) q58
        (@Transfer.Prog.rep_read _ _ _ _ q20 q10 q39 _ (@Transfer.Prog.models_push _ _ _ q10 _ g _ q8 q58 q9)) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) q10 _ g _ q8 q59 q9 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q60 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q58 :); have q74 := (fun (q73 : ShelfModel.Sample) => @q0 (q2
        (q7.run q73)) (q8 q73) :); have q75 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q61 q72) q74 :); (Transfer.doneBase q7.stage _ q75 :) :); (Transfer.discharge _ _ q10 _ _ q6 q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :)
      exact Transfer.doneClose _ _ q79); rename_i qc1 _ _; clear S qc1 g control_inv_mul; intro S g); simp

lemma unit_control : IsUnit (control g : Op S K G) :=
  isUnit_iff_exists.mpr ⟨_, control_mul_inv _, control_inv_mul _⟩

lemma inverse_control : Ring.inverse (control g : Op S K G) =
    (control (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → G)) (fun ρ => (delta% (delta% ρ.1).2) → G) (fun ρ i => ((delta% ρ.2) i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → G) (Arr S
      (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g) (Arr S (fixed G)) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q4 (@Transfer.tr_std q1 Type G) :);
                    have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → G) (q9 : Rep q7.stage g q8) =>
                    have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                    (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q10 (@Transfer.tr_std q7.stage Type G) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                    have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → G) (Arr S (fixed G)) _ g _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → G)) (fun ρ => ρ.1.2 → G) (fun ρ i =>
                    (ρ.2 i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → G) (Arr S (fixed G)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) g) (Arr S (fixed G)) (fun i =>
                    ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q6 q15 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                  exact Transfer.doneClose _ _ q19))) : Op S K G) :=
  Ring.inverse_unit (⟨control g, _, control_mul_inv _, control_inv_mul _⟩ : (Op S K G)ˣ)

end OAI.NumberTheory.ShaFiniteness.Op
