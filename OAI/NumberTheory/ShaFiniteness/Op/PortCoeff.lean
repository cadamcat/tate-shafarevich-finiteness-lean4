-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Op.Port

/-!
# Coefficients and inverses on spectator factors
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas Classical

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {S A B : Obj.{0}} {K G : Type} [Field K]

lemma coeff_inflate (x : HP S A) (M : Op A K G) (i j : S) (g : Hy G) :
    (inflate x M).coeff i j g =
      if hpPut x i (x j) = j then M.coeff (x i) (x j) g else 0 := by
  split_ifs with h <;> (first
                        | (suffices q0 : ∀ {S A : Type} (x : Port S A) (i j : S), x.put i (x.get j) = j → ∀ (M : Matrix A A (MonoidAlgebra K G)) (g : G), DFunLike.coe (Port.infM x M i j).coeff g = DFunLike.coe (M (x.get i) (x.get j)).coeff g from (by
                              rename_i qi1
                              set_option backward.isDefEq.respectTransparency false in
                              let q18 := ieval (hpGet x) j
                              have q51 := @coeff._proof_1 A K G qi1 M (ieval (hpGet x) i) q18 g
                              have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q73 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ A _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q72 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2
                                (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q70 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i))) (q14 : Rep q12.stage i q13) => have q68 := (fun
                                (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run (q15.run i)))) (q17 : Rep q15.stage j q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q15) :);
                                have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q12.run (q15.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q15) :);
                                have q21 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q12.run (q15.run i))) q20 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q12) q15) :);
                                have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q13 (q15.run i)) q21 (Rep.reidx q14 q15) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S A x) _ q21 :);
                                have q24 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (hpGet x) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q15.run i)))⟩, q4 (q9.run (q12.run (q15.run i)))⟩)
                                (fun i => (q10 (q12.run (q15.run i))).get) q20 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q16 q24 q17 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A
                                (hpGet x) j) _ q25 :); have q27 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push
                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) S (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push
                                ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) i) q18 (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                                (q9.run (q12.run (q15.run i)))⟩, q4 (q9.run (q12.run (q15.run i)))⟩, q10 (q12.run (q15.run i))⟩, q13 (q15.run i)⟩) (fun i => (q10 (q12.run (q15.run i))).get (q16 i)) q22 q26 :);
                                have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpPut._proof_1 S A x i q18) _ q27 :); have q66 := (fun (q29 : Reidx q15.stage) (q30 : ∀ (i : ShelfModel.Sample), (q10 (q12.run (q15.run (q29.run i)))).put (q13
                                (q15.run (q29.run i))) ((q10 (q12.run (q15.run (q29.run i)))).get (q16 (q29.run i))) = q16 (q29.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q15) q29 :);
                                have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q12.run (q15.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q31 :);
                                have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q12.run (q15.run (q29.run i))))) q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q65 := (fun (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → Matrix (q4 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))) (q4 (q9.run (q12.run
                                (q15.run (q29.run (q35.run i)))))) (MonoidAlgebra K G)) (q37 : Rep q35.stage M q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q12.run
                                (q15.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q15) q29) q35) :);
                                have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))) q40 (Rep.reidx q31 q35) :); have q42 := (Rep.reidx
                                (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q12) q15) q29) q35 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q12.run (q15.run
                                (q29.run (q35.run i))))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj A K G) _ M _ q36 q43 q37 :);
                                have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@inflate._proof_1 S A K G qi1 x M) _ q44 :); have q46 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
                                (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (inflate x M) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q15.run (q29.run
                                (q35.run i)))))⟩) (fun i => Port.infM (q10 (q12.run (q15.run (q29.run (q35.run i))))) (q36 i)) q40 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q13 (q15.run (q29.run
                                (q35.run i)))) q46 (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i _ (Rep.reidx q14 q15) q29) q35) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q16 (q29.run (q35.run i))) q47
                                (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j q16 q17 q29) q35) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A (hpGet x) i) _ (@Transfer.Prog.models_push _ _ _ S _ i _ _
                                (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q41 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hpGet._proof_1 S A x) _ q43)) (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i _ (Rep.reidx q14 q15) q29) q35)) :);
                                have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage)
                                (Rep.reidx q31 q35) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj A K G) _ M _ q36 q53 q37 :); have q55 := (@Transfer.Prog.models_push q35.stage
                                ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ρ.1.2) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj A K G)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) M) (ieval (hpGet x) i) (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))⟩, q36 i⟩)
                                (fun i => (q10 (q12.run (q15.run (q29.run (q35.run i))))).get (q13 (q15.run (q29.run (q35.run i))))) q54 q52 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A (hpGet x) j) _
                                (@Transfer.Prog.models_push _ _ _ S _ j _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q41 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hpGet._proof_1 S A x) _ q43)) (@Rep.reidx _ S _ j _
                                (@Rep.reidx _ S _ j q16 q17 q29) q35)) :); have q57 := (@Transfer.Prog.models_push q35.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ρ.1.2) (fun ρ => ρ.1.1.2) A
                                (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ρ.1.2) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
                                (opObj A K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) M) (ieval (hpGet x) i)) q18 (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q12.run (q15.run (q29.run
                                (q35.run i)))))⟩, q36 i⟩, (q10 (q12.run (q15.run (q29.run (q35.run i))))).get (q13 (q15.run (q29.run (q35.run i))))⟩) (fun i => (q10 (q12.run (q15.run (q29.run (q35.run i))))).get (q16 (q29.run
                                (q35.run i)))) q55 q56 :); have q63 := (fun (q38 : ShelfModel.Sample → G) (q39 : Rep q35.stage g q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q38 q48 q39 :);
                                have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (inflate x M) i j g) _ q49 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q38 q57 q39 :);
                                have q59 := (Transfer.tr_eq _ _ (coeff (inflate x M) i j g) (coeff M (ieval (hpGet x) i) q18 g) _ _ q50 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q58) :); have q61 := (fun (q60 : ShelfModel.Sample) => q0 _ _ _
                                (q30 (q35.run q60)) (q36 q60) (q38 q60) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q59 q61) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage Type G) q63 :) :);
                                (Transfer.discharge _ _ (opObj A K G) _ _ q34 q65 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_eq _ _ (hpPut x i q18) _ _ _ q28 q17) q66 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                (Rep.reidx q3 q9) q12) q68 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q70 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                (Type 1) Type) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :)
                              exact Transfer.doneClose _ _ q77); clear S A coeff_inflate x M i j g h; intro S A x i j h M g)
                        | (suffices q0 : ∀ {S A : Type} (x : Port S A) (i j : S), ¬x.put i (x.get j) = j → ∀ (M : Matrix A A (MonoidAlgebra K G)) (g : G), DFunLike.coe (Port.infM x M i j).coeff g = 0 from (by
                              rename_i qi1
                              set_option backward.isDefEq.respectTransparency false in
                              have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q65 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ A _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q64 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2
                                (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q62 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i))) (q14 : Rep q12.stage i q13) => have q60 := (fun
                                (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run (q15.run i)))) (q17 : Rep q15.stage j q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q15) :);
                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q12.run (q15.run i)))) q18 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q15) :);
                                have q20 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q12.run (q15.run i))) q19 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q12) q15) :);
                                have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q13 (q15.run i)) q20 (Rep.reidx q14 q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S A x) _ q20 :);
                                have q23 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (hpGet x) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q15.run i)))⟩, q4 (q9.run (q12.run (q15.run i)))⟩)
                                (fun i => (q10 (q12.run (q15.run i))).get) q19 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A
                                (hpGet x) j) _ q24 :); have q26 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push
                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) S (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push
                                ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) i) (ieval (hpGet x) j) (fun i =>
                                ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q15.run i)))⟩, q4 (q9.run (q12.run (q15.run i)))⟩, q10 (q12.run (q15.run i))⟩, q13 (q15.run i)⟩) (fun i => (q10 (q12.run (q15.run i))).get (q16 i)) q21 q25 :);
                                have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpPut._proof_1 S A x i (ieval (hpGet x) j)) _ q26 :); have q28 := (Transfer.tr_eq _ _ (hpPut x i (ieval (hpGet x) j)) _ _ _ q27 q17 :); have q58 := (fun
                                (q29 : Reidx q15.stage) (q30 : ∀ (i : ShelfModel.Sample), ¬(q10 (q12.run (q15.run (q29.run i)))).put (q13 (q15.run (q29.run i))) ((q10 (q12.run (q15.run (q29.run i)))).get (q16 (q29.run i))) = q16
                                (q29.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q15) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run
                                (q12.run (q15.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q12.run
                                (q15.run (q29.run i))))) q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q57 := (fun (q35 : Reidx q29.stage)
                                (q36 : (i : ShelfModel.Sample) → Matrix (q4 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))) (q4 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))) (MonoidAlgebra K G)) (q37 : Rep q35.stage M q36) =>
                                have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage)
                                (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q15) q29) q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
                                q4 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))) q40 (Rep.reidx q31 q35) :); have q42 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q12) q15) q29) q35 :);
                                have q43 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q12.run (q15.run (q29.run (q35.run i))))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj A K G) _ M _ q36 q43 q37 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@inflate._proof_1 S A K G qi1 x M) _ q44 :);
                                have q46 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                (GermKit.U.standard Type) Transfer.Prog.empty S) (inflate x M) (fun i => ⟨PUnit.unit, q2 (q9.run (q12.run (q15.run (q29.run (q35.run i)))))⟩) (fun i => Port.infM (q10 (q12.run (q15.run (q29.run
                                (q35.run i))))) (q36 i)) q40 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q13 (q15.run (q29.run (q35.run i)))) q46 (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i _
                                (Rep.reidx q14 q15) q29) q35) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q16 (q29.run (q35.run i))) q47 (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j q16 q17 q29) q35) :);
                                have q55 := (fun (q38 : ShelfModel.Sample → G) (q39 : Rep q35.stage g q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q38 q48 q39 :);
                                have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (inflate x M) i j g) _ q49 :); have q51 := (Transfer.tr_eq _ _ (coeff (inflate x M) i j g) _ _ _ q50
                                (@Transfer.tr_std q35.stage K 0) :); have q53 := (fun (q52 : ShelfModel.Sample) => q0 _ _ _ (q30 (q35.run q52)) (q36 q52) (q38 q52) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q51 q53) :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage Type G) q55 :) :); (Transfer.discharge _ _ (opObj A K G) _ _ q34 q57 :) :); (Transfer.dischargeProof _ _ _ h _
                                (Transfer.tr_not _ _ q28) q58 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q9) q12) q60 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q62 :) :); (Transfer.discharge _ _
                                (HP S A) _ _ q8 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
                              exact Transfer.doneClose _ _ q69); clear S A coeff_inflate x M i j g h; intro S A x i j h M g)) <;> simp [Port.infM, Port.vary, Port.Fiber, h]

variable {x : HP S A} {y : HP S B} {M : Op A K G} {i j : S} {g : Hy G}

lemma coeff_ne_of_inflate (h : (inflate x M).coeff i j g ≠ 0) :
    M.coeff (x i) (x j) g ≠ 0 := by
  rw [coeff_inflate] at h
  split at h
  · exact h
  · exact (h rfl).elim

lemma diag_inflate (ho : hpOrth y x) (h : (inflate x M).coeff i j g ≠ 0) :
    y i = y j := by
  rw [coeff_inflate] at h
  split at h
  next he =>
    (suffices q0 : ∀ {S B A : Type} {y : Port S B} {x : Port S A}, Port.Orth y x → ∀ {i j : S}, x.put i (x.get j) = j → y.get i = y.get j from (by
        set_option backward.isDefEq.respectTransparency false in
        have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q73 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 B q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q4 q8 q5 :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q71 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 A q6) => have q70 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2
          (q11.run i)) (q4 (q11.run i))) (q13 : Rep q11.stage y q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
          (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Port ρ.1.2 ρ.2) _ _ q15 :); have q69 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Port (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i)))) (q19 : Rep q17.stage x q18) =>
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q4 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q11) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ A _ (fun i => q6 (q11.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q7 q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S B) _ y _ (fun i => q12 (q17.run i)) q22
          (@Rep.reidx _ _ _ y q12 q13 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S A) _ x _ q18 q23 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q24 :);
          have q68 := (fun (q26 : Reidx q17.stage) (q27 : ∀ (i : ShelfModel.Sample), Port.Orth (q12 (q17.run (q26.run i))) (q18 (q26.run i))) => have q66 := (fun (q28 : Reidx q26.stage) (q29 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run
          (q26.run (q28.run i))))) (q30 : Rep q28.stage i q29) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q26) q28 :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q17) q26) q28 :);
          have q65 := (fun (q32 : Reidx q28.stage) (q33 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q26.run (q28.run (q32.run i)))))) (q34 : Rep q32.stage j q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run (q26.run (q28.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ S _ q31 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ A _ (fun i => q6 (q11.run (q17.run (q26.run (q28.run (q32.run i)))))) q35 (Rep.reidx q36 q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q18 (q26.run
          (q28.run (q32.run i)))) q37 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q18 q19 q26) q28) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q29 (q32.run i)) q38
          (@Rep.reidx _ S _ i q29 q30 q32) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S A x) _ q38 :); have q41 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (Arr S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (hpGet x) (fun i =>
          ⟨⟨PUnit.unit, q2 (q11.run (q17.run (q26.run (q28.run (q32.run i)))))⟩, q6 (q11.run (q17.run (q26.run (q28.run (q32.run i)))))⟩) (fun i => (q18 (q26.run (q28.run (q32.run i)))).get) q37 q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q33 q41 q34 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A (hpGet x) j) _ q42 :); have q44 := (@Transfer.Prog.models_push q32.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) S (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) i) (ieval (hpGet x) j) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q26.run (q28.run (q32.run i)))))⟩, q6 (q11.run (q17.run (q26.run (q28.run (q32.run i)))))⟩, q18 (q26.run
          (q28.run (q32.run i)))⟩, q29 (q32.run i)⟩) (fun i => (q18 (q26.run (q28.run (q32.run i)))).get (q33 i)) q39 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpPut._proof_1 S A x i (ieval (hpGet x) j)) _ q44 :);
          have q46 := (Transfer.tr_eq _ _ (hpPut x i (ieval (hpGet x) j)) _ _ _ q45 q34 :); have q52 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q12 q13 q17) q26) q28) q32 :); have q64 := (fun
          (q47 : Reidx q32.stage) (q48 : ∀ (i : ShelfModel.Sample), (q18 (q26.run (q28.run (q32.run (q47.run i))))).put (q29 (q32.run (q47.run i))) ((q18 (q26.run (q28.run (q32.run (q47.run i))))).get (q33 (q47.run i))) = q33
          (q47.run i)) => have q49 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (Rep.reidx (Rep.reidx q5 q11) q17) q26) q28) q32) q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run (q26.run (q28.run (q32.run (q47.run i))))))) (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q31 q32) q47) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q4 (q11.run (q17.run (q26.run (q28.run (q32.run (q47.run i))))))) q50 q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
          Port ρ.1.2 ρ.2) (HP S B) _ y _ (fun i => q12 (q17.run (q26.run (q28.run (q32.run (q47.run i)))))) q51 (Rep.reidx q52 q47) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S B y) _ q53 :);
          have q55 := (@Transfer.Prog.models_push q47.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) B) (hpGet y) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q17.run (q26.run (q28.run (q32.run (q47.run i))))))⟩, q4 (q11.run (q17.run (q26.run
          (q28.run (q32.run (q47.run i))))))⟩) (fun i => (q12 (q17.run (q26.run (q28.run (q32.run (q47.run i)))))).get) q51 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q29 (q32.run (q47.run i))) q55
          (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i q29 q30 q32) q47) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S B (hpGet y) i) _ q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S B
          (hpGet y) j) _ (@Transfer.Prog.models_push _ _ _ S _ j _ _ q55 (@Rep.reidx _ S _ j q33 q34 q47)) :); have q59 := (Transfer.tr_eq _ _ (ieval (hpGet y) i) (ieval (hpGet y) j) _ _ q57 q58 :); have q62 := (fun
          (q60 : ShelfModel.Sample) => q0 (q27 (q28.run (q32.run (q47.run q60)))) (q48 q60) :); (Transfer.doneBase q47.stage _ (Transfer.finish _ _ q59 q62) :) :); (Transfer.dischargeProof _ _ _ he _ q46 q64 :) :);
          (Transfer.discharge _ _ _ _ _ q31 q65 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q26) q66 :) :); (Transfer.dischargeProof _ _ _ ho _ q25 q68 :) :); (Transfer.discharge _ _
          (HP S A) _ _ q16 q69 :) :); (Transfer.discharge _ _ (HP S B) _ _ q10 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :)
        exact Transfer.doneClose _ _ q77); clear S A B x y M i j diag_inflate ho he h; intro S B A y x ho i j he)
    exact (ho.other.fiber he).symm
  exact (h rfl).elim

lemma _root_.OAI.NumberTheory.ShaFiniteness.map_inverse {R T : Type*} [MonoidWithZero R] [MonoidWithZero T]
    {F : Type*} [FunLike F R T] [MonoidHomClass F R T] (f : F) {r : R} (h : IsUnit r) :
    f (Ring.inverse r) = Ring.inverse (f r) := by
  apply (h.map f).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one, Ring.mul_inverse_cancel _ (h.map f)]

lemma inflate_inverse [HIdx S] [HIdx A] [Group G] (x : HP S A) (h : IsUnit M) :
    inflate x (Ring.inverse M) = Ring.inverse (inflate x M) := map_inverse (inflateHom x) h

end OAI.NumberTheory.ShaFiniteness.Op
