-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Basic

/-! # Operator algebra -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

@[simp] theorem coeff_zero (i j : S) (g : Hy G) :
    (0 : Op S K G).coeff i j g = 0 := by (suffices q0 : ∀ {x10 : Type}, ∀ (x11 : x10), ∀ (x12 : x10), ∀ (x13 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@OfNat.ofNat (Matrix x10 x10 (MonoidAlgebra K G))
                                            (nat_lit 0) (@Zero.toOfNat0 (Matrix x10 x10 (MonoidAlgebra K G)) (@Matrix.zero x10 x10 (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero (MonoidAlgebra K G)
                                            (@AddMonoid.toAddZeroClass (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid))))) x11 x12)) x13) 0 from (by
                                             rename_i qi1 qi2 qi3
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q13 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
                                             have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                               (q6 : Rep q4.stage i q5) => have q27 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q12 := (Transfer.Prog.models_push _
                                               (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                               have q14 := (Transfer.Prog.rep_read _ _ _ _ _ q13 _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q12 (Rep.reidx (Rep.reidx q3 q4) q7)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ 0 _ (fun i => 0) q12 q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q5 (q7.run i)) q15
                                               (Rep.reidx q6 q7) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q8 q16 q9 :); have q25 := (fun (q10 : ShelfModel.Sample → G) (q11 : Rep q7.stage g q10) =>
                                               have q18 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q10 q17 q11 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 0 i j g) _ q18 :);
                                               have q20 := (Transfer.tr_eq _ _ (coeff 0 i j g) _ _ _ q19 (@Transfer.tr_std q7.stage K 0) :); have q23 := (fun (q21 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q21))) (q5 (q7.run q21))
                                               (q8 q21) (q10 q21) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q20 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type G) q25 :) :);
                                               (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q27 :) :); (Transfer.discharge _ _ _ _ _ q3 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
                                             exact Transfer.doneClose _ _ q32); rename_i qi3; clear S qi3 coeff_zero i j g; intro S i j g); rfl
@[simp] theorem coeff_add (A B : Op S K G) (i j : S) (g : Hy G) :
    (A+B).coeff i j g = A.coeff i j g + B.coeff i j g := by (suffices q0 : ∀ {x12 : Type}, ∀ (x13 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x15 : x12), ∀ (x16 : x12), ∀ (x17 : G), @Eq K
                                                               (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HAdd.hAdd (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12
                                                               (MonoidAlgebra K G)) (@instHAdd (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.add x12 x12 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G)
                                                               (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring
                                                               (MonoidAlgebra K G) _))))))) x13 x14 x15 x16)) x17) (DFunLike.coe (x13 x15 x16).coeff x17 + DFunLike.coe (x14 x15 x16).coeff x17) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 qi3
                                                                let q10 := opObj S K G
                                                                have q25 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd A B
                                                                have q37 := @instAddHy._proof_1 K instDistribOfSemiring.toAdd (coeff A i j g) (coeff B i j g)
                                                                have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q5 :); have q62 := (fun
                                                                  (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) =>
                                                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) q11 (Rep.reidx q3 q7) :);
                                                                  have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q12 :); have q61 := (fun (q14 : Reidx q7.stage)
                                                                  (q15 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q14.run i))) (q2 (q7.run (q14.run i))) (MonoidAlgebra K G)) (q16 : Rep q14.stage B q15) => have q59 := (fun
                                                                  (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q17.run i)))) (q19 : Rep q17.stage i q18) => have q57 := (fun (q20 : Reidx q17.stage)
                                                                  (q21 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q17.run (q20.run i))))) (q22 : Rep q20.stage j q21) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q3 q7) q14) q17) q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run (q17.run
                                                                  (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run
                                                                  (q14.run (q17.run (q20.run i))))) q27 q26 :); have q29 := (Rep.reidx (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q14) q17) q20 :);
                                                                  have q30 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q8 (q14.run (q17.run
                                                                  (q20.run i)))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q15
                                                                  (q17.run (q20.run i))) q30 (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B q15 q16 q17) q20) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                                  (MonoidAlgebra K G)) q10 _ (A + B) _ (fun i => q8 (q14.run (q17.run (q20.run i))) + q15 (q17.run (q20.run i))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q31) :);
                                                                  have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q20.run i)) q32 (Rep.reidx q19 q20) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ρ.1.1.2) S _ j _ q21 q33 q22 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q14.run (q17.run
                                                                  (q20.run i)))) q27 q29 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q20.run i)) q38 (Rep.reidx q19 q20) :);
                                                                  have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q21 q39 q22 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                                  (MonoidAlgebra K G)) q10 _ B _ (fun i => q15 (q17.run (q20.run i))) q27 (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B q15 q16 q17) q20) :);
                                                                  have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q20.run i)) q44 (Rep.reidx q19 q20) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ρ.1.1.2) S _ j _ q21 q45 q22 :); have q55 := (fun (q23 : ShelfModel.Sample → G) (q24 : Rep q20.stage g q23) => have q35 := (Transfer.Prog.models_push _ (fun ρ => G)
                                                                  (fixed G) _ g _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (A + B) i j g) _ q35 :); have q41 := (Transfer.Prog.models_push _
                                                                  (fun ρ => G) (fixed G) _ g _ q23 q40 q24 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q41 :);
                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A i j g) _ (fun i => DFunLike.coe (q8 (q14.run (q17.run (q20.run i))) (q18 (q20.run i))
                                                                  (q21 i)).coeff (q23 i)) (@Transfer.Prog.models_empty q20.stage) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q23 q46 q24 :);
                                                                  have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 B i j g) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _
                                                                  (coeff B i j g) _ (fun i => DFunLike.coe (q15 (q17.run (q20.run i)) (q18 (q20.run i)) (q21 i)).coeff (q23 i)) q43 q48 :); have q50 := (Transfer.tr_eq _ _ (coeff
                                                                  (A + B) i j g) _ _ _ q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q49) :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q7.run (q14.run (q17.run (q20.run q51)))))
                                                                  (q8 (q14.run (q17.run (q20.run q51)))) (q15 (q17.run (q20.run q51))) (q18 (q20.run q51)) (q21 q51) (q23 q51) :); (Transfer.doneBase q20.stage _
                                                                  (Transfer.finish _ _ q50 q53) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage Type G) q55 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q3 q7) q14) q17) q57 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q14) q59 :) :); (Transfer.discharge _ _ q10 _ _ q13 q61 :) :);
                                                                  (Transfer.discharge _ _ q10 _ _ q6 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :)
                                                                exact Transfer.doneClose _ _ q65); rename_i qc0; clear S qc0 coeff_add A B i j g; intro S A B i j g); rfl

@[simp] theorem coeff_neg (A : Op S K G) (i j : S) (g : Hy G) :
    (-A).coeff i j g = -A.coeff i j g := by (suffices q0 : ∀ {x11 : Type}, ∀ (x12 : Matrix x11 x11 (MonoidAlgebra K G)), ∀ (x13 : x11), ∀ (x14 : x11), ∀ (x15 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _
                                               (@Neg.neg (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.neg x11 x11 (MonoidAlgebra K G) (@NegZeroClass.toNeg (MonoidAlgebra K G) (@SubNegZeroMonoid.toNegZeroClass (MonoidAlgebra K G)
                                               (@SubtractionMonoid.toSubNegZeroMonoid (MonoidAlgebra K G) (@SubtractionCommMonoid.toSubtractionMonoid (MonoidAlgebra K G) (@AddCommGroup.toDivisionAddCommMonoid (MonoidAlgebra K G)
                                               (@Ring.toAddCommGroup (MonoidAlgebra K G) _))))))) x12 x13 x14)) x15) (-DFunLike.coe (x12 x13 x14).coeff x15) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 qi3
                                                have q19 := @HMatrix.instNegEl._proof_1 S S (MonoidAlgebra K G) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg A
                                                have q26 := @instNegHy._proof_1 K SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg (coeff A i j g)
                                                have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :);
                                                  have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q5 :); have q44 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i))
                                                  (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q42 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i)))
                                                  (q12 : Rep q10.stage i q11) => have q40 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run i)))) (q15 : Rep q13.stage j q14) =>
                                                  have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                                                  (Rep.reidx (Rep.reidx q3 q7) q10) q13) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q18
                                                  (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13)) (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q10) q13)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                  (MonoidAlgebra K G)) (opObj S K G) _ (-A) _ (fun i => -q8 (q10.run (q13.run i))) q18 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q11 (q13.run i)) q21
                                                  (Rep.reidx q12 q13) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q22 q15 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                  (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q10.run (q13.run i))) q18 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q10) q13) :); have q28 := (Transfer.Prog.models_push _
                                                  (fun ρ => ρ.1.2) S _ i _ (fun i => q11 (q13.run i)) q27 (Rep.reidx q12 q13) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q28 q15 :); have q38 := (fun
                                                  (q16 : ShelfModel.Sample → G) (q17 : Rep q13.stage g q16) => have q24 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q16 q23 q17 :);
                                                  have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (-A) i j g) _ q24 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q16 q29 q17 :);
                                                  have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A i j g) _ (fun i =>
                                                  DFunLike.coe (q8 (q10.run (q13.run i)) (q11 (q13.run i)) (q14 i)).coeff (q16 i)) (@Transfer.Prog.models_empty q13.stage) q31 :); have q33 := (Transfer.tr_eq _ _ (coeff (-A) i j g) _ _ _ q25
                                                  (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q32) :); have q36 := (fun (q34 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run (q13.run q34)))) (q8 (q10.run (q13.run q34))) (q11 (q13.run q34))
                                                  (q14 q34) (q16 q34) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q33 q36) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type G) q38 :) :);
                                                  (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q40 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q42 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q44 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
                                                exact Transfer.doneClose _ _ q47); rename_i qc0; clear S qc0 coeff_neg A i j g; intro S A i j g); rfl
@[simp] theorem coeff_sub (A B : Op S K G) (i j : S) (g : Hy G) :
    (A-B).coeff i j g = A.coeff i j g - B.coeff i j g := by (suffices q0 : ∀ {x12 : Type}, ∀ (x13 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x15 : x12), ∀ (x16 : x12), ∀ (x17 : G), @Eq K
                                                               (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HSub.hSub (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12
                                                               (MonoidAlgebra K G)) (@instHSub (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.sub x12 x12 (MonoidAlgebra K G) (@SubNegMonoid.toSub (MonoidAlgebra K G) (@AddGroup.toSubNegMonoid
                                                               (MonoidAlgebra K G) (@AddCommGroup.toAddGroup (MonoidAlgebra K G) (@Ring.toAddCommGroup (MonoidAlgebra K G) _)))))) x13 x14 x15 x16)) x17) (DFunLike.coe
                                                               (x13 x15 x16).coeff x17 - DFunLike.coe (x14 x15 x16).coeff x17) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 qi3
                                                                let q10 := opObj S K G
                                                                have q25 := @HMatrix.instSubEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommGroup.toSub A B
                                                                have q37 := @instSubHy._proof_1 K qi1.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub (coeff A i j g) (coeff B i j g)
                                                                have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q5 :); have q62 := (fun
                                                                  (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) =>
                                                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) q11 (Rep.reidx q3 q7) :);
                                                                  have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q12 :); have q61 := (fun (q14 : Reidx q7.stage)
                                                                  (q15 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q14.run i))) (q2 (q7.run (q14.run i))) (MonoidAlgebra K G)) (q16 : Rep q14.stage B q15) => have q59 := (fun
                                                                  (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q17.run i)))) (q19 : Rep q17.stage i q18) => have q57 := (fun (q20 : Reidx q17.stage)
                                                                  (q21 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q17.run (q20.run i))))) (q22 : Rep q20.stage j q21) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q3 q7) q14) q17) q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q14.run (q17.run
                                                                  (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run
                                                                  (q14.run (q17.run (q20.run i))))) q27 q26 :); have q29 := (Rep.reidx (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q14) q17) q20 :);
                                                                  have q30 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q8 (q14.run (q17.run
                                                                  (q20.run i)))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ B _ (fun i => q15
                                                                  (q17.run (q20.run i))) q30 (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B q15 q16 q17) q20) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                                  (MonoidAlgebra K G)) q10 _ (A - B) _ (fun i => q8 (q14.run (q17.run (q20.run i))) - q15 (q17.run (q20.run i))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q31) :);
                                                                  have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q20.run i)) q32 (Rep.reidx q19 q20) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ρ.1.1.2) S _ j _ q21 q33 q22 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q14.run (q17.run
                                                                  (q20.run i)))) q27 q29 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q20.run i)) q38 (Rep.reidx q19 q20) :);
                                                                  have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q21 q39 q22 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                                  (MonoidAlgebra K G)) q10 _ B _ (fun i => q15 (q17.run (q20.run i))) q27 (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B q15 q16 q17) q20) :);
                                                                  have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q20.run i)) q44 (Rep.reidx q19 q20) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ρ.1.1.2) S _ j _ q21 q45 q22 :); have q55 := (fun (q23 : ShelfModel.Sample → G) (q24 : Rep q20.stage g q23) => have q35 := (Transfer.Prog.models_push _ (fun ρ => G)
                                                                  (fixed G) _ g _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (A - B) i j g) _ q35 :); have q41 := (Transfer.Prog.models_push _
                                                                  (fun ρ => G) (fixed G) _ g _ q23 q40 q24 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q41 :);
                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A i j g) _ (fun i => DFunLike.coe (q8 (q14.run (q17.run (q20.run i))) (q18 (q20.run i))
                                                                  (q21 i)).coeff (q23 i)) (@Transfer.Prog.models_empty q20.stage) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q23 q46 q24 :);
                                                                  have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 B i j g) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _
                                                                  (coeff B i j g) _ (fun i => DFunLike.coe (q15 (q17.run (q20.run i)) (q18 (q20.run i)) (q21 i)).coeff (q23 i)) q43 q48 :); have q50 := (Transfer.tr_eq _ _ (coeff
                                                                  (A - B) i j g) _ _ _ q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q49) :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q7.run (q14.run (q17.run (q20.run q51)))))
                                                                  (q8 (q14.run (q17.run (q20.run q51)))) (q15 (q17.run (q20.run q51))) (q18 (q20.run q51)) (q21 q51) (q23 q51) :); (Transfer.doneBase q20.stage _
                                                                  (Transfer.finish _ _ q50 q53) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage Type G) q55 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q3 q7) q14) q17) q57 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q14) q59 :) :); (Transfer.discharge _ _ q10 _ _ q13 q61 :) :);
                                                                  (Transfer.discharge _ _ q10 _ _ q6 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :)
                                                                exact Transfer.doneClose _ _ q65); rename_i qc0; clear S qc0 coeff_sub A B i j g; intro S A B i j g); rfl
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Op S K G) (i j : S) (g : Hy G) :
    (∑ a ∈ s, f a).coeff i j g = ∑ a ∈ s, (f a).coeff i j g := by
  classical
  induction s using Finset.induction_on <;> simp_all

open Classical

theorem coeff_scalar (x : Hy K) (i j : S) (g : Hy G) :
    (scalar x).coeff i j g = if i = j ∧ 1 = g then x else 0 := by
  split_ifs with h <;> (first
                        | (suffices q0 : ∀ {S : Type} (i j : S) (g : G), i = j ∧ 1 = g → ∀ (capture : DecidableEq S) (x : K), DFunLike.coe (Matrix.diagonal (fun x_1 => MonoidAlgebra.single 1 x) i j).coeff g = x from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                (q6 : Rep q4.stage i q5) => have q43 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q41 := (fun (q10 : ShelfModel.Sample → G)
                                (q11 : Rep q7.stage g q10) => have q12 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q7.stage G 1) q11 :); have q13 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) q12 :);
                                have q40 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q5 (q7.run (q14.run i)) = q8 (q14.run i) ∧ 1 = q10 (q14.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :);
                                have q17 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q16 :); have q39 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run (q14.run
                                (q18.run i)))))) (q20 : Rep q18.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run (q14.run (q18.run i)))))) idxDec q19) => have q23 := (Rep.reidx (Rep.reidx
                                (Rep.reidx (Rep.reidx q3 q4) q7) q14) q18 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run i)))))
                                (@Transfer.Prog.models_empty q18.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q19 q24 q20 :); have q37 := (fun (q21 : ShelfModel.Sample → K)
                                (q22 : Rep q18.stage x q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ q26 :); have q28 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (scalar x) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q18.run i))))⟩) (fun i => Matrix.diagonal fun x =>
                                MonoidAlgebra.single 1 (q21 i)) q24 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q5 (q7.run (q14.run (q18.run i)))) q28 (Rep.reidx (Rep.reidx
                                (Rep.reidx q6 q7) q14) q18) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q8 (q14.run (q18.run i))) q29 (Rep.reidx (Rep.reidx q9 q14) q18) :);
                                have q31 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ (fun i => q10 (q14.run (q18.run i))) q30 (Rep.reidx (Rep.reidx q11 q14) q18) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@coeff._proof_1 S K G qi1 (scalar x) i j g) _ q31 :); have q33 := (Transfer.tr_eq _ _ (coeff (scalar x) i j g) _ _ _ q32 q22 :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 _ _ _ (q15 (q18.run q34))
                                (q19 q34) (q21 q34) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type K) q37 :) :); (Transfer.discharge _ _
                                (DecEqObj S) _ _ q17 q39 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type G) q41 :) :); (Transfer.discharge _ _ _ _ _
                                (Rep.reidx q3 q4) q43 :) :); (Transfer.discharge _ _ _ _ _ q3 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
                              exact Transfer.doneClose _ _ q48); rename_i qc0; clear S qc0 coeff_scalar x i j g h; intro S i j g h capture x)
                        | (suffices q0 : ∀ {S : Type} (i j : S) (g : G), ¬(i = j ∧ 1 = g) → ∀ (capture : DecidableEq S) (x : K), DFunLike.coe (Matrix.diagonal (fun x_1 => MonoidAlgebra.single 1 x) i j).coeff g = 0 from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                (q6 : Rep q4.stage i q5) => have q44 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q42 := (fun (q10 : ShelfModel.Sample → G)
                                (q11 : Rep q7.stage g q10) => have q12 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q7.stage G 1) q11 :); have q13 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) q12 :);
                                have q40 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), ¬(q5 (q7.run (q14.run i)) = q8 (q14.run i) ∧ 1 = q10 (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :);
                                have q17 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q16 :); have q39 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run (q14.run
                                (q18.run i)))))) (q20 : Rep q18.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run (q14.run (q18.run i)))))) idxDec q19) => have q23 := (Rep.reidx (Rep.reidx
                                (Rep.reidx (Rep.reidx q3 q4) q7) q14) q18 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run i)))))
                                (@Transfer.Prog.models_empty q18.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q19 q24 q20 :); have q37 := (fun (q21 : ShelfModel.Sample → K)
                                (q22 : Rep q18.stage x q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ q26 :); have q28 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (scalar x) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q18.run i))))⟩) (fun i => Matrix.diagonal fun x =>
                                MonoidAlgebra.single 1 (q21 i)) q24 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q5 (q7.run (q14.run (q18.run i)))) q28 (Rep.reidx (Rep.reidx
                                (Rep.reidx q6 q7) q14) q18) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q8 (q14.run (q18.run i))) q29 (Rep.reidx (Rep.reidx q9 q14) q18) :);
                                have q31 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ (fun i => q10 (q14.run (q18.run i))) q30 (Rep.reidx (Rep.reidx q11 q14) q18) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@coeff._proof_1 S K G qi1 (scalar x) i j g) _ q31 :); have q33 := (Transfer.tr_eq _ _ (coeff (scalar x) i j g) _ _ _ q32 (@Transfer.tr_std q18.stage K 0) :); have q35 := (fun (q34 : ShelfModel.Sample) =>
                                q0 _ _ _ (q15 (q18.run q34)) (q19 q34) (q21 q34) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type K) q37 :) :);
                                (Transfer.discharge _ _ (DecEqObj S) _ _ q17 q39 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q13) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type G) q42 :) :);
                                (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q44 :) :); (Transfer.discharge _ _ _ _ _ q3 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
                              exact Transfer.doneClose _ _ q49); rename_i qc0; clear S qc0 coeff_scalar x i j g h; intro S i j g h capture x))
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all

@[simp] theorem coeff_scalar_mul (x : Hy K) (A : Op S K G) (i j : S) (g : Hy G) :
    (scalar x * A).coeff i j g = x * A.coeff i j g := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : DecidableEq x12), ∀ (x15 : K), ∀ (x16 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x17 : x12), ∀ (x18 : x12), ∀ (x19 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _
     (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _
     (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal
     fun x => MonoidAlgebra.single 1 x15) x16 x17 x18)) x19) (x15 * DFunLike.coe (x16 x17 x18).coeff x19) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q28 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (scalar x) A
      have q45 := @instMulHy._proof_1 K instDistribOfSemiring.toMul x (coeff A i j g)
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q69 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q67 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q8.run i)))) idxDec q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i)))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i))) q13 (Rep.reidx (Rep.reidx q3 q5) q8) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q14 :); have q65 := (fun (q11 : ShelfModel.Sample → K) (q12 : Rep q8.stage x q11) => have q64 := (fun (q16 : Reidx q8.stage)
        (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q8.run (q16.run i)))) (q2 (q5.run (q8.run (q16.run i)))) (MonoidAlgebra K G)) (q18 : Rep q16.stage A q17) => have q62 := (fun (q19 : Reidx q16.stage)
        (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q19.run i))))) (q21 : Rep q19.stage i q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q16) q19 :); have q61 := (fun (q23 : Reidx q19.stage)
        (q24 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q19.run (q23.run i)))))) (q25 : Rep q23.stage j q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q16.run (q19.run
        (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ S _ q22 q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q16.run (q19.run (q23.run i)))))) q29
        (Rep.reidx q22 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q16.run (q19.run (q23.run i)))))) q30 (Rep.reidx q22 q23) :); have q32 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q6 q7 q8) q16) q19) q23 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q8.run (q16.run (q19.run (q23.run i))))) q31 q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q9 (q16.run (q19.run (q23.run i)))) q29 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q9 q10 q16) q19) q23) :);
        have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q16) q19) q23 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q11 (q16.run (q19.run (q23.run i)))) q34 q35 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ q36 :); have q38 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (scalar x) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q16.run (q19.run (q23.run i)))))⟩, q2 (q5.run (q8.run (q16.run (q19.run (q23.run i)))))⟩, q2 (q5.run (q8.run (q16.run (q19.run (q23.run i)))))⟩, q6 (q8.run (q16.run (q19.run (q23.run i))))⟩)
        (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q11 (q16.run (q19.run (q23.run i))))) q33 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S
        (MonoidAlgebra K G)) _ A _ (fun i => q17 (q19.run (q23.run i))) q38 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q17 q18 q19) q23) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ (scalar x * A) _ (fun i => (Matrix.diagonal fun x => MonoidAlgebra.single 1 (q11 (q16.run (q19.run (q23.run i))))) * q17 (q19.run (q23.run i))) q29 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q39) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q20 (q23.run i)) q40 (@Rep.reidx _ S _ i q20 q21 q23) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q24 q41 q25 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q11 (q16.run (q19.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q35 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q17 (q19.run (q23.run i))) q29 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q17 q18 q19) q23) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q20
        (q23.run i)) q47 (Rep.reidx q21 q23) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q24 q48 q25 :); have q59 := (fun (q26 : ShelfModel.Sample → G) (q27 : Rep q23.stage g q26) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q26 q42 q27 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (scalar x * A) i j g) _ q43 :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => G) (fixed G) _ g _ q26 q49 q27 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A i j g) _ (fun i =>
        DFunLike.coe (q17 (q19.run (q23.run i)) (q20 (q23.run i)) (q24 i)).coeff (q26 i)) q46 q51 :); have q53 := (Transfer.tr_eq _ _ (coeff (scalar x * A) i j g) _ _ _ q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q52) :); have q57 := (fun
        (q54 : ShelfModel.Sample) => let q55 := (q16.run (q19.run (q23.run q54)) :); (@q0 (q2 (q5.run (q8.run q55))) (q6 (q8.run q55)) (q9 q55) (q11 q55) (q17 (q19.run (q23.run q54))) (q20 (q23.run q54)) (q24 q54) (q26 q54) :) :);
        (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q53 q57) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type G) q59 :) :); (Transfer.discharge _ _ _ _ _ q22 q61 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q16) q62 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q15 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type K) q65 :) :); (Transfer.discharge _ _
        (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q5))) q67 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); rename_i qc0; clear S qc0 coeff_scalar_mul x A i j g; intro S capture capture x A i j g)
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul]

@[simp] theorem coeff_mul_scalar (x : Hy K) (A : Op S K G) (i j : S) (g : Hy G) :
    (A * scalar x).coeff i j g = A.coeff i j g * x := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x15 : DecidableEq x12), ∀ (x16 : K), ∀ (x17 : x12), ∀ (x18 : x12), ∀ (x19 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _
     (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _
     (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x14 (Matrix.diagonal
     fun x => MonoidAlgebra.single 1 x16) x17 x18)) x19) (DFunLike.coe (x14 x17 x18).coeff x19 * x16) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q28 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A (scalar x)
      let q34 := HMatrix S S (MonoidAlgebra K G)
      have q45 := @instMulHy._proof_1 K instDistribOfSemiring.toMul (coeff A i j g) x
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q69 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q9 :); have q68 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) (MonoidAlgebra K G)) (q13 : Rep q11.stage A q12) => have q66 := (fun
        (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q11.run (q14.run i))))) (q16 : Rep q14.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q11.run
        (q14.run i))))) idxDec q15) => have q64 := (fun (q17 : ShelfModel.Sample → K) (q18 : Rep q14.stage x q17) => have q62 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q14.run (q19.run i)))))
        (q21 : Rep q19.stage i q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) q19 :); have q61 := (fun (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q14.run (q19.run
        (q23.run i)))))) (q25 : Rep q23.stage j q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q19.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage)
        (@Rep.reidx _ q4 _ S _ q22 q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q19.run (q23.run i)))))) q29 (Rep.reidx q22 q23) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q19.run (q23.run i)))))) q30 (Rep.reidx q22 q23) :); have q32 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q6 q7 q11) q14) q19) q23 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run (q14.run (q19.run (q23.run i))))) q31 q32 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q34 _ A _ (fun i => q12 (q14.run (q19.run (q23.run i)))) q33 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q12 q13 q14) q19) q23) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q15 (q19.run (q23.run i))) q29 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q15 q16 q19) q23) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q17 (q19.run (q23.run i))) q36 (Rep.reidx (Rep.reidx q18 q19) q23) :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ q37 :); have q39 := (@Transfer.Prog.models_push q23.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q34 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q34 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) A) (scalar x) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q14.run (q19.run (q23.run i)))))⟩, q2 (q5.run (q11.run (q14.run (q19.run (q23.run i)))))⟩, q2 (q5.run (q11.run (q14.run
        (q19.run (q23.run i)))))⟩, q6 (q11.run (q14.run (q19.run (q23.run i))))⟩, q12 (q14.run (q19.run (q23.run i)))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q17 (q19.run (q23.run i)))) q35 q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (A * scalar x) _ (fun i => q12 (q14.run (q19.run (q23.run i))) * Matrix.diagonal fun x => MonoidAlgebra.single 1 (q17 (q19.run
        (q23.run i)))) q29 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q39) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q20 (q23.run i)) q40 (@Rep.reidx _ S _ i q20 q21 q23) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q24 q41 q25 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q12 (q14.run (q19.run
        (q23.run i)))) q29 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q12 q13 q14) q19) q23) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q20 (q23.run i)) q46
        (@Rep.reidx _ S _ i q20 q21 q23) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q24 q47 q25 :); have q59 := (fun (q26 : ShelfModel.Sample → G) (q27 : Rep q23.stage g q26) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q26 q42 q27 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (A * scalar x) i j g) _ q43 :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => G) (fixed G) _ g _ q26 q48 q27 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A i j g) _ (fun i =>
        DFunLike.coe (q12 (q14.run (q19.run (q23.run i))) (q20 (q23.run i)) (q24 i)).coeff (q26 i)) (@Transfer.Prog.models_empty q23.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q17 (q19.run
        (q23.run i))) q51 (Rep.reidx (Rep.reidx q18 q19) q23) :); have q53 := (Transfer.tr_eq _ _ (coeff (A * scalar x) i j g) _ _ _ q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q52) :); have q57 := (fun (q54 : ShelfModel.Sample) =>
        let q55 := (q14.run (q19.run (q23.run q54)) :); (@q0 (q2 (q5.run (q11.run q55))) (q6 (q11.run q55)) (q12 q55) (q15 (q19.run (q23.run q54))) (q17 (q19.run (q23.run q54))) (q20 (q23.run q54)) (q24 q54) (q26 q54) :) :);
        (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q53 q57) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type G) q59 :) :); (Transfer.discharge _ _ _ _ _ q22 q61 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type K) q64 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q5) q11))) q66 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q10 q68 :) :); (Transfer.discharge _ _
        (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); rename_i qc0; clear S qc0 coeff_mul_scalar x A i j g; intro S capture A capture x i j g)
  rw [Matrix.mul_diagonal, MonoidAlgebra.coeff_mul_single_one]

theorem scalar_commute (x : Hy K) (A : Op S K G) : Commute (scalar x) A :=
  ext fun _ _ _ => by simp [mul_comm]

@[simp] theorem scalar_zero : scalar (0 : Hy K) = (0 : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_scalar]

@[simp] theorem scalar_one : scalar (1 : Hy K) = (1 : Op S K G) := by (suffices q0 : ∀ {x7 : Type}, ∀ (capture : DecidableEq x7), @Eq (Matrix x7 x7 (MonoidAlgebra K G)) (Matrix.diagonal fun x => MonoidAlgebra.single 1 1) (@OfNat.ofNat
                                                                         (Matrix x7 x7 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1 (Matrix x7 x7 (MonoidAlgebra K G)) (@Matrix.one x7 (MonoidAlgebra K G) _ (@MulZeroClass.toZero
                                                                         (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne (MonoidAlgebra K G)
                                                                         (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G) (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring
                                                                         (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))))))) from (by
                                                                          rename_i qi1 qi2 qi3
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q11 := @HMatrix.instOneElOfZero._proof_1 S
                                                                            (MonoidAlgebra K G) qi3 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
                                                                          have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q16 := (fun (q4 : Reidx q1)
                                                                            (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2
                                                                            (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
                                                                            (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q7 q6 :);
                                                                            have q9 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q4.stage K 1) :);
                                                                            have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K G qi1 qi2 qi3 1) _ q9 :); have q12 := (Transfer.tr_eq _ _ (scalar 1) _ _ _ q10
                                                                            (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q8) :); have q14 := (fun (q13 : ShelfModel.Sample) => @q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _
                                                                            (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                            (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                                                          exact Transfer.doneClose _ _ q20); rename_i qi3; clear S qi3 scalar_one; intro S capture); rfl

theorem scalar_add (x y : Hy K) : scalar (x+y) = (scalar x + scalar y : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_scalar, ite_add_ite]

theorem scalar_mul (x y : Hy K) : scalar (x*y) = (scalar x * scalar y : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_scalar]

def scalarHom : Hy K →+* Op S K G where
  toFun := scalar
  map_zero' := scalar_zero
  map_one' := scalar_one
  map_add' := scalar_add
  map_mul' := scalar_mul

theorem scalar_neg (x : Hy K) : scalar (-x) = (-scalar x : Op S K G) := map_neg scalarHom x

theorem scalar_sub (x y : Hy K) : scalar (x-y) = (scalar x - scalar y : Op S K G) :=
  map_sub scalarHom x y

theorem scalar_injective [Nonempty S] : Function.Injective (scalar : Hy K → Op S K G) := by
  inhabit S.El
  intro x y h
  simpa [coeff_scalar] using congrArg (fun A => A.coeff default default 1) h

theorem scalar_ne_zero [Nonempty S] {x : Hy K} (hx : x ≠ 0) :
    (scalar x : Op S K G) ≠ 0 := by rw [←scalar_zero]; exact fun h => hx (scalar_injective h)

instance [Nonempty S] : Nontrivial (Op S K G) :=
  ⟨_, _, scalar_ne_zero one_ne_zero⟩

theorem coeff_one (i j : S) (g : Hy G) :
    (1 : Op S K G).coeff i j g = if i = j ∧ 1 = g then 1 else 0 := by
  rw [←scalar_one, coeff_scalar]

@[simp] theorem scalar_scalar (x : Hy K) : (scalar x : Op S K G).Scalar := ⟨_, rfl⟩

theorem Scalar.commute (h : A.Scalar) (B : Op S K G) : Commute A B := by
  obtain ⟨_, rfl⟩ := h; exact scalar_commute ..

@[simp] theorem scalar_zero' : (0 : Op S K G).Scalar := ⟨_, scalar_zero.symm⟩
@[simp] theorem scalar_one' : (1 : Op S K G).Scalar := ⟨_, scalar_one.symm⟩

theorem Scalar.add (h : A.Scalar) (k : B.Scalar) : (A+B).Scalar := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := k
  exact ⟨_, (scalar_add ..).symm⟩

theorem Scalar.sub (h : A.Scalar) (k : B.Scalar) : (A-B).Scalar := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := k
  exact ⟨_, (scalar_sub ..).symm⟩

theorem Scalar.mul (h : A.Scalar) (k : B.Scalar) : (A*B).Scalar := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := k
  exact ⟨_, (scalar_mul ..).symm⟩

theorem Scalar.neg (h : A.Scalar) : (-A).Scalar := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨_, (scalar_neg ..).symm⟩

theorem coeff_gate (g : G) (i j : S) (h : Hy G) :
    (gate g : Op S K G).coeff i j h = if i = j ∧ (std g) = h then 1 else 0 := by
  split_ifs with e <;> (first
                        | (suffices q0 : ∀ {S : Type} (i j : S) (h : G), i = j ∧ g = h → ∀ (capture : DecidableEq S), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (Matrix.diagonal (fun (x : S) => MonoidAlgebra.single g (OfNat.ofNat (nat_lit 1))) i j)) h = OfNat.ofNat (nat_lit 1) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                (q6 : Rep q4.stage i q5) => have q38 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q36 := (fun (q10 : ShelfModel.Sample → G)
                                (q11 : Rep q7.stage h q10) => have q12 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q7.stage G g) q11 :); have q13 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) q12 :);
                                have q35 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q5 (q7.run (q14.run i)) = q8 (q14.run i) ∧ g = q10 (q14.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :);
                                have q17 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q16 :); have q34 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run (q14.run
                                (q18.run i)))))) (q20 : Rep q18.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run (q14.run (q18.run i)))))) idxDec q19) => have q21 := (Rep.reidx (Rep.reidx
                                (Rep.reidx (Rep.reidx q3 q4) q7) q14) q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run i)))))
                                (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q23 :); have q25 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (gate g) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q18.run i))))⟩) (fun i => Matrix.diagonal fun x =>
                                MonoidAlgebra.single g 1) q22 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q5 (q7.run (q14.run (q18.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q18) :);
                                have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q8 (q14.run (q18.run i))) q26 (Rep.reidx (Rep.reidx q9 q14) q18) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => G)
                                (fixed G) _ h _ (fun i => q10 (q14.run (q18.run i))) q27 (Rep.reidx (Rep.reidx q11 q14) q18) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (gate g) i j h) _ q28 :);
                                have q30 := (Transfer.tr_eq _ _ (coeff (gate g) i j h) _ _ _ q29 (@Transfer.tr_std q18.stage K 1) :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ _ (q15 (q18.run q31)) (q19 q31) :);
                                (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q17 q34 :) :); (Transfer.dischargeProof _ _ _ e _ q13 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q7.stage Type G) q36 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q38 :) :); (Transfer.discharge _ _ _ _ _ q3 q40 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
                              exact Transfer.doneClose _ _ q43); rename_i qc0; clear S qc0 coeff_gate i j h e; intro S i j h e capture)
                        | (suffices q0 : ∀ {S : Type} (i j : S) (h : G), ¬(i = j ∧ g = h) → ∀ (capture : DecidableEq S), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (Matrix.diagonal (fun (x : S) => MonoidAlgebra.single g (OfNat.ofNat (nat_lit 1))) i j)) h = OfNat.ofNat (nat_lit 0) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q41 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                (q6 : Rep q4.stage i q5) => have q39 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q37 := (fun (q10 : ShelfModel.Sample → G)
                                (q11 : Rep q7.stage h q10) => have q12 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q7.stage G g) q11 :); have q13 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) q12 :);
                                have q35 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), ¬(q5 (q7.run (q14.run i)) = q8 (q14.run i) ∧ g = q10 (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :);
                                have q17 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q16 :); have q34 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run (q14.run
                                (q18.run i)))))) (q20 : Rep q18.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run (q14.run (q18.run i)))))) idxDec q19) => have q21 := (Rep.reidx (Rep.reidx
                                (Rep.reidx (Rep.reidx q3 q4) q7) q14) q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run i)))))
                                (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q23 :); have q25 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (gate g) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q18.run i))))⟩) (fun i => Matrix.diagonal fun x =>
                                MonoidAlgebra.single g 1) q22 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q5 (q7.run (q14.run (q18.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q18) :);
                                have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q8 (q14.run (q18.run i))) q26 (Rep.reidx (Rep.reidx q9 q14) q18) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => G)
                                (fixed G) _ h _ (fun i => q10 (q14.run (q18.run i))) q27 (Rep.reidx (Rep.reidx q11 q14) q18) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (gate g) i j h) _ q28 :);
                                have q30 := (Transfer.tr_eq _ _ (coeff (gate g) i j h) _ _ _ q29 (@Transfer.tr_std q18.stage K 0) :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ _ (q15 (q18.run q31)) (q19 q31) :);
                                (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q17 q34 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_not _ _ q13) q35 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type G) q37 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q39 :) :); (Transfer.discharge _ _ _ _ _ q3 q41 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
                              exact Transfer.doneClose _ _ q44); rename_i qc0; clear S qc0 coeff_gate i j h e; intro S i j h e capture))
  · rcases e with ⟨rfl, rfl⟩; simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all

theorem coeff_gate_mul (g : G) (A : Op S K G) (i j : S) (h : Hy G) :
    (gate g * A).coeff i j h = A.coeff i j (((std g) : Hy G)⁻¹ * h) := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : DecidableEq x12), ∀ (x15 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x16 : x12), ∀ (x17 : x12), ∀ (x18 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _
     (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _
     (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal
     fun x => MonoidAlgebra.single g 1) x15 x16 x17)) x18) (DFunLike.coe (x15 x16 x17).coeff (g⁻¹ * x18)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q26 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (gate g) A
      have q44 := @instMulHy._proof_1 G qi2.toMulOneClass.toMul ((std g)⁻¹) h
      have q45 := @instInvHy._proof_1 G DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv (std g)
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q65 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q63 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q8.run i)))) idxDec q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i)))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i))) q11 (Rep.reidx (Rep.reidx q3 q5) q8) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q12 :); have q62 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run
        (q8.run (q14.run i)))) (MonoidAlgebra K G)) (q16 : Rep q14.stage A q15) => have q60 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q14.run (q17.run i))))) (q19 : Rep q17.stage i q18) =>
        have q20 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) q17 :); have q59 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q14.run (q17.run (q21.run i))))))
        (q23 : Rep q21.stage j q22) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q17.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage)
        (@Rep.reidx _ q4 _ S _ q20 q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q17.run (q21.run i)))))) q27 (Rep.reidx q20 q21) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q17.run (q21.run i)))))) q28 (Rep.reidx q20 q21) :); have q30 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q6 q7 q8) q14) q17) q21 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q8.run (q14.run (q17.run (q21.run i))))) q29 q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q9 (q14.run (q17.run (q21.run i)))) q27 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q9 q10 q14) q17) q21) :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q32 :); have q34 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (gate g) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run (q17.run (q21.run i)))))⟩, q2 (q5.run (q8.run (q14.run (q17.run (q21.run i)))))⟩, q2 (q5.run (q8.run (q14.run (q17.run (q21.run i)))))⟩, q6 (q8.run (q14.run (q17.run (q21.run i))))⟩)
        (fun i => Matrix.diagonal fun x => MonoidAlgebra.single g 1) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q15 (q17.run
        (q21.run i))) q34 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q15 q16 q17) q21) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (gate g * A) _ (fun i => (Matrix.diagonal
        fun x => MonoidAlgebra.single g 1) * q15 (q17.run (q21.run i))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q35) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q21.run i)) q36
        (@Rep.reidx _ S _ i q18 q19 q21) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q22 q37 q23 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _
        (fun i => q15 (q17.run (q21.run i))) q27 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q15 q16 q17) q21) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q21.run i)) q41 (Rep.reidx q19 q21) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q22 q42 q23 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ (std g) _ (fun i => g) (@Transfer.Prog.models_empty q21.stage)
        (@Transfer.tr_std q21.stage G g) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ ((std g)⁻¹) _ (fun i => g⁻¹) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q46) :);
        have q57 := (fun (q24 : ShelfModel.Sample → G) (q25 : Rep q21.stage h q24) => have q39 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q24 q38 q25 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 (gate g * A) i j h) _ q39 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q24 q47 q25 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ ((std g)⁻¹ * h) _
        (fun i => g⁻¹ * q24 i) q43 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q48) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j ((std g)⁻¹ * h)) _ q49 :); have q51 := (Transfer.tr_eq _ _ (coeff
        (gate g * A) i j h) (coeff A i j ((std g)⁻¹ * h)) _ _ q40 q50 :); have q55 := (fun (q52 : ShelfModel.Sample) => let q53 := (q14.run (q17.run (q21.run q52)) :); (@q0 (q2 (q5.run (q8.run q53))) (q6 (q8.run q53)) (q9 q53) (q15 (q17.run
        (q21.run q52))) (q18 (q21.run q52)) (q22 q52) (q24 q52) :) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q51 q55) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type G) q57 :) :);
        (Transfer.discharge _ _ _ _ _ q20 q59 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) q60 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q13 q62 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q5))) q63 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
      exact Transfer.doneClose _ _ q69); rename_i qc0; clear S qc0 coeff_gate_mul A i j h; intro S capture capture A i j h)
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_mul_apply, one_mul]

theorem coeff_mul_gate (g : G) (A : Op S K G) (i j : S) (h : Hy G) :
    (A * gate g).coeff i j h = A.coeff i j (h * ((std g) : Hy G)⁻¹) := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x15 : DecidableEq x12), ∀ (x16 : x12), ∀ (x17 : x12), ∀ (x18 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _
     (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _
     (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x14 (Matrix.diagonal
     fun x => MonoidAlgebra.single g 1) x16 x17)) x18) (DFunLike.coe (x14 x16 x17).coeff (x18 * g⁻¹)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q26 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A (gate g)
      let q32 := HMatrix S S (MonoidAlgebra K G)
      have q44 := @instMulHy._proof_1 G qi2.toMulOneClass.toMul h ((std g)⁻¹)
      have q46 := @instInvHy._proof_1 G DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv (std g)
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q65 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q9 :); have q64 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) (MonoidAlgebra K G)) (q13 : Rep q11.stage A q12) => have q62 := (fun
        (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q11.run (q14.run i))))) (q16 : Rep q14.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q11.run
        (q14.run i))))) idxDec q15) => have q60 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q14.run (q17.run i))))) (q19 : Rep q17.stage i q18) => have q20 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q14) q17 :); have q59 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q14.run (q17.run (q21.run i)))))) (q23 : Rep q21.stage j q22) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q17.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ q4 _ S _ q20 q21) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run (q17.run (q21.run i)))))) q27 (Rep.reidx q20 q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q5.run (q11.run (q14.run (q17.run (q21.run i)))))) q28 (Rep.reidx q20 q21) :); have q30 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q6 q7 q11) q14) q17) q21 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run (q14.run (q17.run (q21.run i))))) q29 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q32 _ A _ (fun i => q12 (q14.run (q17.run (q21.run i)))) q31 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q12 q13 q14) q17) q21) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (@gate._proof_1 S K G qi1 qi2 qi3 g) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q27 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q17) q21)) :); have q35 := (@Transfer.Prog.models_push q21.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q32 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) A) (gate g) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q14.run (q17.run (q21.run i)))))⟩, q2 (q5.run (q11.run (q14.run (q17.run (q21.run i)))))⟩, q2 (q5.run (q11.run (q14.run
        (q17.run (q21.run i)))))⟩, q6 (q11.run (q14.run (q17.run (q21.run i))))⟩, q12 (q14.run (q17.run (q21.run i)))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single g 1) q33 q34 :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (A * gate g) _ (fun i => q12 (q14.run (q17.run (q21.run i))) * Matrix.diagonal fun x => MonoidAlgebra.single g 1) q27 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q35) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q21.run i)) q36 (@Rep.reidx _ S _ i q18 q19 q21) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q22 q37 q23 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q12 (q14.run (q17.run (q21.run i)))) q27 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q12 q13 q14) q17) q21) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q18 (q21.run i)) q41 (@Rep.reidx _ S _ i q18 q19 q21) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ j _ q22 q42 q23 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ (std g) _ (fun i => g) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage G g) :); have q57 := (fun
        (q24 : ShelfModel.Sample → G) (q25 : Rep q21.stage h q24) => have q39 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q24 q38 q25 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1
        (A * gate g) i j h) _ q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ h _ q24 (@Transfer.Prog.models_empty q21.stage) q25 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ ((std g)⁻¹) _
        (fun i => g⁻¹) q45 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q47) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ (h * (std g)⁻¹) _ (fun i => q24 i * g⁻¹) q43 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q48) :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j (h * (std g)⁻¹)) _ q49 :); have q51 := (Transfer.tr_eq _ _ (coeff (A * gate g) i j h) (coeff A i j (h * (std g)⁻¹)) _ _ q40 q50 :); have q55 := (fun
        (q52 : ShelfModel.Sample) => let q53 := (q14.run (q17.run (q21.run q52)) :); (@q0 (q2 (q5.run (q11.run q53))) (q6 (q11.run q53)) (q12 q53) (q15 (q17.run (q21.run q52))) (q18 (q21.run q52)) (q22 q52) (q24 q52) :) :);
        (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q51 q55) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type G) q57 :) :); (Transfer.discharge _ _ _ _ _ q20 q59 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) q60 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q5) q11))) q62 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q10 q64 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
      exact Transfer.doneClose _ _ q69); rename_i qc0; clear S qc0 coeff_mul_gate A i j h; intro S capture A capture i j h)
  rw [Matrix.mul_diagonal, MonoidAlgebra.coeff_mul_single_apply, mul_one]

@[simp] theorem gate_one : gate (1 : G) = (1 : Op S K G) := by (suffices q0 : ∀ {x7 : Type}, ∀ (capture : DecidableEq x7), @Eq (Matrix x7 x7 (MonoidAlgebra K G)) (Matrix.diagonal fun x => MonoidAlgebra.single 1 1) (@OfNat.ofNat
                                                                  (Matrix x7 x7 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1 (Matrix x7 x7 (MonoidAlgebra K G)) (@Matrix.one x7 (MonoidAlgebra K G) _ (@MulZeroClass.toZero
                                                                  (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne (MonoidAlgebra K G)
                                                                  (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G) (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring
                                                                  (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))))))) from (by
                                                                   rename_i qi1 qi2 qi3
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q10 := @HMatrix.instOneElOfZero._proof_1 S (MonoidAlgebra K G) qi3 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
                                                                   have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q15 := (fun (q4 : Reidx q1)
                                                                     (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2
                                                                     (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
                                                                     (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q7 q6 :);
                                                                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 S K G qi1 qi2 qi3 1) _ q8 :); have q11 := (Transfer.tr_eq _ _ (gate 1) _ _ _ q9
                                                                     (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q8) :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); (Transfer.doneBase q4.stage _
                                                                     (Transfer.finish _ _ q11 q13) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                     (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                                                   exact Transfer.doneClose _ _ q19); rename_i qi3; clear S qi3 gate_one; intro S capture); rfl

theorem gate_mul (g h : G) : gate (g*h) = (gate g * gate h : Op S K G) := by
  (suffices q0 : ∀ {x9 : Type}, ∀ (capture : DecidableEq x9), ∀ (x11 : Fintype x9), @Eq (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix.diagonal fun x => MonoidAlgebra.single (g * h) 1) (@HMul.hMul (Matrix x9 x9 (MonoidAlgebra K G))
     (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x9 x9 x9 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G)
     (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal fun x => MonoidAlgebra.single g 1) (Matrix.diagonal fun x =>
     MonoidAlgebra.single h 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q13 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (gate g) (gate h)
      let q18 := HMatrix S S (MonoidAlgebra K G)
      let q19 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin
      have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q28 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run (q7.run i)))) idxFin q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 S K G qi1 qi2 qi3 (g * h)) _ q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q11 :); have q15 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q7.run i))) q10 (Rep.reidx (Rep.reidx q3 q4) q7) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run
        (q7.run i))) q15 (Rep.reidx (Rep.reidx q3 q4) q7) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q8 q16 q9 :); have q20 := (@Transfer.Prog.models_push q7.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q18 q19 (gate g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q2 (q4.run (q7.run i))⟩, q2 (q4.run
        (q7.run i))⟩, q8 i⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single g 1) q17 q14 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 S K G qi1 qi2 qi3 h) _ q11 :);
        have q22 := (@Transfer.Prog.models_push q7.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q18 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q18 q19 (gate g)) (gate h) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
        (q4.run (q7.run i))⟩, q2 (q4.run (q7.run i))⟩, q2 (q4.run (q7.run i))⟩, q8 i⟩, Matrix.diagonal fun x => MonoidAlgebra.single g 1⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single h 1) q20 q21 :);
        have q23 := (Transfer.tr_eq _ _ (gate (g * h)) (gate g * gate h) _ _ q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q22) :); have q26 := (fun (q24 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q24))) (q5 (q7.run q24)) (q8 q24) :);
        (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q23 q26) :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ S q2 q3 q4))) q28 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
      exact Transfer.doneClose _ _ q34); rename_i qc0; clear S qc0 gate_mul; intro S capture capture)
  simp [Matrix.diagonal_mul_diagonal, MonoidAlgebra.single_mul_single]

theorem coeff_mask_mul (f : IPred S) (A : Op S K G) (i j : S) (g : Hy G) :
    (mask f * A).coeff i j g = if i ∈ f then A.coeff i j g else 0 := by
  split_ifs with h <;> (first
                        | (suffices q0 : ∀ {x13 : Type}, ∀ (x14 : x13 → Prop), ∀ (x15 : x13), (x14 x15) → ∀ (capture : Fintype x13), ∀ (x18 : DecidableEq x13), ∀ (x19 : Matrix x13 x13 (MonoidAlgebra K G)), ∀ (x20 : x13), ∀ (x21 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal fun i => if x14 i then 1 else 0) x19 x15 x20)) x21) (DFunLike.coe (x19 x15 x20).coeff x21) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              let q4 := GermKit.U.standard Type
                              have q43 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (mask f) A
                              have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
                                have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q82 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage f q9) => have q80 := (fun
                                (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i))) (q13 : Rep q11.stage i q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q14
                                (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ f _ (fun i => q9 (q11.run i)) q15 (Rep.reidx q10 q11) :);
                                have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) f i) _ q17 :);
                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f i) _ (fun i => q9 (q11.run i) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.tr_readProp _
                                (fun ρ => ρ.2) _ _ q19 :); have q79 := (fun (q21 : Reidx q11.stage) (q22 : ∀ (i : ShelfModel.Sample), q9 (q11.run (q21.run i)) (q12 (q21.run i))) => have q77 := (fun (q23 : Reidx q21.stage)
                                (q24 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q11.run (q21.run (q23.run i)))))) (q25 : Rep q23.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q11.run (q21.run
                                (q23.run i)))))) idxFin q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q21) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run
                                (q21.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q27 :); have q76 := (fun (q29 : Reidx q23.stage)
                                (q30 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q11.run (q21.run (q23.run (q29.run i))))))) (q31 : Rep q29.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run
                                (q11.run (q21.run (q23.run (q29.run i))))))) idxDec q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run i))))))
                                (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ S _ q26 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run
                                (q29.run i)))))) q32 (Rep.reidx q26 q29) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q75 := (fun (q35 : Reidx q29.stage)
                                (q36 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run i))))))) (q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run i))))))) (MonoidAlgebra K G))
                                (q37 : Rep q35.stage A q36) => have q49 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (Rep.reidx q10 q11) q21) q23) q29) q35 :); have q56 := (Rep.reidx (@Rep.reidx _ S _ i _
                                (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i q12 q13 q21) q23) q29) q35 :); have q73 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run
                                (q38.run i)))))))) (q40 : Rep q38.stage j q39) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i))))))))
                                (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx q26 q29) q35) q38) :); have q45 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (Rep.reidx q26 q29) q35) q38 :);
                                have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))) q44 q45 :); have q47 := (Transfer.Prog.models_push _
                                (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))) q46 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
                                (FintObj S) _ idxFin _ (fun i => q24 (q29.run (q35.run (q38.run i)))) q47 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q24 q25 q29) q35) q38) :); have q50 := (Transfer.Prog.models_push _
                                (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q30 (q35.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q30 q31 q35) q38) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q9 (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i))))))) q50 (Rep.reidx q49 q38) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q51 :); have q53 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
                                (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push
                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin)
                                (mask f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))⟩, q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))⟩, q2 (q8.run (q11.run
                                (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))⟩, q24 (q29.run (q35.run (q38.run i)))⟩) (fun i => Matrix.diagonal fun i_1 => if q9 (q11.run (q21.run (q23.run (q29.run (q35.run
                                (q38.run i)))))) i_1 then 1 else 0) q48 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q36
                                (q38.run i)) q53 (@Rep.reidx _ _ _ A q36 q37 q38) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (mask f * A) _ (fun i => (Matrix.diagonal
                                fun i_1 => if q9 (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))) i_1 then 1 else 0) * q36 (q38.run i)) q44 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q54) :);
                                have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q12 (q21.run (q23.run (q29.run (q35.run (q38.run i)))))) q55 (Rep.reidx q56 q38) :); have q58 := (Transfer.Prog.models_push _
                                (fun ρ => ρ.1.1.2) S _ j _ q39 q57 q40 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q36 (q38.run i)) q44
                                (@Rep.reidx _ _ _ A q36 q37 q38) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q12 (q21.run (q23.run (q29.run (q35.run (q38.run i)))))) q61 (Rep.reidx q56 q38) :);
                                have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q39 q62 q40 :); have q71 := (fun (q41 : ShelfModel.Sample → G) (q42 : Rep q38.stage g q41) => have q59 := (Transfer.Prog.models_push _
                                (fun ρ => G) (fixed G) _ g _ q41 q58 q42 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (mask f * A) i j g) _ q59 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => G)
                                (fixed G) _ g _ q41 q63 q42 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q64 :); have q66 := (Transfer.tr_eq _ _ (coeff (mask f * A) i j g)
                                (coeff A i j g) _ _ q60 q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => q0 _ _ (q22 (q23.run (q29.run (q35.run (q38.run q67))))) (q24 (q29.run (q35.run (q38.run q67)))) (q30 (q35.run (q38.run q67)))
                                (q36 (q38.run q67)) (q39 q67) (q41 q67) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage Type G) q71 :) :);
                                (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ (Rep.reidx q26 q29) q35) q73 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q34 q75 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q28 q76 :) :);
                                (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx
                                (Rep.reidx q3 q8) q11) q21))) q77 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q79 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q80 :) :); (Transfer.discharge _ _ (IPred S) _ _ q7 q82 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :)
                              exact Transfer.doneClose _ _ q85); rename_i qc0; clear S qc0 coeff_mask_mul f A i j g h; intro S f i h capture capture A j g)
                        | (suffices q0 : ∀ {x13 : Type}, ∀ (x14 : x13 → Prop), ∀ (x15 : x13), (¬x14 x15) → ∀ (capture : Fintype x13), ∀ (x18 : DecidableEq x13), ∀ (x19 : Matrix x13 x13 (MonoidAlgebra K G)), ∀ (x20 : x13), ∀ (x21 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal fun i => if x14 i then 1 else 0) x19 x15 x20)) x21) 0 from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              let q4 := GermKit.U.standard Type
                              have q43 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (mask f) A
                              have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
                                have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q78 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage f q9) => have q76 := (fun
                                (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i))) (q13 : Rep q11.stage i q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q14
                                (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ f _ (fun i => q9 (q11.run i)) q15 (Rep.reidx q10 q11) :);
                                have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) f i) _ q17 :);
                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f i) _ (fun i => q9 (q11.run i) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.tr_readProp _
                                (fun ρ => ρ.2) _ _ q19 :); have q74 := (fun (q21 : Reidx q11.stage) (q22 : ∀ (i : ShelfModel.Sample), ¬q9 (q11.run (q21.run i)) (q12 (q21.run i))) => have q72 := (fun (q23 : Reidx q21.stage)
                                (q24 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q11.run (q21.run (q23.run i)))))) (q25 : Rep q23.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q11.run (q21.run
                                (q23.run i)))))) idxFin q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q21) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run
                                (q21.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q27 :); have q71 := (fun (q29 : Reidx q23.stage)
                                (q30 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q11.run (q21.run (q23.run (q29.run i))))))) (q31 : Rep q29.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run
                                (q11.run (q21.run (q23.run (q29.run i))))))) idxDec q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run i))))))
                                (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ S _ q26 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run
                                (q29.run i)))))) q32 (Rep.reidx q26 q29) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q70 := (fun (q35 : Reidx q29.stage)
                                (q36 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run i))))))) (q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run i))))))) (MonoidAlgebra K G))
                                (q37 : Rep q35.stage A q36) => have q49 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (Rep.reidx q10 q11) q21) q23) q29) q35 :); have q56 := (Rep.reidx (@Rep.reidx _ S _ i _
                                (@Rep.reidx _ S _ i _ (@Rep.reidx _ S _ i q12 q13 q21) q23) q29) q35 :); have q68 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run
                                (q38.run i)))))))) (q40 : Rep q38.stage j q39) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i))))))))
                                (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx q26 q29) q35) q38) :); have q45 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (Rep.reidx q26 q29) q35) q38 :);
                                have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))) q44 q45 :); have q47 := (Transfer.Prog.models_push _
                                (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))) q46 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
                                (FintObj S) _ idxFin _ (fun i => q24 (q29.run (q35.run (q38.run i)))) q47 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q24 q25 q29) q35) q38) :); have q50 := (Transfer.Prog.models_push _
                                (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q30 (q35.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q30 q31 q35) q38) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q9 (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i))))))) q50 (Rep.reidx q49 q38) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q51 :); have q53 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
                                (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push
                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin)
                                (mask f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))⟩, q2 (q8.run (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))⟩, q2 (q8.run (q11.run
                                (q21.run (q23.run (q29.run (q35.run (q38.run i)))))))⟩, q24 (q29.run (q35.run (q38.run i)))⟩) (fun i => Matrix.diagonal fun i_1 => if q9 (q11.run (q21.run (q23.run (q29.run (q35.run
                                (q38.run i)))))) i_1 then 1 else 0) q48 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q36
                                (q38.run i)) q53 (@Rep.reidx _ _ _ A q36 q37 q38) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (mask f * A) _ (fun i => (Matrix.diagonal
                                fun i_1 => if q9 (q11.run (q21.run (q23.run (q29.run (q35.run (q38.run i)))))) i_1 then 1 else 0) * q36 (q38.run i)) q44 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q54) :);
                                have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q12 (q21.run (q23.run (q29.run (q35.run (q38.run i)))))) q55 (Rep.reidx q56 q38) :); have q58 := (Transfer.Prog.models_push _
                                (fun ρ => ρ.1.1.2) S _ j _ q39 q57 q40 :); have q66 := (fun (q41 : ShelfModel.Sample → G) (q42 : Rep q38.stage g q41) => have q59 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q41 q58 q42 :);
                                have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (mask f * A) i j g) _ q59 :); have q61 := (Transfer.tr_eq _ _ (coeff (mask f * A) i j g) _ _ _ q60 (@Transfer.tr_std q38.stage K 0) :);
                                have q64 := (fun (q62 : ShelfModel.Sample) => q0 _ _ (q22 (q23.run (q29.run (q35.run (q38.run q62))))) (q24 (q29.run (q35.run (q38.run q62)))) (q30 (q35.run (q38.run q62))) (q36 (q38.run q62)) (q39 q62)
                                (q41 q62) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage Type G) q66 :) :); (Transfer.discharge _ _ _ _ _
                                (@Rep.reidx _ q4 _ S _ (Rep.reidx q26 q29) q35) q68 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q34 q70 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q28 q71 :) :); (Transfer.discharge _ _
                                (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx
                                (Rep.reidx q3 q8) q11) q21))) q72 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (i ∈ f) _ q20) q74 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q76 :) :); (Transfer.discharge _ _
                                (IPred S) _ _ q7 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
                              exact Transfer.doneClose _ _ q81); rename_i qc0; clear S qc0 coeff_mask_mul f A i j g h; intro S f i h capture capture A j g)) <;> simp [Matrix.diagonal_mul, h]

theorem coeff_mul_mask (A : Op S K G) (f : IPred S) (i j : S) (g : Hy G) :
    (A * mask f).coeff i j g = if j ∈ f then A.coeff i j g else 0 := by
  split_ifs with h <;> (first
                        | (suffices q0 : ∀ {x13 : Type}, ∀ (x14 : x13 → Prop), ∀ (x15 : x13), (x14 x15) → ∀ (capture : Fintype x13), ∀ (x18 : Matrix x13 x13 (MonoidAlgebra K G)), ∀ (x19 : DecidableEq x13), ∀ (x20 : x13), ∀ (x21 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x18 (Matrix.diagonal fun i => if x14 i then 1 else 0) x20 x15)) x21) (DFunLike.coe (x18 x20 x15).coeff x21) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              let q4 := GermKit.U.standard Type
                              have q42 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A (mask f)
                              let q46 := HMatrix S S (MonoidAlgebra K G)
                              have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
                                have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q81 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage f q9) => have q79 := (fun
                                (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i))) (q13 : Rep q11.stage j q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q14
                                (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ f _ (fun i => q9 (q11.run i)) q15 (Rep.reidx q10 q11) :);
                                have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) f j) _ q17 :);
                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f j) _ (fun i => q9 (q11.run i) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.tr_readProp _
                                (fun ρ => ρ.2) _ _ q19 :); have q78 := (fun (q21 : Reidx q11.stage) (q22 : ∀ (i : ShelfModel.Sample), q9 (q11.run (q21.run i)) (q12 (q21.run i))) => have q76 := (fun (q23 : Reidx q21.stage)
                                (q24 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q11.run (q21.run (q23.run i)))))) (q25 : Rep q23.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q11.run (q21.run
                                (q23.run i)))))) idxFin q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q21) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run
                                (q21.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run i))))) q27 q26 :);
                                have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q28 :); have q75 := (fun (q30 : Reidx q23.stage) (q31 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q11.run
                                (q21.run (q23.run (q30.run i)))))) (q2 (q8.run (q11.run (q21.run (q23.run (q30.run i)))))) (MonoidAlgebra K G)) (q32 : Rep q30.stage A q31) => have q73 := (fun (q33 : Reidx q30.stage)
                                (q34 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run i)))))))) (q35 : Rep q33.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2
                                (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run i)))))))) idxDec q34) => have q48 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
                                (Rep.reidx q10 q11) q21) q23) q30) q33 :); have q55 := (Rep.reidx (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j q12 q13 q21) q23) q30) q33 :); have q71 := (fun (q36 : Reidx q33.stage)
                                (q37 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))) (q38 : Rep q36.stage i q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
                                (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _
                                (@Rep.reidx _ q4 _ S _ q26 q30) q33) q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))) q41
                                (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q30) q33) q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run
                                (q30.run (q33.run (q36.run i)))))))) q43 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q30) q33) q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
                                (FintObj S) _ idxFin _ (fun i => q24 (q30.run (q33.run (q36.run i)))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q24 q25 q30) q33) q36) :); have q47 := (Transfer.Prog.models_push _
                                (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q46 _ A _ (fun i => q31 (q33.run (q36.run i))) q45 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q31 q32 q33) q36) :);
                                have q49 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q34 (q36.run i)) q41 (@Rep.reidx _ _ _ _ q34 q35 q36) :); have q50 := (Transfer.Prog.models_push _
                                (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q9 (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i))))))) q49 (Rep.reidx q48 q36) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q50 :); have q52 := (@Transfer.Prog.models_push q36.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2
                                (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q46 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
                                (MonoidAlgebra K G)) q46 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) A) (mask f) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run
                                (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))⟩, q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))⟩, q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run
                                (q36.run i)))))))⟩, q24 (q30.run (q33.run (q36.run i)))⟩, q31 (q33.run (q36.run i))⟩) (fun i => Matrix.diagonal fun i_1 => if q9 (q11.run (q21.run (q23.run (q30.run (q33.run
                                (q36.run i)))))) i_1 then 1 else 0) q47 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (A * mask f) _ (fun i => q31 (q33.run
                                (q36.run i)) * Matrix.diagonal fun i_1 => if q9 (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))) i_1 then 1 else 0) q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q52) :);
                                have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ q37 q53 q38 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q12 (q21.run (q23.run (q30.run (q33.run
                                (q36.run i)))))) q54 (Rep.reidx q55 q36) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q31 (q33.run (q36.run i))) q41
                                (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q31 q32 q33) q36) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ q37 q59 q38 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                ρ.1.1.2) S _ j _ (fun i => q12 (q21.run (q23.run (q30.run (q33.run (q36.run i)))))) q60 (Rep.reidx q55 q36) :); have q69 := (fun (q39 : ShelfModel.Sample → G) (q40 : Rep q36.stage g q39) =>
                                have q57 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q39 q56 q40 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (A * mask f) i j g) _ q57 :);
                                have q62 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q39 q61 q40 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j g) _ q62 :);
                                have q64 := (Transfer.tr_eq _ _ (coeff (A * mask f) i j g) (coeff A i j g) _ _ q58 q63 :); have q67 := (fun (q65 : ShelfModel.Sample) => q0 _ _ (q22 (q23.run (q30.run (q33.run (q36.run q65))))) (q24 (q30.run
                                (q33.run (q36.run q65)))) (q31 (q33.run (q36.run q65))) (q34 (q36.run q65)) (q37 q65) (q39 q65) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q64 q67) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q36.stage Type G) q69 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q30) q33) q71 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ q26 q30))) q73 :) :); (Transfer.discharge _ _
                                (opObj S K G) _ _ q29 q75 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _)
                                (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q3 q8) q11) q21))) q76 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q78 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q79 :) :); (Transfer.discharge _ _
                                (IPred S) _ _ q7 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
                              exact Transfer.doneClose _ _ q84); rename_i qc0; clear S qc0 coeff_mul_mask A f i j g h; intro S f j h capture A capture i g)
                        | (suffices q0 : ∀ {x13 : Type}, ∀ (x14 : x13 → Prop), ∀ (x15 : x13), (¬x14 x15) → ∀ (capture : Fintype x13), ∀ (x18 : Matrix x13 x13 (MonoidAlgebra K G)), ∀ (x19 : DecidableEq x13), ∀ (x20 : x13), ∀ (x21 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x18 (Matrix.diagonal fun i => if x14 i then 1 else 0) x20 x15)) x21) 0 from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3
                              let q4 := GermKit.U.standard Type
                              have q42 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A (mask f)
                              let q46 := HMatrix S S (MonoidAlgebra K G)
                              have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
                                have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q77 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage f q9) => have q75 := (fun
                                (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i))) (q13 : Rep q11.stage j q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q14
                                (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ f _ (fun i => q9 (q11.run i)) q15 (Rep.reidx q10 q11) :);
                                have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) f j) _ q17 :);
                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f j) _ (fun i => q9 (q11.run i) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.tr_readProp _
                                (fun ρ => ρ.2) _ _ q19 :); have q73 := (fun (q21 : Reidx q11.stage) (q22 : ∀ (i : ShelfModel.Sample), ¬q9 (q11.run (q21.run i)) (q12 (q21.run i))) => have q71 := (fun (q23 : Reidx q21.stage)
                                (q24 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q11.run (q21.run (q23.run i)))))) (q25 : Rep q23.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q11.run (q21.run
                                (q23.run i)))))) idxFin q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q21) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run
                                (q21.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run i))))) q27 q26 :);
                                have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q28 :); have q70 := (fun (q30 : Reidx q23.stage) (q31 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q11.run
                                (q21.run (q23.run (q30.run i)))))) (q2 (q8.run (q11.run (q21.run (q23.run (q30.run i)))))) (MonoidAlgebra K G)) (q32 : Rep q30.stage A q31) => have q68 := (fun (q33 : Reidx q30.stage)
                                (q34 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run i)))))))) (q35 : Rep q33.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2
                                (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run i)))))))) idxDec q34) => have q48 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
                                (Rep.reidx q10 q11) q21) q23) q30) q33 :); have q55 := (Rep.reidx (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j _ (@Rep.reidx _ S _ j q12 q13 q21) q23) q30) q33 :); have q66 := (fun (q36 : Reidx q33.stage)
                                (q37 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))) (q38 : Rep q36.stage i q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
                                (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _
                                (@Rep.reidx _ q4 _ S _ q26 q30) q33) q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))) q41
                                (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q30) q33) q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q21.run (q23.run
                                (q30.run (q33.run (q36.run i)))))))) q43 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q30) q33) q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
                                (FintObj S) _ idxFin _ (fun i => q24 (q30.run (q33.run (q36.run i)))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q24 q25 q30) q33) q36) :); have q47 := (Transfer.Prog.models_push _
                                (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q46 _ A _ (fun i => q31 (q33.run (q36.run i))) q45 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q31 q32 q33) q36) :);
                                have q49 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q34 (q36.run i)) q41 (@Rep.reidx _ _ _ _ q34 q35 q36) :); have q50 := (Transfer.Prog.models_push _
                                (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q9 (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i))))))) q49 (Rep.reidx q48 q36) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q50 :); have q52 := (@Transfer.Prog.models_push q36.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2
                                (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q46 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
                                (MonoidAlgebra K G)) q46 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) A) (mask f) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run
                                (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))⟩, q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))))⟩, q2 (q8.run (q11.run (q21.run (q23.run (q30.run (q33.run
                                (q36.run i)))))))⟩, q24 (q30.run (q33.run (q36.run i)))⟩, q31 (q33.run (q36.run i))⟩) (fun i => Matrix.diagonal fun i_1 => if q9 (q11.run (q21.run (q23.run (q30.run (q33.run
                                (q36.run i)))))) i_1 then 1 else 0) q47 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (A * mask f) _ (fun i => q31 (q33.run
                                (q36.run i)) * Matrix.diagonal fun i_1 => if q9 (q11.run (q21.run (q23.run (q30.run (q33.run (q36.run i)))))) i_1 then 1 else 0) q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q52) :);
                                have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ q37 q53 q38 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ (fun i => q12 (q21.run (q23.run (q30.run (q33.run
                                (q36.run i)))))) q54 (Rep.reidx q55 q36) :); have q64 := (fun (q39 : ShelfModel.Sample → G) (q40 : Rep q36.stage g q39) => have q57 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q39 q56 q40 :);
                                have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (A * mask f) i j g) _ q57 :); have q59 := (Transfer.tr_eq _ _ (coeff (A * mask f) i j g) _ _ _ q58 (@Transfer.tr_std q36.stage K 0) :);
                                have q62 := (fun (q60 : ShelfModel.Sample) => q0 _ _ (q22 (q23.run (q30.run (q33.run (q36.run q60))))) (q24 (q30.run (q33.run (q36.run q60)))) (q31 (q33.run (q36.run q60))) (q34 (q36.run q60)) (q37 q60)
                                (q39 q60) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q59 q62) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type G) q64 :) :); (Transfer.discharge _ _ _ _ _
                                (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q30) q33) q66 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _
                                (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ q26 q30))) q68 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q29 q70 :) :); (Transfer.discharge _ _ (FintObj S) _ _
                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q3 q8) q11) q21))) q71 :) :);
                                (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (j ∈ f) _ q20) q73 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q75 :) :); (Transfer.discharge _ _ (IPred S) _ _ q7 q77 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
                              exact Transfer.doneClose _ _ q80); rename_i qc0; clear S qc0 coeff_mul_mask A f i j g h; intro S f j h capture A capture i g)) <;> simp [Matrix.mul_diagonal, h]

theorem coeff_mask (f : IPred S) (i j : S) (g : Hy G) :
    (mask f : Op S K G).coeff i j g = if i = j ∧ 1 = g ∧ i ∈ f then 1 else 0 := by
  rw [← mul_one (mask f), coeff_mask_mul, coeff_one]
  by_cases h : i ∈ f <;> simp [h]

theorem mask_true : mask (S := S) (Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                         (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
                                         (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q8 :)
                                       exact Transfer.doneClose _ _ q10))) = (1 : Op S K G) := by
  (suffices q0 : ∀ {x7 : Type}, ∀ (capture : DecidableEq x7), @Eq (Matrix x7 x7 (MonoidAlgebra K G)) (@Matrix.diagonal x7 (MonoidAlgebra K G) _ _ (fun (i : x7) => @ite (MonoidAlgebra K G) ((fun x => True) i) (propDecidable ((fun x =>
     True) i)) 1 0)) (@OfNat.ofNat (Matrix x7 x7 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1 (Matrix x7 x7 (MonoidAlgebra K G)) (@Matrix.one x7 (MonoidAlgebra K G) _ (@MulZeroClass.toZero (MonoidAlgebra K G) (@instMulZeroClassOfSemiring
     (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne (MonoidAlgebra K G) (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G) (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G)
     (@Semiring.toNonAssocSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))))))) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q16 := fun (q7 : ShelfModel.Stage) => have q14 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 S q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7 Type Prop) :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) (fun i => ⟨PUnit.unit, q8 i⟩) q10 q12 :); (Transfer.doneBase q7 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q14 :)
      have q17 := Transfer.doneClose _ _ q16
      let q18 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) q17
      have q23 := @HMatrix.instOneElOfZero._proof_1 S (MonoidAlgebra K G) qi3 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q19 q6 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
        (IPred S) _ q18 _ (fun i x => True) q20 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q19) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q18) _ q21 :); have q24 := (Transfer.tr_eq _ _
        (mask q18) _ _ _ q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q20) :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q4.run q25)) (q5 q25) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q24 q26) :) :);
        (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
      exact Transfer.doneClose _ _ q32); rename_i qi3; clear S qi3 mask_true; intro S capture)
  simp

theorem mask_false : mask (S := S) (Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                          (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
                                          (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q8 :)
                                        exact Transfer.doneClose _ _ q10))) = (0 : Op S K G) := by
  (suffices q0 : ∀ {x7 : Type}, ∀ (capture : DecidableEq x7), @Eq (Matrix x7 x7 (MonoidAlgebra K G)) (@Matrix.diagonal x7 (MonoidAlgebra K G) _ _ (fun (i : x7) => @ite (MonoidAlgebra K G) ((fun x => False) i) (propDecidable ((fun x =>
     False) i)) 1 0)) (@OfNat.ofNat (Matrix x7 x7 (MonoidAlgebra K G)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x7 x7 (MonoidAlgebra K G)) (@Matrix.zero x7 x7 (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero
     (MonoidAlgebra K G) (@AddMonoid.toAddZeroClass (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid)))))) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q16 := fun (q7 : ShelfModel.Stage) => have q14 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 S q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7 Type Prop) :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) (fun i => ⟨PUnit.unit, q8 i⟩) q10 q12 :); (Transfer.doneBase q7 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q14 :)
      have q17 := Transfer.doneClose _ _ q16
      let q18 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (IPred S) q17
      have q23 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q19 q6 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
        (IPred S) _ q18 _ (fun i x => False) q20 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q19) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q18) _ q21 :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q19 (Rep.reidx q3 q4)) :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q4.run q25)) (q5 q25) :);
        have q27 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (mask q18) _ _ _ q22 q24) q26 :); (Transfer.doneBase q4.stage _ q27 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
      exact Transfer.doneClose _ _ q32); rename_i qi3; clear S qi3 mask_false; intro S capture)
  simp

theorem mask_mul (f g : IPred S) :
    mask f * mask g = (mask (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ i =>
      (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      (delta% ρ.2) → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) f) g) (IPred S) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                                   have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage f q8) =>
                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → Prop) (q15 : Rep q13.stage g q14) =>
                                   have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :);
                                   have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
                                   (IPred S) _ g _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :);
                                   have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ =>
                                   ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                   ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) f) g) (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8
                                   (q13.run i)⟩, q14 i⟩) q18 q20 :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _ (IPred S) _ _ q12 q22 :) :); (Transfer.discharge _ _ (IPred S) _ _ q6 q23 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
                                 exact Transfer.doneClose _ _ q26))) : Op S K G) := by
  (suffices q0 : ∀ {x9 : Type}, ∀ (capture : Fintype x9), ∀ (x11 : DecidableEq x9), ∀ (x12 : x9 → Prop), ∀ (x13 : x9 → Prop), @Eq (Matrix x9 x9 (MonoidAlgebra K G)) (@HMul.hMul (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix x9 x9
     (MonoidAlgebra K G)) (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x9 x9 x9 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring
     (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal fun i => if x12 i then 1 else 0) (Matrix.diagonal fun i => if x13 i then 1 else 0))
     (@Matrix.diagonal x9 (MonoidAlgebra K G) _ _ (fun (i : x9) => @ite (MonoidAlgebra K G) ((fun i => x12 i ∧ x13 i) i) (propDecidable ((fun i => x12 i ∧ x13 i) i)) 1 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q23 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (mask f) (mask g)
      let q32 := HMatrix S S (MonoidAlgebra K G)
      let q33 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
      let q37 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) f) g
      have q63 := fun (q38 : ShelfModel.Stage) => have q61 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 S q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q39 (@Transfer.Prog.models_empty q38) q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q41 (@Transfer.tr_std q38 Type Prop) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q60 := (fun
        (q44 : Reidx q38) (q45 : (i : ShelfModel.Sample) → q39 (q44.run i) → Prop) (q46 : Rep q44.stage f q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q39 (q44.run i))
        (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q47 (@Transfer.tr_std q44.stage Type Prop) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q59 := (fun (q50 : Reidx q44.stage) (q51 : (i : ShelfModel.Sample) → q39 (q44.run (q50.run i)) → Prop) (q52 : Rep q50.stage g q51) =>
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q39 (q44.run (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q40 q44) q50) :); have q54 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q45 (q50.run i)) q53 (Rep.reidx q46 q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ g _ q51 q54 q52 :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q53 (@Transfer.tr_std q50.stage Type Prop) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (@Transfer.Prog.fits q50.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) q37 (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q39 (q44.run (q50.run i))⟩, q45 (q50.run i)⟩, q51 i⟩) q55 q57 :);
        (Transfer.doneBase q50.stage _ q58 :) :); (Transfer.discharge _ _ (IPred S) _ _ q49 q59 :) :); (Transfer.discharge _ _ (IPred S) _ _ q43 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q61 :)
      have q64 := Transfer.doneClose _ _ q63
      let q65 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) q37 (IPred S) q64
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q77 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q75 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q8.run i)))) idxDec q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i)))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q11 (@Transfer.tr_std q8.stage Type Prop) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q74 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q14.run i))) → Prop) (q16 : Rep q14.stage f q15) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
        have q73 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q14.run (q20.run i)))) → Prop) (q22 : Rep q20.stage g q21) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q8) q14) q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q20.run i))))) q25 q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run
        (q14.run (q20.run i))))) q26 q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q8.run (q14.run (q20.run i)))) q27 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q6 q7 q8) q14) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q9 (q14.run (q20.run i))) q25 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q9 q10 q14) q20) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ (fun i => q15 (q20.run i)) q29 (Rep.reidx q16 q20) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@mask._proof_1 S K G qi1 qi2 qi3 f) _ q30 :); have q34 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q32 q33 (mask f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run (q20.run i))))⟩, q2 (q5.run (q8.run (q14.run (q20.run i))))⟩, q2 (q5.run (q8.run (q14.run (q20.run i))))⟩, q6 (q8.run (q14.run
        (q20.run i)))⟩) (fun i => Matrix.diagonal fun i_1 => if q15 (q20.run i) i_1 then 1 else 0) q28 q31 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 g) _
        (@Transfer.Prog.models_push _ _ _ _ _ g _ q21 q29 q22) :); have q36 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q32 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q32 q33 (mask f)) (mask g) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run (q20.run i))))⟩, q2 (q5.run (q8.run (q14.run (q20.run i))))⟩, q2 (q5.run (q8.run (q14.run (q20.run i))))⟩, q6 (q8.run (q14.run
        (q20.run i)))⟩, Matrix.diagonal fun i_1 => if q15 (q20.run i) i_1 then 1 else 0⟩) (fun i => Matrix.diagonal fun i_1 => if q21 i i_1 then 1 else 0) q34 q35 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
        (IPred S) _ q65 _ (fun i i_1 => q15 (q20.run i) i_1 ∧ q21 i i_1) q29 (@Transfer.Prog.rep_read _ _ _ _ q37 _ q64 _ (@Transfer.Prog.models_push _ _ _ _ _ g _ q21 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q25
        (Rep.reidx q16 q20)) q22)) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q65) _ q66 :); have q68 := (Transfer.tr_eq (opObj S K G) _ (mask f * mask g) (mask q65) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q36) q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => @q0 (q2 (q5.run (q8.run (q14.run (q20.run q69))))) (q6 (q8.run (q14.run (q20.run q69)))) (q9 (q14.run (q20.run q69))) (q15
        (q20.run q69)) (q21 q69) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q68 q71) :) :); (Transfer.discharge _ _ (IPred S) _ _ q19 q73 :) :); (Transfer.discharge _ _ (IPred S) _ _ q13 q74 :) :); (Transfer.discharge _ _
        (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q5))) q75 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); rename_i qc0; clear S qc0 mask_mul f g; intro S capture capture f g)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; by_cases h : f i <;> simp [h]

@[simp] theorem mask_idem (f : IPred S) :
    mask f * mask f = (mask f : Op S K G) := by
  rw [mask_mul]; congr 1; (suffices q0 : ∀ {S : Type} (f : S → Prop), (fun i => f i ∧ f i) = f from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := GermKit.U.standard Type
                              have q36 := fun (q11 : ShelfModel.Stage) => have q34 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q12
                                (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11 Type Prop) :);
                                have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q33 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → q12 (q17.run i) → Prop) (q19 : Rep q17.stage f q18) =>
                                have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                Type) q4 _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q17.stage Type Prop) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q32 := (fun (q23 : Reidx q17.stage)
                                (q24 : (i : ShelfModel.Sample) → q12 (q17.run (q23.run i)) → Prop) (q25 : Rep q23.stage f q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q12 (q17.run (q23.run i)))
                                (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q13 q17) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q18 (q23.run i)) q26
                                (Rep.reidx q19 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ q24 q27 q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i =>
                                Prop) q26 (@Transfer.tr_std q23.stage Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (@Transfer.Prog.fits q23.stage
                                ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
                                ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) f) f) (IPred S) (fun i =>
                                ⟨⟨⟨PUnit.unit, q12 (q17.run (q23.run i))⟩, q18 (q23.run i)⟩, q24 i⟩) q28 q30 :); (Transfer.doneBase q23.stage _ q31 :) :); (Transfer.discharge _ _ (IPred S) _ _ q22 q32 :) :); (Transfer.discharge _ _
                                (IPred S) _ _ q16 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q34 :)
                              have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
                                have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q44 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage f q9) =>
                                have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                ρ.2 → Prop) (IPred S) _ f _ q9 q37 q10 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ q9 q38 q10 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                (Transfer.doneClose _ _ q36) _ q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q8.run q41)) (q9 q41) :); have q43 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q40 q10) q42 :);
                                (Transfer.doneBase q8.stage _ q43 :) :); (Transfer.discharge _ _ (IPred S) _ _ q7 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
                              exact Transfer.doneClose _ _ q47); rename_i qc0; clear S qc0 mask_idem f; intro S f); simp

theorem mask_commute (f g : IPred S) :
    Commute (mask f) (mask g : Op S K G) := by
  show _ * _ = _ * _
  rw [mask_mul, mask_mul]
  congr 1; (suffices q0 : ∀ {S : Type} (f g : S → Prop), (fun i => f i ∧ g i) = fun i => g i ∧ f i from (by
               set_option backward.isDefEq.respectTransparency false in
               let q4 := GermKit.U.standard Type
               let q6 := fixed Prop
               have q43 := fun (q18 : ShelfModel.Stage) => have q41 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 S q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q19
                 (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q21 (@Transfer.tr_std q18 Type Prop) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 → ρ.2) _ _ q22 :); have q40 := (fun (q24 : Reidx q18) (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → Prop) (q26 : Rep q24.stage f q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
                 q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q27 (@Transfer.tr_std q24.stage Type Prop) :);
                 have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q39 := (fun (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → q19 (q24.run (q30.run i)) → Prop) (q32 : Rep q30.stage g q31) =>
                 have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q24.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q20 q24) q30) :); have q34 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q25 (q30.run i)) q33 (Rep.reidx q26 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ g _ q31 q34 q32 :);
                 have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q33 (@Transfer.tr_std q30.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                 have q38 := (@Transfer.Prog.fits q30.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Type) q4 Transfer.Prog.empty S) f) g) (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q19 (q24.run (q30.run i))⟩, q25 (q30.run i)⟩, q31 i⟩) q35 q37 :); (Transfer.doneBase q30.stage _ q38 :) :); (Transfer.discharge _ _
                 (IPred S) _ _ q29 q39 :) :); (Transfer.discharge _ _ (IPred S) _ _ q23 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q41 :)
               have q73 := fun (q48 : ShelfModel.Stage) => have q71 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q48 S q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q49
                 (@Transfer.Prog.models_empty q48) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q51 (@Transfer.tr_std q48 Type Prop) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 → ρ.2) _ _ q52 :); have q70 := (fun (q54 : Reidx q48) (q55 : (i : ShelfModel.Sample) → q49 (q54.run i) → Prop) (q56 : Rep q54.stage g q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
                 q49 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q50 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q57 (@Transfer.tr_std q54.stage Type Prop) :);
                 have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q69 := (fun (q60 : Reidx q54.stage) (q61 : (i : ShelfModel.Sample) → q49 (q54.run (q60.run i)) → Prop) (q62 : Rep q60.stage f q61) =>
                 have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q49 (q54.run (q60.run i))) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx (Rep.reidx q50 q54) q60) :); have q64 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.2 → Prop) (IPred S) _ g _ (fun i => q55 (q60.run i)) q63 (Rep.reidx q56 q60) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ f _ q61 q64 q62 :);
                 have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q63 (@Transfer.tr_std q60.stage Type Prop) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :);
                 have q68 := (@Transfer.Prog.fits q60.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Type) q4 Transfer.Prog.empty S) g) f) (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q49 (q54.run (q60.run i))⟩, q55 (q60.run i)⟩, q61 i⟩) q65 q67 :); (Transfer.doneBase q60.stage _ q68 :) :); (Transfer.discharge _ _
                 (IPred S) _ _ q59 q69 :) :); (Transfer.discharge _ _ (IPred S) _ _ q53 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) Type) q71 :)
               have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q80 := (fun
                 (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run i))
                 (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Prop) q12 (@Transfer.tr_std q9.stage Type Prop) :);
                 have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q79 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → Prop) (q17 : Rep q15.stage g q16) =>
                 have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q45 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q10 (q15.run i)) q44 (Rep.reidx q11 q15) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ g _ q16 q45 q17 :);
                 have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q46 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _
                 (@Transfer.Prog.models_push _ _ _ _ _ g _ q16 q44 q17) (Rep.reidx q11 q15)) :); have q77 := (fun (q75 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run q75))) (q10 (q15.run q75)) (q16 q75) :);
                 have q78 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q47 q74) q77 :); (Transfer.doneBase q15.stage _ q78 :) :); (Transfer.discharge _ _ (IPred S) _ _ q14 q79 :) :); (Transfer.discharge _ _
                 (IPred S) _ _ q8 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :)
               exact Transfer.doneClose _ _ q83); rename_i qc0; clear S qc0 mask_commute f g; intro S f g); simp [and_comm]

theorem coeff_ofMatrix (M : HMatrix S S K) (i j : S) (g : Hy G) :
    (ofMatrix M).coeff i j g = if 1 = g then M i j else 0 := by
  split_ifs with h <;> (first
                        | (suffices q0 : ∀ (g : G), 1 = g → ∀ {S : Type} (M : Matrix S S K) (i j : S), DFunLike.coe (Matrix.map M (MonoidAlgebra.single 1) i j).coeff g = M i j from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 _
                              have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → G) (q3 : Rep q1 g q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q1 G 1) q3 :); have q47 := (fun
                                (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), 1 = q2 (q5.run i)) => have q45 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage S q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q7 q9 q8 :);
                                have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q10 :); have q43 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Matrix (q7 (q12.run i)) (q7 (q12.run i)) K)
                                (q14 : Rep q12.stage M q13) => have q41 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q7 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) => have q39 := (fun (q18 : Reidx q15.stage)
                                (q19 : (i : ShelfModel.Sample) → q7 (q12.run (q15.run (q18.run i)))) (q20 : Rep q18.stage j q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q7
                                (q12.run (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q15) q18) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@ofMatrix._proof_1 S K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q21 (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q13 q14 q15) q18)) :); have q23 := (@Transfer.Prog.models_push q18.stage
                                ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (ofMatrix M) (fun i =>
                                ⟨PUnit.unit, q7 (q12.run (q15.run (q18.run i)))⟩) (fun i => Matrix.map (q13 (q15.run (q18.run i))) (MonoidAlgebra.single 1)) q21 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _
                                (fun i => q16 (q18.run i)) q23 (Rep.reidx q17 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q19 q24 q20 :); have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
                                (Rep.reidx q3 q5) q12) q15) q18 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ (fun i => q2 (q5.run (q12.run (q15.run (q18.run i))))) q25 q26 :);
                                have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (ofMatrix M) i j g) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q7
                                (q12.run (q15.run (q18.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q15) q18) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 K) (HMatrix S S K) _ M _ (fun i => q13 (q15.run
                                (q18.run i))) q29 (Rep.reidx (@Rep.reidx _ _ _ M q13 q14 q15) q18) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q16 (q18.run i)) q30 (Rep.reidx q17 q18) :);
                                have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q19 q31 q20 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 S S K M i j) _ q32 :);
                                have q34 := (Transfer.tr_eq _ _ (coeff (ofMatrix M) i j g) (HMatrix.entry M i j) _ _ q28 q33 :); have q37 := (fun (q35 : ShelfModel.Sample) => @q0 _ (q6 (q12.run (q15.run (q18.run q35)))) (q7 (q12.run
                                (q15.run (q18.run q35)))) (q13 (q15.run (q18.run q35))) (q16 (q18.run q35)) (q19 q35) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q34 q37) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                (Rep.reidx q8 q12) q15) q39 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q8 q12) q41 :) :); (Transfer.discharge _ _ (HMatrix S S K) _ _ q11 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q5.stage (Type 1) Type) q45 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type G) q48 :)
                              exact Transfer.doneClose _ _ q50); rename_i qc0; clear S qc0 coeff_ofMatrix M i j g h; intro g h S M i j)
                        | (suffices q0 : ∀ (g : G), ¬1 = g → ∀ {S : Type} (M : Matrix S S K) (i j : S), DFunLike.coe (Matrix.map M (MonoidAlgebra.single 1) i j).coeff g = 0 from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 _
                              have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → G) (q3 : Rep q1 g q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q1 G 1) q3 :); have q42 := (fun
                                (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), ¬1 = q2 (q5.run i)) => have q40 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage S q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ S _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q7 q9 q8 :);
                                have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q10 :); have q38 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Matrix (q7 (q12.run i)) (q7 (q12.run i)) K)
                                (q14 : Rep q12.stage M q13) => have q36 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q7 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) => have q34 := (fun (q18 : Reidx q15.stage)
                                (q19 : (i : ShelfModel.Sample) → q7 (q12.run (q15.run (q18.run i)))) (q20 : Rep q18.stage j q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q7
                                (q12.run (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q15) q18) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@ofMatrix._proof_1 S K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q21 (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q13 q14 q15) q18)) :); have q23 := (@Transfer.Prog.models_push q18.stage
                                ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (ofMatrix M) (fun i =>
                                ⟨PUnit.unit, q7 (q12.run (q15.run (q18.run i)))⟩) (fun i => Matrix.map (q13 (q15.run (q18.run i))) (MonoidAlgebra.single 1)) q21 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _
                                (fun i => q16 (q18.run i)) q23 (Rep.reidx q17 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q19 q24 q20 :); have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
                                (Rep.reidx q3 q5) q12) q15) q18 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ (fun i => q2 (q5.run (q12.run (q15.run (q18.run i))))) q25 q26 :);
                                have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (ofMatrix M) i j g) _ q27 :); have q29 := (Transfer.tr_eq _ _ (coeff (ofMatrix M) i j g) _ _ _ q28 (@Transfer.tr_std q18.stage K 0) :);
                                have q32 := (fun (q30 : ShelfModel.Sample) => @q0 _ (q6 (q12.run (q15.run (q18.run q30)))) (q7 (q12.run (q15.run (q18.run q30)))) (q13 (q15.run (q18.run q30))) (q16 (q18.run q30)) (q19 q30) :);
                                (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q8 q12) q15) q34 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q8 q12) q36 :) :);
                                (Transfer.discharge _ _ (HMatrix S S K) _ _ q11 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q40 :) :); (Transfer.dischargeProof _ _ _ h _
                                (Transfer.tr_not _ _ q4) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type G) q44 :)
                              exact Transfer.doneClose _ _ q46); rename_i qc0; clear S qc0 coeff_ofMatrix M i j g h; intro g h S M i j)) <;> simp [h]

@[simp] theorem ofMatrix_zero : ofMatrix (0 : HMatrix S S K) = (0 : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_ofMatrix]

@[simp] theorem ofMatrix_one : ofMatrix (1 : HMatrix S S K) = (1 : Op S K G) := by
  (suffices q0 : ∀ {x7 : Type}, ∀ (capture : DecidableEq x7), @Eq (Matrix x7 x7 (MonoidAlgebra K G)) (Matrix.map 1 (MonoidAlgebra.single 1)) (@OfNat.ofNat (Matrix x7 x7 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1 (Matrix x7 x7
     (MonoidAlgebra K G)) (@Matrix.one x7 (MonoidAlgebra K G) _ (@MulZeroClass.toZero (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne (MonoidAlgebra K G)
     (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G) (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))))))) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @HMatrix.instOneElOfZero._proof_1 S K qi3 instMulZeroClassOfSemiring.toZero qi1.toDivisionRing.toAddGroupWithOne.toOne
      have q12 := @HMatrix.instOneElOfZero._proof_1 S (MonoidAlgebra K G) qi3 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q7 q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 K) (HMatrix S S K) _ 1 _ (fun i => 1) q7 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q9) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 1) _ q10 :); have q13 := (Transfer.tr_eq _ _
        (ofMatrix 1) _ _ _ q11 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q9) :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 (q4.run q14)) (q5 q14) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q13 q15) :) :);
        (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
      exact Transfer.doneClose _ _ q21); rename_i qi3; clear S qi3 ofMatrix_one; intro S capture)
  apply Matrix.ext; intro i j; by_cases h : i = j
  · subst j; simp [MonoidAlgebra.one_def]
  · simp [h]

theorem ofMatrix_add (M N : HMatrix S S K) :
    ofMatrix (M+N) = (ofMatrix M + ofMatrix N : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_ofMatrix, ite_add_ite]

theorem ofMatrix_mul (M N : HMatrix S S K) :
    ofMatrix (M*N) = (ofMatrix M * ofMatrix N : Op S K G) := by
  (suffices q0 : ∀ {x9 : Type}, ∀ (capture : Fintype x9), ∀ (x11 : Matrix x9 x9 K), ∀ (x12 : Matrix x9 x9 K), @Eq (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix.map (x11 * x12) (MonoidAlgebra.single 1)) (@HMul.hMul (Matrix x9 x9
     (MonoidAlgebra K G)) (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x9 x9 x9 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
     (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.map x11 (MonoidAlgebra.single 1)) (Matrix.map x12
     (MonoidAlgebra.single 1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q14 := HMatrix S S K
      have q22 := @HMatrix.mul._proof_1 S S S K Field.toSemifield.toDivisionSemiring.toSemiring qi3 M N
      have q30 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (ofMatrix M) (ofMatrix N)
      let q32 := HMatrix S S (MonoidAlgebra K G)
      let q33 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q44 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q9 :);
        have q43 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) K) (q13 : Rep q11.stage M q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run i))) q15 (Rep.reidx
        (Rep.reidx q3 q5) q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q16 :); have q42 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q18.run i)))) (q2
        (q5.run (q11.run (q18.run i)))) K) (q20 : Rep q18.stage N q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q11) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run (q18.run i))) q24 (Rep.reidx (Rep.reidx q7 q11) q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) q14 _ M _ (fun i => q12
        (q18.run i)) q25 (Rep.reidx q13 q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 K) q14 _ N _ q19 q26 q20 :); have q28 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 K) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (M * N) (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q18.run i)))⟩) (fun i => q12 (q18.run i) * q19 i) q21
        (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q27) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 (M * N)) _ q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 M) _
        (@Transfer.Prog.models_push _ _ _ q14 _ M _ _ q21 (Rep.reidx q13 q18)) :); have q34 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q32 q33 (ofMatrix M) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q18.run i)))⟩, q2 (q5.run (q11.run (q18.run i)))⟩, q2 (q5.run (q11.run (q18.run i)))⟩, q6 (q11.run (q18.run i))⟩) (fun i => Matrix.map (q12
        (q18.run i)) (MonoidAlgebra.single 1)) q25 q31 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 N) _ (@Transfer.Prog.models_push _ _ _ q14 _ N _ q19 q21 q20) :);
        have q36 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q32 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q32 q33 (ofMatrix M)) (ofMatrix N) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q18.run i)))⟩, q2 (q5.run (q11.run (q18.run i)))⟩, q2 (q5.run (q11.run (q18.run i)))⟩, q6 (q11.run (q18.run i))⟩, Matrix.map (q12 (q18.run i)) (MonoidAlgebra.single 1)⟩) (fun i => Matrix.map
        (q19 i) (MonoidAlgebra.single 1)) q34 q35 :); have q37 := (Transfer.tr_eq _ _ (ofMatrix (M * N)) (ofMatrix M * ofMatrix N) _ _ q29 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36) :); have q40 := (fun (q38 : ShelfModel.Sample) => @q0
        (q2 (q5.run (q11.run (q18.run q38)))) (q6 (q11.run (q18.run q38))) (q12 (q18.run q38)) (q19 q38) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q37 q40) :) :); (Transfer.discharge _ _ q14 _ _ q17 q42 :) :);
        (Transfer.discharge _ _ q14 _ _ q10 q43 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
      exact Transfer.doneClose _ _ q48); rename_i qc0; clear S qc0 ofMatrix_mul M N; intro S capture M N)
  exact Matrix.map_mul (f := MonoidAlgebra.singleOneRingHom)

theorem ofMatrix_commute (M : HMatrix S S K) (g : G) :
    Commute (ofMatrix M) (gate g) := by
  show _ * _ = _ * _
  (suffices q0 : ∀ {x9 : Type}, ∀ (capture : Fintype x9), ∀ (x11 : Matrix x9 x9 K), ∀ (x12 : DecidableEq x9), @Eq (Matrix x9 x9 (MonoidAlgebra K G)) (@HMul.hMul (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix x9 x9 (MonoidAlgebra K G))
     (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x9 x9 x9 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _)))
     (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.map x11 (MonoidAlgebra.single 1)) (Matrix.diagonal fun x => MonoidAlgebra.single g 1)) (@HMul.hMul (Matrix x9 x9 (MonoidAlgebra K G))
     (Matrix x9 x9 (MonoidAlgebra K G)) (Matrix x9 x9 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x9 x9 x9 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G)
     (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (Matrix.diagonal fun x => MonoidAlgebra.single g 1) (Matrix.map x11 (MonoidAlgebra.single 1))) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q17 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (ofMatrix M) (gate g)
      let q23 := HMatrix S S (MonoidAlgebra K G)
      let q24 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
      have q29 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (gate g) (ofMatrix M)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q40 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q9 :);
        have q38 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) K) (q13 : Rep q11.stage M q12) => have q36 := (fun (q14 : Reidx q11.stage)
        (q15 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q11.run (q14.run i))))) (q16 : Rep q14.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q11.run (q14.run i))))) idxDec q15) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run i)))) q18 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run
        (q14.run i))) q20 (Rep.reidx (Rep.reidx q7 q11) q14) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q18 (@Rep.reidx _ _ _ M q12 q13 q14)) :);
        have q25 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 q24 (ofMatrix M) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
        (q5.run (q11.run (q14.run i)))⟩, q2 (q5.run (q11.run (q14.run i)))⟩, q2 (q5.run (q11.run (q14.run i)))⟩, q6 (q11.run (q14.run i))⟩) (fun i => Matrix.map (q12 (q14.run i)) (MonoidAlgebra.single 1)) q21 q22 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q15 q18 q16 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q26 :);
        have q28 := (@Transfer.Prog.models_push q14.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q23 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q23 q24 (ofMatrix M)) (gate g) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q14.run i)))⟩, q2 (q5.run (q11.run (q14.run i)))⟩, q2 (q5.run (q11.run (q14.run i)))⟩, q6 (q11.run (q14.run i))⟩, Matrix.map (q12 (q14.run i)) (MonoidAlgebra.single 1)⟩) (fun i =>
        Matrix.diagonal fun x => MonoidAlgebra.single g 1) q25 q27 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q29 _ (@Transfer.Prog.models_push _ _ _ q23 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q23 q24 _ _ _ q21 q27) q22) :);
        have q31 := (Transfer.tr_eq (opObj S K G) _ (ofMatrix M * gate g) (gate g * ofMatrix M) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q28) q30 :); have q34 := (fun (q32 : ShelfModel.Sample) => @q0 (q2 (q5.run (q11.run (q14.run q32))))
        (q6 (q11.run (q14.run q32))) (q12 (q14.run q32)) (q15 q32) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q31 q34) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q5) q11))) q36 :) :); (Transfer.discharge _ _ (HMatrix S S K) _ _ q10 q38 :) :); (Transfer.discharge _ _
        (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
      exact Transfer.doneClose _ _ q44); rename_i qc0; clear S qc0 ofMatrix_commute M; intro S capture M capture)
  apply Matrix.ext; intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact MonoidAlgebra.single_one_comm ..

theorem matrix_apply (A : Op S K G) (i j : S) : A.matrix i j = A.coeff i j 1 := by
  (suffices q0 : ∀ {S : Type} (A : Matrix S S (MonoidAlgebra K G)) (i j : S), Matrix.map A (fun a => DFunLike.coe a.coeff 1) i j = DFunLike.coe (A i j).coeff 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q37 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q35 := (fun (q10 : Reidx q7.stage)
        (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q33 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run i)))) (q15 : Rep q13.stage j q14) =>
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx q3 q7) q10) q13)) (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q10) q13)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q7.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q7.run (q10.run (q13.run i)))) q17 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) :); have q19 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 K) (HMatrix S S K)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) (matrix A) (fun i => ⟨⟨PUnit.unit, q2 (q7.run
        (q10.run (q13.run i)))⟩, q2 (q7.run (q10.run (q13.run i)))⟩) (fun i => Matrix.map (q8 (q10.run (q13.run i))) fun a => DFunLike.coe a.coeff 1) q18 q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i =>
        q11 (q13.run i)) q19 (Rep.reidx q12 q13) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q20 q15 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 S S K (matrix A) i j) _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q10.run (q13.run i))) q17 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q8 q9 q10) q13) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q11 (q13.run i)) q23 (Rep.reidx q12 q13) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q14 q24 q15 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q13.stage G 1) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A i j 1) _ q26 :);
        have q28 := (Transfer.tr_eq _ _ (HMatrix.entry (matrix A) i j) (coeff A i j 1) _ _ q22 q27 :); have q31 := (fun (q29 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run (q13.run q29)))) (q8 (q10.run (q13.run q29))) (q11 (q13.run q29))
        (q14 q29) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q33 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q35 :) :);
        (Transfer.discharge _ _ (opObj S K G) _ _ q6 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
      exact Transfer.doneClose _ _ q40); rename_i qc0; clear S qc0 matrix_apply A i j; intro S A i j); rfl

@[simp] theorem matrix_ofMatrix (M : HMatrix S S K) : (ofMatrix (G := G) M).matrix = M :=
  HMatrix.ext fun _ _ => by simp [matrix_apply, coeff_ofMatrix]

end OAI.NumberTheory.ShaFiniteness.Op
