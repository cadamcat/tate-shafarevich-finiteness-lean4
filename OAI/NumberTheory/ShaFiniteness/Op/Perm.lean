-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.RankCircuits.HPerm

/-!
# Spectator permutation operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

open Classical
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

/-- Permutation matrix (pushforward convention). -/
def perm (π : HPerm S) : Op S K G :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) × DecidableEq (delta% (delta% ρ.1).2)) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G))
    (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) × DecidableEq (delta% (delta% ρ.1).2)) => @DFunLike.coe (((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → MonoidAlgebra K G) ≃ Matrix
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G)) ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → MonoidAlgebra K G) (fun x => Matrix (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G)) _ Matrix.of (fun (i : (delta% (delta% (delta% ρ.1).1).2)) => fun (j : (delta% (delta% (delta% ρ.1).1).2)) => @ite (MonoidAlgebra K G) (i = DFunLike.coe (delta% (delta% ρ.1).2) j)
    ((delta% ρ.2) i (DFunLike.coe (delta% (delta% ρ.1).2) j)) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => DecidableEq (delta% (delta% ρ.1).2)) (DecEqObj S) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) ≃ (delta% ρ.2)) (HPerm S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) π) idxDec) (opObj S K G) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) ≃ q2 (q4.run (q10.run i))) (q12 : Rep q10.stage π q11) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ π _ q11 q13 q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q10.run i)) q14
         (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :); have q17 := (Transfer.Prog.rep_readType _
         (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))
         (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → MonoidAlgebra K G) ≃ Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (ρ.1.1.2 → ρ.1.1.2 → MonoidAlgebra K G)
         (fun x => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) _ Matrix.of (fun (i : ρ.1.1.2) => fun (j : ρ.1.1.2) => @ite (MonoidAlgebra K G) (i = DFunLike.coe ρ.1.2 j) (ρ.2 i (DFunLike.coe ρ.1.2 j)) 1 0)) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) π) idxDec) (opObj S K G) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q11 i⟩, q5 (q10.run i)⟩) q15 q17 :); (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _
         (HPerm S) _ _ q9 q19 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

theorem coeff_perm_mul (π : HPerm S) (A : Op S K G) (i j : S) (g : Hy G) :
    (perm π * A).coeff i j g = A.coeff (π⁻¹ i) j g := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : x12 ≃ x12), ∀ (x15 : DecidableEq x12), ∀ (x16 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x17 : x12), ∀ (x18 : x12), ∀ (x19 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x =>
     K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (DFunLike.coe Matrix.of fun i j =>
     if i = DFunLike.coe x14 j then 1 else 0) x16 x17 x18)) x19) (DFunLike.coe (x16 (DFunLike.coe (Equiv.symm x14) x17) x18).coeff x19) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      let q22 := opObj S K G
      have q32 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (perm π) A
      have q61 := fun (q38 : ShelfModel.Stage) => have q59 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 S q39) => have q57 := (fun (q41 : Reidx q38) (q42 : (i : ShelfModel.Sample) → DecidableEq (q39 (q41.run i)))
        (q43 : Rep q41.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q39 (q41.run i))) idxDec q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q39
        (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q40 q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q39 (q41.run i)) q44 (Rep.reidx q40 q41) :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q45 :); have q56 := (fun (q47 : Reidx q41.stage) (q48 : (i : ShelfModel.Sample) → q39 (q41.run (q47.run i)) ≃ q39 (q41.run (q47.run i)))
        (q49 : Rep q47.stage π q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q39 (q41.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx
        (Rep.reidx q40 q41) q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ π _ q48 q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q42
        (q47.run i)) q51 (Rep.reidx q43 q47) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q39 (q41.run (q47.run i))) q50 (Rep.reidx (Rep.reidx q40 q41) q47) :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q53 :); have q55 := (@Transfer.Prog.fits q47.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → MonoidAlgebra K G) ≃ Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))
        (ρ.1.1.2 → ρ.1.1.2 → MonoidAlgebra K G) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) _ Matrix.of (fun (x16 : ρ.1.1.2) => fun (x17 : ρ.1.1.2) => @ite (MonoidAlgebra K G) (x16 = DFunLike.coe ρ.1.2 x17) (ρ.2 x16
        (DFunLike.coe ρ.1.2 x17)) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) π) idxDec) q22 (fun i => ⟨⟨⟨PUnit.unit, q39 (q41.run (q47.run i))⟩, q48 i⟩, q42 (q47.run i)⟩) q52 q54 :);
        (Transfer.doneBase q47.stage _ q55 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q46 q56 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q38 _ _ _ _ (@Transfer.Prog.models_push q38
        (PUnit.{1}) _ _ _ S _ q39 (@Transfer.Prog.models_empty q38) q40)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q59 :)
      have q73 := @coeff._proof_1 S K G qi1 A (HEquiv.eval π⁻¹ i) j g
      have q102 := fun (q1 : ShelfModel.Stage) => have q100 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q98 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q97 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) ≃ q2 (q4.run (q10.run i))) (q12 : Rep q10.stage π q11) =>
        have q95 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q10.run (q13.run i))))) (q15 : Rep q13.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q10.run
        (q13.run i))))) idxDec q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run i)))) q16 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :);
        have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q17 :); have q94 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run (q13.run (q19.run i))))) (q2
        (q4.run (q10.run (q13.run (q19.run i))))) (MonoidAlgebra K G)) (q21 : Rep q19.stage A q20) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) q19 :); have q93 := (fun (q24 : Reidx q19.stage)
        (q25 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run (q19.run (q24.run i)))))) (q26 : Rep q24.stage i q25) => have q36 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q5 q6 q10) q13) q19) q24 :); have q91 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))) (q29 : Rep q27.stage j q28) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ S _
        (@Rep.reidx _ _ _ S _ q23 q24) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))) q33 (Rep.reidx
        (@Rep.reidx _ _ _ S _ q23 q24) q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))) q34 (Rep.reidx
        (@Rep.reidx _ _ _ S _ q23 q24) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q13.run (q19.run (q24.run (q27.run i)))))) q35 (Rep.reidx q36 q27) :);
        have q62 := (Rep.reidx (@Rep.reidx _ _ _ π _ (@Rep.reidx _ _ _ π _ (@Rep.reidx _ _ _ π q11 q12 q13) q19) q24) q27 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ π _ (fun i => q11 (q13.run (q19.run
        (q24.run (q27.run i))))) q33 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q14 (q19.run (q24.run (q27.run i)))) q63 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q14 q15 q19) q24) q27) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q64 :); have q66 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) (perm π) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q19.run (q24.run
        (q27.run i))))))⟩, q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))⟩, q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))⟩, q5 (q10.run (q13.run (q19.run (q24.run (q27.run i)))))⟩) (fun i =>
        DFunLike.coe Matrix.of fun i_1 j => if i_1 = DFunLike.coe (q11 (q13.run (q19.run (q24.run (q27.run i))))) j then 1 else 0) q37 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))
        (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q20 (q24.run (q27.run i))) q66 (@Rep.reidx _ q22 _ A _ (@Rep.reidx _ q22 _ A q20 q21 q24) q27) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q22 _ (perm π * A) _ (fun i => (DFunLike.coe Matrix.of fun i_1 j => if i_1 = DFunLike.coe (q11 (q13.run (q19.run (q24.run (q27.run i))))) j then 1 else 0) * q20 (q24.run (q27.run i))) q33
        (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q67) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q25 (q27.run i)) q68 (@Rep.reidx _ S _ i q25 q26 q27) :); have q70 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) S _ j _ q28 q69 q29 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@hsymm._proof_1 S S π) _ (@Transfer.Prog.models_push _ _ _ _ _ π _ _ q34 q62) :); have q75 := (@Transfer.Prog.models_push q27.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv S S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) S) (π⁻¹) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))⟩, q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run i))))))⟩) (fun i =>
        Equiv.symm (q11 (q13.run (q19.run (q24.run (q27.run i)))))) q34 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ (fun i => q25 (q27.run i)) q75 (@Rep.reidx _ S _ i q25 q26 q27) :);
        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 S S (π⁻¹) i) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q22 _ A _ (fun i => q20 (q24.run (q27.run i))) q33
        (@Rep.reidx _ q22 _ A _ (@Rep.reidx _ q22 _ A q20 q21 q24) q27) :); have q79 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ρ.1.2) S (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (HEquiv.eval π⁻¹ i) (fun i => ⟨⟨PUnit.unit, q2 (q4.run
        (q10.run (q13.run (q19.run (q24.run (q27.run i))))))⟩, q20 (q24.run (q27.run i))⟩) (fun i => DFunLike.coe (Equiv.symm (q11 (q13.run (q19.run (q24.run (q27.run i)))))) (q25 (q27.run i))) q78 q77 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q28 q79 q29 :); have q89 := (fun (q30 : ShelfModel.Sample → G) (q31 : Rep q27.stage g q30) => have q71 := (Transfer.Prog.models_push _ (fun ρ => G)
        (fixed G) _ g _ q30 q70 q31 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (perm π * A) i j g) _ q71 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q30 q80 q31 :);
        have q82 := (Transfer.tr_eq _ _ (coeff (perm π * A) i j g) (coeff A (HEquiv.eval π⁻¹ i) j g) _ _ q72 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q81) :);
        have q87 : (∀ (q83 : ShelfModel.Sample), Eq (α := K) (DFunLike.coe (β := fun (x : G) => K) (HMul.hMul (α := Matrix (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (q2 (q4.run (q10.run (q13.run (q19.run (q24.run
          (q27.run q83))))))) (MonoidAlgebra K G)) (β := Matrix (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (MonoidAlgebra K G)) (DFunLike.coe
          (F := (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83)))))) → q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83)))))) → MonoidAlgebra K G) ≃ Matrix (q2 (q4.run (q10.run (q13.run (q19.run (q24.run
          (q27.run q83))))))) (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (MonoidAlgebra K G)) (β := fun (x : q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83)))))) → q2 (q4.run (q10.run (q13.run (q19.run
          (q24.run (q27.run q83)))))) → MonoidAlgebra K G) => Matrix (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (MonoidAlgebra K G)) Matrix.of fun
          (i j : q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) => if i = DFunLike.coe (F := q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83)))))) ≃ q2 (q4.run (q10.run (q13.run (q19.run (q24.run
          (q27.run q83))))))) (β := fun (x : q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) => q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (q11 (q13.run (q19.run (q24.run
          (q27.run q83))))) j then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0) : Matrix (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83)))))))
          (MonoidAlgebra K G)) (q20 (q24.run (q27.run q83))) (q25 (q27.run q83)) (q28 q83)).coeff (q30 q83) : K) (DFunLike.coe (β := fun (x : G) => K) (q20 (q24.run (q27.run q83)) (DFunLike.coe (F := q2 (q4.run (q10.run (q13.run (q19.run
          (q24.run (q27.run q83)))))) ≃ q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) (β := fun (x : q2 (q4.run (q10.run (q13.run (q19.run (q24.run (q27.run q83))))))) => q2 (q4.run (q10.run (q13.run (q19.run (q24.run
          (q27.run q83))))))) (Equiv.symm (q11 (q13.run (q19.run (q24.run (q27.run q83)))))) (q25 (q27.run q83))) (q28 q83)).coeff (q30 q83) : K)) := (fun (q83 : ShelfModel.Sample) => let q84 := (q19.run (q24.run (q27.run q83)) :);
        let q85 := (q10.run (q13.run q84) :); (@q0 (q2 (q4.run q85)) (q5 q85) (q11 (q13.run q84)) (q14 q84) (q20 (q24.run (q27.run q83))) (q25 (q27.run q83)) (q28 q83) (q30 q83) :) :); (Transfer.doneBase q27.stage _
        (Transfer.finish _ _ q82 q87) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type G) q89 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ _ _ S _ q23 q24) q91 :) :);
        (Transfer.discharge _ _ _ _ _ q23 q93 :) :); (Transfer.discharge _ _ q22 _ _ q18 q94 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx q3 q4) q10))) q95 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q9 q97 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q100 :)
      exact Transfer.doneClose _ _ q102); rename_i qi3; clear S qi3 coeff_perm_mul π A i j g; intro S capture π capture A i j g)
  simp [Matrix.mul_apply, ← Equiv.symm_apply_eq]

theorem coeff_mul_perm (π : HPerm S) (A : Op S K G) (i j : S) (g : Hy G) :
    (A * perm π).coeff i j g = A.coeff i (π j) g := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : Fintype x12), ∀ (x14 : Matrix x12 x12 (MonoidAlgebra K G)), ∀ (x15 : x12 ≃ x12), ∀ (x16 : DecidableEq x12), ∀ (x17 : x12), ∀ (x18 : x12), ∀ (x19 : G), @Eq K (@DFunLike.coe (G →₀ K) G (fun x =>
     K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) x14 (DFunLike.coe Matrix.of fun i j =>
     if i = DFunLike.coe x15 j then 1 else 0) x17 x18)) x19) (DFunLike.coe (x14 x17 (DFunLike.coe x15 x18)).coeff x19) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      let q13 := opObj S K G
      have q32 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A (perm π)
      have q63 := fun (q40 : ShelfModel.Stage) => have q61 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q40 S q41) => have q59 := (fun (q43 : Reidx q40) (q44 : (i : ShelfModel.Sample) → DecidableEq (q41 (q43.run i)))
        (q45 : Rep q43.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q41 (q43.run i))) idxDec q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q41
        (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q42 q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q41 (q43.run i)) q46 (Rep.reidx q42 q43) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q47 :); have q58 := (fun (q49 : Reidx q43.stage) (q50 : (i : ShelfModel.Sample) → q41 (q43.run (q49.run i)) ≃ q41 (q43.run (q49.run i)))
        (q51 : Rep q49.stage π q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q41 (q43.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx
        (Rep.reidx q42 q43) q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ π _ q50 q52 q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q44
        (q49.run i)) q53 (Rep.reidx q45 q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q41 (q43.run (q49.run i))) q52 (Rep.reidx (Rep.reidx q42 q43) q49) :);
        have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q55 :); have q57 := (@Transfer.Prog.fits q49.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → MonoidAlgebra K G) ≃ Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))
        (ρ.1.1.2 → ρ.1.1.2 → MonoidAlgebra K G) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) _ Matrix.of (fun (x16 : ρ.1.1.2) => fun (x17 : ρ.1.1.2) => @ite (MonoidAlgebra K G) (x16 = DFunLike.coe ρ.1.2 x17) (ρ.2 x16
        (DFunLike.coe ρ.1.2 x17)) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) π) idxDec) q13 (fun i => ⟨⟨⟨PUnit.unit, q41 (q43.run (q49.run i))⟩, q50 i⟩, q44 (q49.run i)⟩) q54 q56 :);
        (Transfer.doneBase q49.stage _ q57 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q48 q58 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q40 _ _ _ _ (@Transfer.Prog.models_push q40
        (PUnit.{1}) _ _ _ S _ q41 (@Transfer.Prog.models_empty q40) q42)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 1) Type) q61 :)
      have q73 := @coeff._proof_1 S K G qi1 A i (HEquiv.eval π j) g
      have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q97 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q8 :); have q96 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i)))
        (MonoidAlgebra K G)) (q12 : Rep q10.stage A q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q14 (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q15 :); have q95 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q17.run i))) ≃ q2 (q4.run (q10.run (q17.run i))))
        (q19 : Rep q17.stage π q18) => have q93 := (fun (q20 : Reidx q17.stage) (q21 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q10.run (q17.run (q20.run i)))))) (q22 : Rep q20.stage (I := DecEqObj S) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q10.run (q17.run (q20.run i)))))) idxDec q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q20 :); have q92 := (fun (q24 : Reidx q20.stage)
        (q25 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q17.run (q20.run (q24.run i)))))) (q26 : Rep q24.stage i q25) => have q36 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q5 q6 q10) q17) q20) q24 :); have q90 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run i))))))) (q29 : Rep q27.stage j q28) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run i))))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ S _
        (@Rep.reidx _ _ _ S _ q23 q24) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run i))))))) q33 (Rep.reidx
        (@Rep.reidx _ _ _ S _ q23 q24) q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run i))))))) q34 (Rep.reidx
        (@Rep.reidx _ _ _ S _ q23 q24) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q17.run (q20.run (q24.run (q27.run i)))))) q35 (Rep.reidx q36 q27) :);
        have q38 := (Rep.reidx (@Rep.reidx _ q13 _ A _ (@Rep.reidx _ q13 _ A _ (@Rep.reidx _ q13 _ A q11 q12 q17) q20) q24) q27 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))
        (HMatrix S S (MonoidAlgebra K G)) _ A _ (fun i => q11 (q17.run (q20.run (q24.run (q27.run i))))) q37 q38 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ π _ (fun i => q18 (q20.run (q24.run
        (q27.run i)))) q33 (@Rep.reidx _ _ _ π _ (@Rep.reidx _ _ _ π _ (@Rep.reidx _ _ _ π q18 q19 q20) q24) q27) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q21 (q24.run
        (q27.run i))) q64 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q21 q22 q24) q27) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q65 :); have q67 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G))
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) S) idxFin) A) (perm π) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q20.run
        (q24.run (q27.run i))))))⟩, q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run i))))))⟩, q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run i))))))⟩, q5 (q10.run (q17.run (q20.run (q24.run (q27.run i)))))⟩, q11 (q17.run
        (q20.run (q24.run (q27.run i))))⟩) (fun i => DFunLike.coe Matrix.of fun i_1 j => if i_1 = DFunLike.coe (q18 (q20.run (q24.run (q27.run i)))) j then 1 else 0) q39 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q13 _ (A * perm π) _ (fun i => q11 (q17.run (q20.run (q24.run (q27.run i)))) * DFunLike.coe Matrix.of fun i_1 j => if i_1 = DFunLike.coe (q18 (q20.run (q24.run (q27.run i)))) j then 1 else 0) q33
        (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q67) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q25 (q27.run i)) q68 (@Rep.reidx _ S _ i q25 q26 q27) :); have q70 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) S _ j _ q28 q69 q29 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv S S) _ π _ (fun i => q18 (q20.run (q24.run (q27.run i)))) q34 (@Rep.reidx _ _ _ π _ (@Rep.reidx _ _ _ π _
        (@Rep.reidx _ _ _ π q18 q19 q20) q24) q27) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q28 q74 q29 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 S S π j) _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q13 _ A _ (fun i => q11 (q17.run (q20.run (q24.run (q27.run i))))) q33 q38 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _
        (fun i => q25 (q27.run i)) q77 (Rep.reidx q26 q27) :); have q79 := (@Transfer.Prog.models_push q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ρ.1.2) (fun ρ => ρ.1.1.2) S (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ρ.1.2) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) A) i) (HEquiv.eval π j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run i))))))⟩, q11 (q17.run (q20.run (q24.run (q27.run i))))⟩, q25 (q27.run i)⟩)
        (fun i => DFunLike.coe (q18 (q20.run (q24.run (q27.run i)))) (q28 i)) q78 q76 :); have q88 := (fun (q30 : ShelfModel.Sample → G) (q31 : Rep q27.stage g q30) => have q71 := (Transfer.Prog.models_push _ (fun ρ => G)
        (fixed G) _ g _ q30 q70 q31 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 (A * perm π) i j g) _ q71 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q30 q79 q31 :);
        have q81 := (Transfer.tr_eq _ _ (coeff (A * perm π) i j g) (coeff A i (HEquiv.eval π j) g) _ _ q72 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q80) :);
        have q86 : (∀ (q82 : ShelfModel.Sample), Eq (α := K) (DFunLike.coe (β := fun (x : G) => K) (HMul.hMul (α := Matrix (q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (q2 (q4.run (q10.run (q17.run (q20.run (q24.run
          (q27.run q82))))))) (MonoidAlgebra K G)) (β := Matrix (q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (MonoidAlgebra K G)) (q11 (q17.run
          (q20.run (q24.run (q27.run q82))))) (DFunLike.coe (F := (q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82)))))) → q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82)))))) → MonoidAlgebra K G) ≃ Matrix (q2
          (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (MonoidAlgebra K G)) (β := fun (x : q2 (q4.run (q10.run (q17.run (q20.run (q24.run
          (q27.run q82)))))) → q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82)))))) → MonoidAlgebra K G) => Matrix (q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (q2 (q4.run (q10.run (q17.run (q20.run
          (q24.run (q27.run q82))))))) (MonoidAlgebra K G)) Matrix.of fun (i j : q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) => if i = DFunLike.coe (F := q2 (q4.run (q10.run (q17.run (q20.run (q24.run
          (q27.run q82)))))) ≃ q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (β := fun (x : q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) => q2 (q4.run (q10.run (q17.run (q20.run (q24.run
          (q27.run q82))))))) (q18 (q20.run (q24.run (q27.run q82)))) j then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0) : Matrix (q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (q2 (q4.run (q10.run (q17.run
          (q20.run (q24.run (q27.run q82))))))) (MonoidAlgebra K G)) (q25 (q27.run q82)) (q28 q82)).coeff (q30 q82) : K) (DFunLike.coe (β := fun (x : G) => K) (q11 (q17.run (q20.run (q24.run (q27.run q82)))) (q25 (q27.run q82))
          (DFunLike.coe (F := q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82)))))) ≃ q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (β := fun (x : q2 (q4.run (q10.run (q17.run (q20.run (q24.run
          (q27.run q82))))))) => q2 (q4.run (q10.run (q17.run (q20.run (q24.run (q27.run q82))))))) (q18 (q20.run (q24.run (q27.run q82)))) (q28 q82))).coeff (q30 q82) : K)) := (fun (q82 : ShelfModel.Sample) => let q83 := (q20.run (q24.run
        (q27.run q82)) :); let q84 := (q10.run (q17.run q83) :); (@q0 (q2 (q4.run q84)) (q5 q84) (q11 (q17.run q83)) (q18 q83) (q21 (q24.run (q27.run q82))) (q25 (q27.run q82)) (q28 q82) (q30 q82) :) :); (Transfer.doneBase q27.stage _
        (Transfer.finish _ _ q81 q86) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type G) q88 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ _ _ S _ q23 q24) q90 :) :);
        (Transfer.discharge _ _ _ _ _ q23 q92 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _
        (Rep.reidx (Rep.reidx q3 q4) q10) q17))) q93 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q16 q95 :) :); (Transfer.discharge _ _ q13 _ _ q9 q96 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q99 :)
      exact Transfer.doneClose _ _ q101); rename_i qi3; clear S qi3 coeff_mul_perm π A i j g; intro S capture A π capture i j g)
  simp [Matrix.mul_apply]

theorem coeff_perm (π : HPerm S) (i j : S) (g : Hy G) :
    (perm π : Op S K G).coeff i j g = if i = π j ∧ 1 = g then 1 else 0 := by
  rw [← one_mul (perm π), coeff_mul_perm, coeff_one]

@[simp]
theorem perm_one : perm 1 = (1 : Op S K G) := by
  exact ext fun i j g => by simp [coeff_perm, coeff_one]

theorem perm_mul (π σ : HPerm S) :
    perm (π * σ) = perm π * (perm σ : Op S K G) := by
  exact ext fun i j g => by simp [coeff_mul_perm, coeff_perm]

@[simp] theorem perm_inv_mul (π : HPerm S) :
    perm π⁻¹ * perm π = (1 : Op S K G) := by rw [← perm_mul]; simp

@[simp] theorem perm_mul_inv (π : HPerm S) :
    perm π * perm π⁻¹ = (1 : Op S K G) := by rw [← perm_mul]; simp

theorem perm_mask (π : HPerm S) (f g : IPred S)
    (h : ∀ i, i ∈ f ↔ π i ∈ g) :
    perm π * mask f = mask g * (perm π : Op S K G) := by
  refine ext fun i j k => ?_
  rw [coeff_mul_mask,coeff_mask_mul,coeff_perm]
  by_cases hij : i = π j
  · rw [hij,h]
  · simp [hij]

@[simp] theorem pure_perm (π : HPerm S) : (perm π : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_perm, Ne.symm h]

@[simp] theorem binary_perm (π : HPerm S) : (perm π : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_perm]; split <;> simp

variable [NumberField K]

@[simp] theorem good_perm (π : HPerm S) (n : ℕˢ) : (perm π : Op S K G).Good n :=
  (binary_perm π).good (pure_perm π).supp

@[simp] theorem rat_perm (π : HPerm S) (n : ℕˢ) : (perm π : Op S K G).Rat n :=
  (good_perm π n).rat

@[simp] theorem cost_perm (π : HPerm S) (n : ℕˢ) : (perm π : Op S K G).cost n = 0 :=
  (binary_perm π).cost n

end OAI.NumberTheory.ShaFiniteness.Op
