-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Paint
import OAI.NumberTheory.ShaFiniteness.FS.RankOp
import OAI.NumberTheory.RankCircuits.Glaze.Column
import Mathlib.Logic.Equiv.Fintype

/-!
# Through low-rank masks

Use the Glaze factorization to convert controlled rank data
to a small spectator mask (shared across places).
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits NSA Growth NumberField

namespace OAI.NumberTheory.ShaFiniteness.Arch.Paint

variable {S : Obj.{0}} [HIdx S]

open Classical in
def veil (p : IPred S) : HMatrix S S ℂ :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℂ) (fun
    (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Prop)) => @Matrix.diagonal (delta% (delta% (delta% ρ.1).1).2) ℂ (delta% (delta% ρ.1).2) _ (fun i => if (delta% ρ.2) i then 1 else 0))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq (delta% ρ.2)) (DecEqObj S)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) p) (HMatrix S S ℂ) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → Prop) (q12 : Rep q10.stage p q11) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
         (IPred S) _ p _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) => @Matrix.diagonal ρ.1.1.2 ℂ ρ.1.2 _ (fun i => if ρ.2 i then 1 else 0)) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) p) (HMatrix S S ℂ) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q17 :); (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _
         (IPred S) _ _ q9 q19 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

def rk (m : HMatrix S S ℂ) : ℕˢ := @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
  (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) => @Matrix.rank (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℂ (delta% (delta% ρ.1).2) _ (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) (HMatrix S S ℂ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj S)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) m) (fixed ℕ) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2
                                          (q4.run i))) (q6 : Rep q4.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q8 :); have q17 := (fun
                                          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ℂ) (q12 : Rep q10.stage m q11) => have q13 := (Transfer.Prog.models_push _
                                          (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                          Matrix ρ.1.2 ρ.1.2 ℂ) (HMatrix S S ℂ) _ m _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) =>
                                          @Matrix.rank ρ.1.1.2 ρ.1.1.2 ℂ ρ.1.2 _ ρ.2) _ (fixed ℕ) _ q15 (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _
                                          (HMatrix S S ℂ) _ _ q9 q17 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2
                                          (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                                        exact Transfer.doneClose _ _ q23))

private lemma factor_single {m : HMatrix S S ℂ} (p : IPred S)
    (hr : rk m ≤ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // (delta% ρ.2) i }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred S)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage p q8) =>
                        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
                        (fun ρ => ρ.2 → Prop) (IPred S) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q11 (@Transfer.tr_std q7.stage Type ℕ) :);
                        (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (IPred S) _ _ q6 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
                      exact Transfer.doneClose _ _ q16))))
    {x : ℝˢ} (hp : 0 ≤ x) (hd : (hcard S : ℝˢ) ≤ hexp x) (h : Lip m x) :
    ∃ a b, Lip a (x+x+x) ∧ Lip b (x+x+x) ∧ m = a * veil p * b := by
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : Fintype x10), ∀ {x12 : Matrix x10 x10 ℂ}, ∀ (x13 : x10 → Prop), (Matrix.rank x12 ≤ Nat.card { i // x13 i }) → ∀ {x15 : ℝ}, (0 ≤ x15) → (Nat.cast
     (Nat.card x10) ≤ Real.exp x15) → (∀ (i j : x10), ‖x12 i j‖ ≤ Real.exp x15) → ∀ (x19 : DecidableEq x10), @Exists (Matrix x10 x10 ℂ) (fun (a : Matrix x10 x10 ℂ) => @Exists (Matrix x10 x10 ℂ) (fun (b : Matrix x10 x10 ℂ) => @And
     (∀ (i j : x10), ‖a i j‖ ≤ Real.exp (x15 + x15 + x15)) (@And (∀ (i j : x10), ‖b i j‖ ≤ Real.exp (x15 + x15 + x15)) (@Eq (Matrix x10 x10 ℂ) x12 (@HMul.hMul (Matrix x10 x10 ℂ) (Matrix x10 x10 ℂ) (Matrix x10 x10 ℂ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x10 x10 x10 ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) (@HMul.hMul (Matrix x10 x10 ℂ) (Matrix x10 x10 ℂ) (Matrix x10 x10 ℂ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x10 x10 x10 ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) a (@Matrix.diagonal x10 ℂ _ _ (fun (i : x10) => @ite ℂ (x13 i) (Classical.propDecidable
     (x13 i)) 1 0))) b))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q14 := HMatrix S S ℂ
      have q42 := fun (q21 : ShelfModel.Stage) => have q40 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q21 S q22) => have q38 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Fintype (q22 (q24.run i))) (q26 : Rep q24.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q22 (q24.run i))) idxFin q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
        (Rep.reidx q23 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q22 (q24.run i)) q27 (Rep.reidx q23 q24) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q28 :);
        have q37 := (fun (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → Matrix (q22 (q24.run (q30.run i))) (q22 (q24.run (q30.run i))) ℂ) (q32 : Rep q30.stage m q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q22 (q24.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q23 q24) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q25
        (q30.run i)) q33 (Rep.reidx q26 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q14 _ m _ q31 q34 q32 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) => @Matrix.rank ρ.1.1.2 ρ.1.1.2 ℂ ρ.1.2 _ ρ.2) _ (fixed ℕ) _ q35 (@Transfer.tr_std q30.stage Type ℕ) :); (Transfer.doneBase q30.stage _ q36 :) :);
        (Transfer.discharge _ _ q14 _ _ q29 q37 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ q4 _ S _ q22
        (@Transfer.Prog.models_empty q21) q23)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q40 :)
      have q63 := fun (q48 : ShelfModel.Stage) => have q61 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q48 S q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q49 (@Transfer.Prog.models_empty q48) q50 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q51 (@Transfer.tr_std q48 Type Prop) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q60 := (fun
        (q54 : Reidx q48) (q55 : (i : ShelfModel.Sample) → q49 (q54.run i) → Prop) (q56 : Rep q54.stage p q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q49 (q54.run i))
        (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q50 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ p _ q55 q57 q56 :); have q59 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q58 (@Transfer.tr_std q54.stage Type ℕ) :); (Transfer.doneBase q54.stage _ q59 :) :); (Transfer.discharge _ _ (IPred S) _ _ q53 q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) Type) q61 :)
      let q65 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) p
      have q66 := Transfer.doneClose _ _ q63
      let q73 := fixed ℝ
      have q159 := fun (q136 : ShelfModel.Stage) => have q157 := (fun (q137 : ShelfModel.Sample → Type) (q138 : Rep q136 S q137) => have q155 := (fun (q139 : Reidx q136) (q140 : (i : ShelfModel.Sample) → DecidableEq (q137 (q139.run i)))
        (q141 : Rep q139.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q137 (q139.run i))) idxDec q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q137 (q139.run i))
        (@Transfer.Prog.models_empty q139.stage) (Rep.reidx q138 q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q142 (@Transfer.tr_std q139.stage Type Prop) :);
        have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q143 :); have q154 := (fun (q145 : Reidx q139.stage) (q146 : (i : ShelfModel.Sample) → q137 (q139.run (q145.run i)) → Prop) (q147 : Rep q145.stage p q146) =>
        have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q137 (q139.run (q145.run i))) (@Transfer.Prog.models_empty q145.stage) (Rep.reidx (Rep.reidx q138 q139) q145) :); have q149 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q140 (q145.run i)) q148 (Rep.reidx q141 q145) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ p _ q146 q149 q147 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q137 (q139.run (q145.run i))) q148 (Rep.reidx (Rep.reidx q138 q139) q145) :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℂ) _ _ q151 :); have q153 := (@Transfer.Prog.fits q145.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) => @Matrix.diagonal ρ.1.1.2 ℂ ρ.1.2 _ (fun (i : ρ.1.1.2) => @ite ℂ (ρ.2 i) (Classical.propDecidable (ρ.2 i)) 1 0)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) idxDec) p) q14 (fun i => ⟨⟨⟨PUnit.unit, q137 (q139.run (q145.run i))⟩, q140 (q145.run i)⟩, q146 i⟩) q150 q152 :); (Transfer.doneBase q145.stage _ q153 :) :); (Transfer.discharge _ _
        (IPred S) _ _ q144 q154 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q136 _ _ _ _ (@Transfer.Prog.models_push q136 (PUnit.{1}) _ q4 _ S _ q137 (@Transfer.Prog.models_empty q136) q138)) q155 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 (Type 1) Type) q157 :)
      have q193 := fun (q1 : ShelfModel.Stage) => have q191 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q189 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q9 :);
        have q188 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) ℂ) (q13 : Rep q11.stage m q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q15
        (@Transfer.tr_std q11.stage Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q187 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run
        (q18.run i))) → Prop) (q20 : Rep q18.stage p q19) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q18) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run (q18.run i))) q43 (Rep.reidx (Rep.reidx q7 q11) q18) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q14 _ m _ (fun i => q12 (q18.run i)) q44 (Rep.reidx q13 q18) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rk m) _ (fun i => Matrix.rank (q12 (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q46 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q63) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q19 q43 q20) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
        ℕ) (fun ρ => Nat.card { i // ρ.2 i }) q65 (fixed ℕ) q66) _ (fun i => Nat.card { i_1 // q19 i i_1 }) q47 q64 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q67 :); have q186 := (fun (q69 : Reidx q18.stage)
        (q70 : ∀ (i : ShelfModel.Sample), Matrix.rank (q12 (q18.run (q69.run i))) ≤ Nat.card { i_1 // q19 (q69.run i) i_1 }) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q69.stage) (@Transfer.tr_std q69.stage ℝ 0) :); have q184 := (fun (q71 : ShelfModel.Sample → ℝ) (q72 : Rep q69.stage x q71) => have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q73 _ x _ q71 q74 q72 :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q75 :); have q183 := (fun (q77 : Reidx q69.stage) (q78 : ∀ (i : ShelfModel.Sample), 0 ≤ q71 (q77.run i)) =>
        have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q18) q69) q77)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q5.run (q11.run (q18.run (q69.run (q77.run i)))))))
        (@Transfer.Prog.models_empty q77.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ (hnatCast
        (hcard S)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q11.run (q18.run (q69.run (q77.run i)))))))) (@Transfer.Prog.models_empty q77.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ x _ (fun i => q71
        (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q72 q77) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ (hexp x) _ (fun i =>
        Real.exp (q71 (q77.run i))) q82 q84 :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q85 :); have q182 := (fun (q87 : Reidx q77.stage) (q88 : ∀ (i : ShelfModel.Sample), Nat.cast (Nat.card (q2 (q5.run (q11.run
        (q18.run (q69.run (q77.run (q87.run i)))))))) ≤ Real.exp (q71 (q77.run (q87.run i)))) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run i)))))))
        (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) q69) q77) q87) :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 ℂ) q14 _ m _ (fun i => q12 (q18.run (q69.run (q77.run (q87.run i))))) q89 (@Rep.reidx _ q14 _ m _ (@Rep.reidx _ q14 _ m _ (@Rep.reidx _ q14 _ m _ (Rep.reidx q13 q18) q69) q77) q87) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ x _ (fun i => q71 (q77.run (q87.run i))) q90 (Rep.reidx (Rep.reidx q72 q77) q87) :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q91 :); have q181 := (fun (q93 : Reidx q87.stage) (q94 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run i)))))))), ‖q12 (q18.run
        (q69.run (q77.run (q87.run (q93.run i))))) i_1 j‖ ≤ Real.exp (q71 (q77.run (q87.run (q93.run i))))) => have q95 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q18) q69) q77) q87) q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run i))))))))
        (@Transfer.Prog.models_empty q93.stage) q95 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q96 :); have q126 := (Rep.reidx (@Rep.reidx _ q14 _ m _ (@Rep.reidx _ q14 _ m _ (@Rep.reidx _ q14 _ m _
        (Rep.reidx q13 q18) q69) q77) q87) q93 :); have q129 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q7 q11) q18) q69) q77) q87) q93 :); have q160 := (Rep.reidx
        (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q19 q20 q69) q77) q87) q93 :); have q180 := (fun (q98 : Reidx q93.stage) (q99 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run i)))))))))) (q100 : Rep q98.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i)))))))))) idxDec q99) =>
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (@Transfer.Prog.models_empty q98.stage)
        (@Rep.reidx _ q4 _ S _ q95 q98) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) q101 (Rep.reidx q95 q98) :);
        have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q102 :); have q174 := (fun (q104 : Obj.El q14) (q105 : Reidx q98.stage) (q106 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q18.run (q69.run
        (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) (q107 : Rep q105.stage q104 q106) =>
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) (@Transfer.Prog.models_empty q105.stage)
        (@Rep.reidx _ q4 _ S _ (Rep.reidx q95 q98) q105) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) q108
        (Rep.reidx (Rep.reidx q95 q98) q105) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q109 :); have q135 := (@HMatrix.mul._proof_1 S S S ℂ Complex.instSemiring qi1 q104 (veil p) :); have q172 := (fun
        (q111 : Obj.El q14) (q112 : Reidx q105.stage) (q113 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) (q2 (q5.run (q11.run (q18.run
        (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) ℂ) (q114 : Rep q112.stage q111 q113) => have q115 := (Rep.reidx (@Rep.reidx _ q73 _ x _ (@Rep.reidx _ q73 _ x _ (@Rep.reidx _ q73 _ x _ (Rep.reidx
        (Rep.reidx q72 q77) q87) q93) q98) q105) q112 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ x _ (fun i => q71 (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i)))))))
        (@Transfer.Prog.models_empty q112.stage) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ x _ (fun i => q71 (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))) q116 q115 :);
        have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x x) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ (x + x) _ (fun i => q71 (q77.run (q87.run (q93.run (q98.run (q105.run
        (q112.run i)))))) + q71 (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))) (@Transfer.Prog.models_empty q112.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q73 _ x _ (fun i => q71 (q77.run
        (q87.run (q93.run (q98.run (q105.run (q112.run i))))))) q119 q115 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x + x) x) _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) (@Transfer.Prog.models_empty q112.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx
        (Rep.reidx q95 q98) q105) q112) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q14 _ q104 _ (fun i => q106 (q112.run i)) q122 (Rep.reidx q107 q112) :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q73 _ (x + x + x) _ (fun i => q71 (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i)))))) + q71 (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i)))))) + q71 (q77.run (q87.run (q93.run (q98.run (q105.run
        (q112.run i))))))) q123 q121 :); have q125 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q124 :); have q127 := (Rep.reidx (Rep.reidx (Rep.reidx q126 q98) q105) q112 :);
        have q128 := (@HMatrix.mul._proof_1 S S S ℂ Complex.instSemiring qi1 (q104 * veil p) q111 :); have q130 := (Rep.reidx (Rep.reidx (Rep.reidx q129 q98) q105) q112 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) q122 (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q95 q98) q105) q112) :); have q132 := (Rep.reidx (Rep.reidx
        (Rep.reidx q95 q98) q105) q112 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) q131 q132 :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i)))))))))) q133 q130 :);
        have q161 := (Rep.reidx (Rep.reidx (Rep.reidx q160 q98) q105) q112 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q99 (q105.run (q112.run i))) q122 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q99 q100 q105) q112) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ p _ (fun i => q19 (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i)))))))) q162 q161 :);
        have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q159) _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q14 _ q104 _ (fun i => q106 (q112.run i)) q134
        (Rep.reidx q107 q112) :); have q166 := (@Transfer.Prog.models_push q112.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q14
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q14 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) q104) (veil p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))⟩, q2 (q5.run (q11.run (q18.run
        (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))⟩, q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))⟩, q6 (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run (q105.run (q112.run i)))))))))⟩, q106 (q112.run i)⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run
        (q112.run i))))))))))) ℂ _ _ (fun (x117 : q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) => @ite ℂ (q19 (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run
        (q112.run i))))))) x117) (Classical.propDecidable (q19 (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))) x117)) 1 0)) q165 q164 :); have q167 := (@Transfer.Prog.models_push q112.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q14 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin)
        (q104 * veil p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))⟩, q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run
        (q105.run (q112.run i))))))))))⟩, q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))⟩, q6 (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run
        (q112.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) ℂ) _ (q106 (q112.run i)) (@Matrix.diagonal (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) ℂ _ _ (fun (x119 : q2
        (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))))))) => @ite ℂ (q19 (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))) x119) (Classical.propDecidable (q19
        (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run (q112.run i))))))) x119)) 1 0))) q134 (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q166) :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q14 _ q111 _ q113 q167 q114 :); have q169 := (Transfer.tr_eq _ _ _ (q104 * veil p * q111) _ _ q127 (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q168) :); have q170 := (Transfer.tr_and (Lip q111
        (x + x + x)) _ _ _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q73 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q14 _ q111 _ q113 q122 q114) q121)) q169 :); (Transfer.tr_and (Lip q104
        (x + x + x)) _ _ _ q125 q170 :) :); (@Transfer.tr_ex q105.stage q14 (fun i => Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) (fun b => Lip q104 (x + x + x) ∧ Lip b (x + x + x) ∧ m = q104 * veil p * b) (fun (i : ShelfModel.Sample) => fun (b : Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run
        (q93.run (q98.run (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) => @And (∀ (i_1 j : q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run
        (q98.run (q105.run i)))))))))), ‖q106 i i_1 j‖ ≤ Real.exp (q71 (q77.run (q87.run (q93.run (q98.run (q105.run i))))) + q71 (q77.run (q87.run (q93.run (q98.run (q105.run i))))) + q71 (q77.run (q87.run (q93.run (q98.run
        (q105.run i))))))) (@And (∀ (i_1 j : q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))), ‖b i_1 j‖ ≤ Real.exp (q71 (q77.run (q87.run (q93.run (q98.run (q105.run i))))) + q71 (q77.run
        (q87.run (q93.run (q98.run (q105.run i))))) + q71 (q77.run (q87.run (q93.run (q98.run (q105.run i))))))) (@Eq (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) (q2 (q5.run
        (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) (q12 (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))) (@HMul.hMul (Matrix (q2 (q5.run (q11.run (q18.run (q69.run
        (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run
        (q98.run (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run
        (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) _ (@HMul.hMul (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run
        (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) (q2
        (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) (q2 (q5.run (q11.run (q18.run
        (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ) _ (q106 i) (@Matrix.diagonal (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) ℂ _ _ (fun (x93 : q2 (q5.run
        (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))))))) => @ite ℂ (q19 (q69.run (q77.run (q87.run (q93.run (q98.run (q105.run i)))))) x93) (Classical.propDecidable (q19 (q69.run (q77.run (q87.run
        (q93.run (q98.run (q105.run i)))))) x93)) 1 0))) b)))) q110 q172 :) :); have q175 := (@Transfer.tr_ex q98.stage q14 (fun i => Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run
        (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) (fun a => ∃ b, Lip a (x + x + x) ∧ Lip b (x + x + x) ∧ m = a * veil p * b) (fun (i : ShelfModel.Sample) => fun (a : Matrix (q2 (q5.run (q11.run (q18.run
        (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) => @Exists (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run
        (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) (fun (b : Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run
        (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) => @And (∀ (i_1 j : q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))), ‖a i_1 j‖ ≤ Real.exp (q71 (q77.run (q87.run (q93.run
        (q98.run i)))) + q71 (q77.run (q87.run (q93.run (q98.run i)))) + q71 (q77.run (q87.run (q93.run (q98.run i)))))) (@And (∀ (i_1 j : q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run
        (q98.run i))))))))), ‖b i_1 j‖ ≤ Real.exp (q71 (q77.run (q87.run (q93.run (q98.run i)))) + q71 (q77.run (q87.run (q93.run (q98.run i)))) + q71 (q77.run (q87.run (q93.run (q98.run i)))))) (@Eq (Matrix (q2 (q5.run (q11.run (q18.run
        (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) (q12 (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))) (@HMul.hMul (Matrix
        (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run
        (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) _ (@HMul.hMul (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run
        (q87.run (q93.run (q98.run i))))))))) ℂ) (Matrix (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) (Matrix
        (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) (q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ) _ a (@Matrix.diagonal (q2 (q5.run (q11.run (q18.run
        (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) ℂ _ _ (fun (x86 : q2 (q5.run (q11.run (q18.run (q69.run (q77.run (q87.run (q93.run (q98.run i))))))))) => @ite ℂ (q19 (q69.run (q77.run (q87.run (q93.run (q98.run i))))) x86)
        (Classical.propDecidable (q19 (q69.run (q77.run (q87.run (q93.run (q98.run i))))) x86)) 1 0))) b))))) q103 q174 :); have q178 := (fun (q176 : ShelfModel.Sample) => q0 _ _ (q70 (q77.run (q87.run (q93.run (q98.run q176))))) (q78
        (q87.run (q93.run (q98.run q176)))) (q88 (q93.run (q98.run q176))) (q94 (q98.run q176)) (q99 q176) :); (Transfer.doneBase q98.stage _ (Transfer.finish _ _ q175 q178) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q97 q180 :) :);
        (Transfer.dischargeProof _ _ _ h _ q92 q181 :) :); (Transfer.dischargeProof _ _ _ hd _ q86 q182 :) :); (Transfer.dischargeProof _ _ _ hp _ q76 q183 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q69.stage Type ℝ) q184 :) :); (Transfer.dischargeProof _ _ _ hr _ q68 q186 :) :); (Transfer.discharge _ _ (IPred S) _ _ q17 q187 :) :); (Transfer.discharge _ _ q14 _ _ q10 q188 :) :); (Transfer.discharge _ _
        (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q189 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q191 :)
      exact Transfer.doneClose _ _ q193); rename_i qc0; clear S qc0 factor_single m p hr x hp hd h; intro S capture m p hr x hp hd h capture)
  classical
  obtain ⟨a,b,t,ha,hb,hz,ht,rfl⟩ := Glaze.compress hp hd m h
  obtain ⟨s,hs,he⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show t.card ≤ (Finset.univ.filter p).card from by
      simpa [ht, Nat.card_eq_fintype_card, Fintype.card_subtype] using hr)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq t s he.symm

  refine ⟨a.submatrix id e.symm, b.submatrix e.symm id, fun i j => ha.entry ..,
    fun i j => hb.entry .., ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro k
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  by_cases hk : k ∈ t
  · have : p (e k) := (Finset.mem_filter.mp
      (hs (by rw [← he]; exact Finset.mem_map.mpr ⟨k,hk,rfl⟩))).2
    simp [this]
  · simp [hz k j hk]

variable {D : Script}

lemma veil_eq (p : IPred D.S) (v : InfinitePlace D.K) :
    veil p = wet D (Op.mask p) v := by
  unfold wet
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : DecidableEq capture), ∀ (x6 : capture → Prop), @Eq (Matrix capture capture ℂ) (@Matrix.diagonal capture ℂ _ _ (fun (i : capture) => @ite ℂ (x6 i) (Classical.propDecidable (x6 i)) 1 0))
     (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K (@Matrix.diagonal capture (MonoidAlgebra D.K Gate) _ _ (fun (i : capture) => @ite (MonoidAlgebra D.K Gate) (x6 i) (Classical.propDecidable
     (x6 i)) (@OfNat.ofNat (MonoidAlgebra D.K Gate) (nat_lit 1) (@One.toOfNat1 (MonoidAlgebra D.K Gate) (@MonoidAlgebra.one D.K Gate _ DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) 0)) (fun (a : MonoidAlgebra D.K Gate) =>
     @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding v))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q36 := fun (q13 : ShelfModel.Stage) => have q34 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q13 D.S q14) => have q32 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → DecidableEq (q14 (q16.run i)))
        (q18 : Rep q16.stage (I := DecEqObj D.S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q14 (q16.run i))) idxDec q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q14
        (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q19
        (@Transfer.tr_std q16.stage Type Prop) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q31 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → q14 (q16.run (q22.run i)) → Prop)
        (q24 : Rep q22.stage p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q14 (q16.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
        (Rep.reidx q15 q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj D.S) _ idxDec _ (fun i => q17 (q22.run i)) q25 (Rep.reidx q18 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Prop) (IPred D.S) _ p _ q23 q26 q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q14 (q16.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q15 q16) q22) :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q28 :); have q30 := (@Transfer.Prog.fits q22.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Prop)) => @Matrix.diagonal ρ.1.1.2 ℂ ρ.1.2 _ (fun (i : ρ.1.1.2) => @ite ℂ (ρ.2 i) (Classical.propDecidable (ρ.2 i)) 1 0))
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred D.S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj D.S) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) idxDec) p) (HMatrix D.S D.S ℂ) (fun i => ⟨⟨⟨PUnit.unit, q14 (q16.run (q22.run i))⟩, q17 (q22.run i)⟩, q23 i⟩) q27 q29 :); (Transfer.doneBase q22.stage _ q30 :) :);
        (Transfer.discharge _ _ (IPred D.S) _ _ q21 q31 :) :); (Transfer.discharge _ _ (DecEqObj D.S) _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ q14
        (@Transfer.Prog.models_empty q13) q15)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 1) Type) q34 :)
      have q42 := @Op.mask._proof_1 D.S D.K Gate D.field Gate.instGroup D.idx p
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q50 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj D.S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q49 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → Prop) (q12 : Rep q10.stage p q11) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj D.S) _ idxDec _ (fun i => q5 (q10.run i)) q37 (Rep.reidx q6 q10) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
        (IPred D.S) _ p _ q11 q38 q12 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run
        (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q43 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate))
        (opObj D.S D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (Op.mask p) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2
        (q4.run (q10.run i))) (MonoidAlgebra D.K Gate) _ _ (fun (x25 : q2 (q4.run (q10.run i))) => @ite (MonoidAlgebra D.K Gate) (q11 i x25) (Classical.propDecidable (q11 i x25)) 1 0)) q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q39) :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (wet._proof_1 D (Op.mask p) v) _ q43 :); have q47 := (fun (q45 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run q45))) (q5 (q10.run q45)) (q11 q45) :); have q48 := (Transfer.finish _ _
        (Transfer.tr_eq _ _ (veil p) _ _ _ q40 q44) q47 :); (Transfer.doneBase q10.stage _ q48 :) :); (Transfer.discharge _ _ (IPred D.S) _ _ q9 q49 :) :); (Transfer.discharge _ _ (DecEqObj D.S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
      exact Transfer.doneClose _ _ q54); clear p; intro capture capture p)
  ext i j
  simp [Matrix.diagonal_apply]
  split_ifs <;> simp [MonoidAlgebra.one_def]

def Thin (M : Paint D) (ε : ℝ) : Prop :=
  ∀ v, (rk (M v) : ℝˢ) ≤ std ε * hcard D.S


private lemma mask_of (m : HMatrix S S ℂ) : ∃ p : IPred S, (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // (delta% ρ.2) i }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => (delta% ρ.2) → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ) (by
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                                                  (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1)
                                                                  (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
                                                                  (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
                                                                  (IPred S) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q11 (@Transfer.tr_std q7.stage Type ℕ) :);
                                                                  (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (IPred S) _ _ q6 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
                                                                exact Transfer.doneClose _ _ q16))) = rk m := by
  (suffices q0 : ∀ {S : Type} (capture : Fintype S) (m : Matrix S S ℂ), ∃ (p : S → Prop), Nat.card { i : S // p i } = Matrix.rank m from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := HMatrix S S ℂ
      have q59 := fun (q38 : ShelfModel.Stage) => have q57 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 S q39) => have q55 := (fun (q41 : Reidx q38) (q42 : (i : ShelfModel.Sample) → Fintype (q39 (q41.run i))) (q43 : Rep q41.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q39 (q41.run i))) idxFin q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q39 (q41.run i))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q40 q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q39 (q41.run i)) q44 (Rep.reidx q40 q41) :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q45 :); have q54 := (fun (q47 : Reidx q41.stage) (q48 : (i : ShelfModel.Sample) → Matrix (q39 (q41.run (q47.run i))) (q39 (q41.run (q47.run i))) ℂ)
        (q49 : Rep q47.stage m q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q39 (q41.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx
        (Rep.reidx q40 q41) q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q42 (q47.run i)) q50 (Rep.reidx q43 q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ℂ) q13 _ m _ q48 q51 q49 :); have q53 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) => @Matrix.rank ρ.1.1.2 ρ.1.1.2 ℂ ρ.1.2 _ ρ.2) _
        (fixed ℕ) _ q52 (@Transfer.tr_std q47.stage Type ℕ) :); (Transfer.doneBase q47.stage _ q53 :) :); (Transfer.discharge _ _ q13 _ _ q46 q54 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q38 _ _ _ _
        (@Transfer.Prog.models_push q38 (PUnit.{1}) _ _ _ S _ q39 (@Transfer.Prog.models_empty q38) q40)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q57 :)
      have q65 := Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (GermKit.U.standard Type) S)
      have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q72 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q8 :); have q71 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ℂ)
        (q12 : Rep q10.stage m q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q10.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q15 :); have q64 := (fun (q17 : Obj.El (IPred S)) (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q18.run i))) → Prop) (q20 : Rep q18.stage q17 q19) => have q36 := (fun
        (q21 : ShelfModel.Stage) => have q34 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q21 S q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q24 (@Transfer.tr_std q21 Type Prop) :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q33 := (fun (q27 : Reidx q21) (q28 : (i : ShelfModel.Sample) → q22 (q27.run i) → Prop) (q29 : Rep q27.stage q17 q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q22 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q23 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Prop) (IPred S) _ q17 _ q28 q30 q29 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q31 (@Transfer.tr_std q27.stage Type ℕ) :); (Transfer.doneBase q27.stage _ q32 :) :);
        (Transfer.discharge _ _ (IPred S) _ _ q26 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q34 :) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _
        (@Transfer.Prog.models_push _ _ _ _ _ q17 _ q19 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx q3 q4) q10) q18)) q20) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q18.run i))) q60 (Rep.reidx (Rep.reidx q6 q10) q18) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ℂ) q13 _ m _ (fun i => q11 (q18.run i)) q61 (Rep.reidx q12 q18) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q62 :); (Transfer.tr_eq _ _ _ (rk m) _ _ q37 q63 :) :);
        have q66 := (@Transfer.tr_ex q10.stage (IPred S) (fun i => q2 (q4.run (q10.run i)) → Prop) (fun p => Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i })
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ) (q65 (Transfer.Prog.Fits
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i })
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ)) (GermKit.U.standard Type) S Type
        (Transfer.tr_std (Type 1) Type) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ)) (IPred S) p (fun i => y i → Prop) (Transfer.Prog.rep_readType
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) (fixed Prop)) (fun i => ⟨⟨PUnit.unit, y i⟩, Prop⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (fixed Prop) (fun i => ⟨PUnit.unit, y i⟩) (fun i => Prop) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Prop))) fun r y_1 h_1 => Transfer.doneBase r.stage (Transfer.Prog.Fits
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ)) (Transfer.Prog.fits ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) p) (fixed ℕ) (fun i => ⟨⟨PUnit.unit, y (r.run i)⟩, y_1 i⟩) (Transfer.Prog.models_push ((_ : PUnit.{1}) × Type)
        (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) p (fun i => ⟨PUnit.unit, y (r.run i)⟩) y_1 (Transfer.Prog.models_push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r)) h_1) (Transfer.tr_std Type ℕ))) = rk m) (fun i p => Nat.card { i // p i } = Matrix.rank
        (q11 i)) q16 q64 :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q67))) (q5 (q10.run q67)) (q11 q67) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q66 q69) :) :);
        (Transfer.discharge _ _ q13 _ _ q9 q71 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
      exact Transfer.doneClose _ _ q76); rename_i qc0; clear S qc0 mask_of m; intro S capture m)
  obtain ⟨s,-,h⟩ := Finset.le_card_iff_exists_subset_card.mp
    (m.rank_le_card_width.trans_eq Finset.card_univ.symm)
  exact ⟨(· ∈ s), by simpa using h⟩

lemma factor {M : Paint D} {ε : ℝ} (h : Rate M 0) (t : Thin M ε) :
    ∃ (p : IPred D.S) (A B : Paint D), (Op.mask p : D.R).rank ≤ ε ∧
      Rate A 0 ∧ Rate B 0 ∧ M = A * wet D (Op.mask p) * B := by
  obtain ⟨v,hv⟩ := Finite.exists_max fun v => rk (M v)
  obtain ⟨p,hp⟩ := mask_of (M v)
  obtain ⟨x,hx,e⟩ := h.uniform
  have hcard1 : 1 ≤ (hcard D.S : ℝˢ) := by
    have hs := D.ne
    have _f : HFinite D.S := inferInstance
    (suffices q0 : ∀ (capture : Type), (Nonempty capture) → (Finite capture) → @LE.le ℝ _ 1 (Nat.cast (Nat.card capture)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q10 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard D.S)
        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q20 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) =>
          have q6 := (Transfer.tr_fact (IsHFinite D.S) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ D.S q2 q3 q4))) :); have q19 := (fun
          (q7 : Reidx q4.stage) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.tr_std q7.stage ℝ 1) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
          (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 D.S) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard D.S) _ (fun i => Nat.card (q2 (q4.run (q7.run i))))
          (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard D.S)) _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q7.run i))))) q9
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 _ (q5 (q7.run q16)) (q8 q16) :);
          (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeProof _ _ _ _f _ q6 q19 :) :); (Transfer.dischargeProof _ _ _ hs _ (Transfer.tr_nonempty _ _ q3) q20 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
        exact Transfer.doneClose _ _ q24); clear hs _f; intro capture hs _f)
    exact_mod_cast Nat.card_pos
  have hc : 0 < (hcard D.S : ℝˢ) := zero_lt_one.trans_le hcard1
  let y := max x (hlog (hcard D.S))
  have yp : 0 ≤ y :=
    le_trans (by (suffices q0 : ∀ (capture : Type), (@LE.le ℝ _ 1 (Nat.cast (Nat.card capture))) → @LE.le ℝ Real.instPreorder.toLE 0 (Real.log (Nat.cast (Nat.card capture))) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard D.S)
                     let q9 : (Hy ℝ) := hnatCast (hcard D.S)
                     have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q23 := (fun
                       (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                       have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 D.S) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard D.S) _ (fun i => Nat.card (q2 i))
                       (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (Nat.card (q2 i))) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :);
                       have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q22 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (Nat.card (q2 (q12.run i))))) =>
                       have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 0) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                       (fixed ℕ) _ (hcard D.S) _ (fun i => Nat.card (q2 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 D.S) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                       (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ D.S q2 q3 q12))) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (Nat.card (q2 (q12.run i))))
                       (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q15) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q9) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                       (fixed ℝ) _ (hlog q9) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q12.run i))))) q14 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ q19 (fun
                       (q20 : ShelfModel.Sample) => q0 _ (q13 q20)) :); (Transfer.doneBase q12.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ hcard1 _ q11 q22 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
                     exact Transfer.doneClose _ _ q25); clear hcard1; intro capture hcard1); exact Real.log_nonneg hcard1) (le_max_right ..)
  have yd : (hcard D.S : ℝˢ) ≤ hexp y := by
    unfold y
    (suffices q0 : ∀ (capture : Type), (@LT.lt ℝ _ 0 (Nat.cast (Nat.card capture))) → ∀ (x : ℝ), Nat.cast (Nat.card capture) ≤ Real.exp (max x (Real.log (Nat.cast (Nat.card capture)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard D.S)
        let q9 : (Hy ℝ) := hnatCast (hcard D.S)
        let q18 := hlog q9
        let q19 := max x q18
        have q36 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q34 := (fun
          (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 D.S) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard D.S) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q7 :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (Nat.card (q2 i))) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q10 :); have q33 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (Nat.card (q2 (q12.run i))))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard D.S) _
          (fun i => Nat.card (q2 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 D.S) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage)
          (@Rep.reidx q1 _ _ D.S q2 q3 q12))) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (Nat.card (q2 (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q16) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q9) _ q17 :); have q31 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q12.stage x q14) =>
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q14 (@Transfer.Prog.models_empty q12.stage) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i => Real.log (Nat.cast
          (Nat.card (q2 (q12.run i))))) q20 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax x q18) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i => max
          (q14 i) (Real.log (Nat.cast (Nat.card (q2 (q12.run i)))))) (@Transfer.Prog.models_empty q12.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q19) _ q24 :); have q26 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hexp q19) _ (fun i => Real.exp (max (q14 i) (Real.log (Nat.cast (Nat.card (q2 (q12.run i))))))) q17 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q29 := (fun
          (q28 : ShelfModel.Sample) => q0 _ (q13 q28) (q14 q28) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q31 :) :);
          (Transfer.dischargeProof _ _ _ hc _ q11 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
        exact Transfer.doneClose _ _ q36); clear x hx e hc y yp; intro capture hc x)
    exact (Real.log_le_iff_le_exp hc).mp (le_max_right ..)

  have ey : HasSt (y / D.n) 0 := by
    unfold y
    rw [← max_div_div_right (Op.cast_nonneg _)]
    simpa using e.max (Op.st_div_of_small (Fits.large D.S) Fits.small)
  have e3 : HasSt ((y+y+y) / D.n) 0 := by
    rw [add_div, add_div]; simpa using (ey.add ey).add ey
  choose A B ha hb E using fun w =>
    factor_single p ((hv w).trans_eq hp.symm) yp yd ((hx w).mono (le_max_left ..))
  refine ⟨p,A,B,?_,fun w => ⟨_,ha w,e3⟩,fun w => ⟨_,hb w,e3⟩, ?_⟩
  · apply (Op.rank_hasSt _ |>.le (HasSt.of_std _)).mpr
    apply AlmostLE.of_le
    rw [Op.rawRank_mask, hp]
    exact (div_le_iff₀ hc).mpr (t v)
  · funext w
    rw [Pi.mul_apply, Pi.mul_apply, ← veil_eq]
    exact E w

end OAI.NumberTheory.ShaFiniteness.Arch.Paint
