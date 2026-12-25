-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.Lens.Sized

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

namespace Plates
variable (z : Plates plain)

/-- Local action of powers of p -/
abbrev powY (s : Slot) (p : HPrime) (m : Mode) (e : ℕˢ) :=
  z.verY s p m m (z.powMat p e)

theorem legal_powY : Legal z.powY := by unfold powY; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                          (legal_verY z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                          (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (legal_auto
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J_3) (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ =>
  ↑↑ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
  StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) ‹Plot x_3›))))) (legal_auto 1 J_3)))

end Plates

namespace Params
variable (z : Params)

/-- World projector matrix -/
def mask {p : HPrime} (f : IPred (z.k.fin p)) : z.localMat p :=
  @Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2) → Prop)) (fun
    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2) → Prop)) => (FinEmb (delta% (delta% (delta% (delta% ρ.1).1).1).2).K
    (delta% (delta% (delta% ρ.1).1).2)) → (@AlgEquiv ℚ (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ _ _ (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _
    (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ)) (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ))) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2) → Prop)) => fun (v : FinEmb (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) => @ite ((@AlgEquiv ℚ (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ _ _ (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ)) (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ))) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ((delta% ρ.2) v) (Classical.propDecidable ((delta% ρ.2) v)) (@OfNat.ofNat ((@AlgEquiv ℚ (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ _ _ (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ)) (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ))) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ _ _ (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ)) (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ))) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (@Pi.instOne (@AlgEquiv ℚ (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ _ _ (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ)) (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ))) (fun a => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun (i : @AlgEquiv ℚ (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ _ _ (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ)) (@DivisionRing.toRatAlgebra (delta% (delta% (delta% (delta% ρ.1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.Gal._proof_1 (⟨PUnit.unit, hpb0.fst.fst.fst.snd⟩)))) : ∀ (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (StationField.K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) → Prop)), CharZero (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)).2))) ρ))) => @Matrix.one (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (fun a b => Classical.propDecidable (a = b)) _ _)))) 0) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2) → Prop) (IPred (NF.fin z.k p)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.12)) f) (localMat z p) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := NF.fin z.k p
       have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q36 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q4 q7 q5 :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => FinEmb (q2 i).K (q4 i))
         (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q1 Type Prop) :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q35 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → FinEmb (q2 (q13.run i)).K (q4 (q13.run i)) → Prop) (q15 : Rep q13.stage f q14) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q19 := (Transfer.Prog.models_push _
         (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q13.run i)) q18 (Rep.reidx q5 q13) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => FinEmb (q2 (q13.run i)).K (q4
         (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage)
         (Rep.reidx q3 q13)) (Rep.reidx q5 q13))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i => Gal((q2 (q13.run i)).K/ℚ)) (@Transfer.Prog.models_empty q13.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13))) :); have q33 := (fun (q16 : ShelfModel.Sample → Type)
         (q17 : Rep q13.stage z.L q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q16 q19 q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Prop)
         (IPred q6) _ f _ q14 q20 q15 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ z.L _ q16 q23 q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q13.run i)) q24 (Rep.reidx q3 q13) :);
         have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q16 i) (q16 i) (q2
         (q13.run i)).K) q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (branch z) _ (fun i => Gal((q2
         (q13.run i)).K/ℚ) → Matrix (q16 i) (q16 i) (q2 (q13.run i)).K) q22 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (@Transfer.Prog.fits q13.stage
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb ρ.1.1.2.K ρ.1.2 → Prop)) (fun ρ => FinEmb ρ.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun
         (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb ρ.1.1.2.K ρ.1.2 → Prop)) => fun (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) => @ite (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (ρ.2 v)
         (Classical.propDecidable (ρ.2 v)) (@OfNat.ofNat (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (nat_lit 1) (@One.toOfNat1 (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (@Pi.instOne (Gal(ρ.1.1.1.2.K/ℚ)) (fun a =>
         Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun (i : Gal(ρ.1.1.1.2.K/ℚ)) => @Matrix.one ρ.1.2 ρ.1.1.1.2.K (fun a b => Classical.propDecidable (a = b)) _ _)))) 0) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Prop) (IPred q6) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.L) f) (localMat z p) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q2 (q13.run i)⟩, q4 (q13.run i)⟩, q16 i⟩, q14 i⟩) q21 q31 :); (Transfer.doneBase q13.stage _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q33 :) :);
         (Transfer.discharge _ _ (IPred q6) _ _ q12 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q38 :)
       exact Transfer.doneClose _ _ q40))

end Params

namespace Mode
open Classical
/-- Error flag 0 (ratio), 1 otherwise -/
def flag (m : Mode) : ℝˢ := if m.IsRatio then 0 else 1

end Mode

/-- Single-bar hot slots. Lattice picture: free bars changing by
local mode, `fly` giving permitted local actions. Compare power images to
roll images; measure range defect by cost difference. -/
class HotPage (z : Plates plain) : Prop where

  free_Y_mass {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.Y s p m).Free z.B (z.unit * z.G.res s.mu)

  resY_self {s p m} :
    z.Live s → z.Has p → z.Valid m → z.resY s s p m = Hom.id _

  resY_comp {s t p m u} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → u ≤ t →
    (z.resY t u p m).comp (z.resY s t p m) = z.resY s u p m

  resY_surj_canon {s t p} :
    z.Live s → t ≤ s → z.Has p → (z.resY s t p .canon).Surjective

  resY_surj_thick {s t p m} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → t.t = s.t → (z.resY s t p m).Surjective

  resY_ey {s t p x} :
    z.Live s → t ≤ s → z.Has p → z.Width x →
    (z.resY s t p .canon).comp (z.ey s p x) = z.ey t p x

  radY_on {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.radY s p m).On s.a s.b

  resY_radY {s t p m} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → ∀ a,
    (z.resY s t p m).comp (z.radY s p m a) =
      (z.radY t p m a).comp (z.resY s t p m)

  radY_rank_mass {s p m a b} :
    z.Live s → z.Has p → z.Valid m → s.Cell a b →
    ((z.radY s p m).slice a b).range.dim = z.B * (z.unit * z.G.res (s.muOn a b))

  ey_surj {s p x} :
    z.Live s → z.Has p → z.Width x → (s.t * p.log ≤ₐ[z.sharp.v] x) → (z.ey s p x).Surjective

  ey_vy {s p x y A} :
    z.Live s → z.Has p → z.Pass x y A →
    (z.ey s p y).comp (z.vy p x y A) = (z.verY s p .canon .canon A).comp (z.ey s p x)

  fly_one {s p m} :
    z.Live s → z.Has p → z.Valid m → z.fly s p m m 1 = Hom.id _

  fly_add {s p m n A B} :
    z.Live s → z.Has p → z.Valid m → z.Valid n →
    z.Flies s p m n A → z.Flies s p m n B →
    z.fly s p m n (A+B) = z.fly s p m n A + z.fly s p m n B

  fly_mul {s p m n o A B} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Valid o →
    z.Flies s p n o A → z.Flies s p m n B →
    z.fly s p m o (A*B) = (z.fly s p n o A).comp (z.fly s p m n B)

  resY_fly {s t p m n A} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → z.Valid n → z.Flies s p m n A →
    (z.resY s t p n).comp (z.fly s p m n A) = (z.fly t p m n A).comp (z.resY s t p m)

  radY_fly {s p m n A} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Flies s p m n A → ∀ a,
    (z.radY s p n a).comp (z.fly s p m n A) = (z.fly s p m n A).comp (z.radY s p m a)

  fly_mask_le {s p m} :
    z.Live s → z.Has p → z.Valid m → ∀ U f, (z.fly s p m m (z.mask f)).image U ≤ U

  Y_off {s} : ¬ z.Live s → ∀ p m, z.Y s p m = z.Vy s.mu p

  powY_range_le {s p m e h} :
    z.Live s → z.Has p → z.Valid m →
    z.G.Mod h →
    (h * s.b ≤ₐ[z.sharp.v] z.fare p (e : ℕˢ) - s.t * p.log * m.flag) →
    (z.powY s p m e).range ≤ (z.Y s p m).rollIm (z.G.res h)

  le_powY_range {s p m e h} :
    z.Live s → z.Has p → z.Valid m →
    z.G.Mod h →
    (z.fare p (e : ℕˢ) + s.t * p.log * m.flag ≤ₐ[z.sharp.v] h * s.a) →
    (z.Y s p m).rollIm (z.G.res h) ≤ (z.powY s p m e).range

  cost_canon {s p} :
    z.Live s → z.Has p → z.cost s p .canon = 0

  cost_twist_mass {s p m e} :
    z.Live s → z.Has p → z.Valid m → z.d.Mod (z.load e) →
    z.cost s p (m.twist e) = z.cost s p m - (z.unit * z.G.res (z.fare p e * s.nu))

  dim_changeY_mass {s p m n} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Sub s p m n →
    (z.changeY s p m n).range.dim =
      z.B * (z.unit * z.G.res s.mu) - (z.cost s p n - z.cost s p m)

namespace Plates
export HotPage (free_Y_mass resY_self resY_comp resY_surj_canon resY_surj_thick resY_ey radY_on
  resY_radY radY_rank_mass ey_surj ey_vy fly_one fly_add fly_mul resY_fly radY_fly fly_mask_le
  Y_off powY_range_le le_powY_range cost_canon cost_twist_mass dim_changeY_mass)
end Plates

end OAI.NumberTheory.RankCircuits.Square
