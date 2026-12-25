-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

namespace Params
variable (z : Params)

/-- Invariant along inertia orbits. -/
def Coherent {p : HPrime} (A : z.localMat p) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → Matrix (delta% ρ.2)
    (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K)) (fun ρ => ∀ (v : FinEmb (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (g : Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ))
    (σ : Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ)), IsInertia v g → (delta% ρ.2) v (g * σ) = (delta% ρ.2) v σ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb
    (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (localMat z p) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
    (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.12)) A)

/-- Exponent to clear separated lattice into canonical. -/
def sepBill (s : Slot) (p : HPrime) : ℕˢ :=
  2 * s.m z.n * (@Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) => @Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog
    (delta% (delta% ρ.1).2).K _ (((fun hpb0 => (by
                    (set_option backward.isDefEq.respectTransparency false in
                     exact NF.diff._proof_1 (⟨⟨PUnit.unit, hpb0.fst.snd⟩, hpb0.snd⟩)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes), NumberField (StationField.K (delta% (delta% (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × StationField) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% ρ.1).2)) (delta% ρ.2)).1).2))) ρ) (delta% ρ.2)) (Real.log (Nat.cast (delta% ρ.2).val)))) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (fixed ℕ) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q6 q5 :);
                       have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q11 :)
                     exact Transfer.doneClose _ _ q13)))

/-- Exponent to clear ratio lattice into separated. -/
def ratioBill (s : Slot) : ℕˢ := s.m z.n

end Params

/-- Laws for `Flies`. Think: local matrix sends one lattice into
the other. `Sub` is `Flies` for identity matrix. -/
class FlightPage (z : Plates plain) : Prop where

  flies_zero (s p m n) : z.Flies s p m n 0

  flies_add {s p m n A B} :
    z.Flies s p m n A → z.Flies s p m n B → z.Flies s p m n (A+B)

  flies_neg {s p m n A} :
    z.Flies s p m n A → z.Flies s p m n (-A)

  flies_mul {s p m n o A B} :
    z.Flies s p n o A → z.Flies s p m n B → z.Flies s p m o (A*B)

  flies_res {s t p m n A} :
    z.Live s → t ≤ s → z.Flies s p m n A → z.Flies t p m n A

  flies_ok {s p m n A} :
    z.Flies s p m n A → z.OkLocal (z.vertical p (z.powMat p (m.shift-n.shift)) * A)

  flies_sep {p : HPrime} {m n : Mode} {A : z.localMat p} :
    z.OkLocal A → m.shape ≤ n.shape → n.IsSep → n.shift ≤ m.shift →
      ∀ s, z.Flies s p m n A

  flies_coherent {p : HPrime} {m n : Mode} {A : z.localMat p} :
    z.OkLocal A → z.Coherent A → m.shape ≤ n.shape → n.shift ≤ m.shift →
      ∀ s, z.Flies s p m n A

  flies_twist (s p m e) : z.FliesV s p m (m.twist e) (z.powMat p e)

  sub_shape {m n : Mode} :
    m.shape ≤ n.shape → n.shift ≤ m.shift → ∀ s p, z.Sub s p m n

  sub_sep (s p) :
    z.Sub s p (Mode.sep.twist (z.sepBill s p)) .canon

  sub_ratio (s p) :
    z.Sub s p (Mode.ratio.twist (z.ratioBill s)) .sep

namespace Plates
export FlightPage (flies_zero flies_add flies_neg flies_mul flies_res flies_ok flies_sep
  flies_coherent flies_twist sub_shape sub_sep sub_ratio)
end Plates

end OAI.NumberTheory.RankCircuits.Square
