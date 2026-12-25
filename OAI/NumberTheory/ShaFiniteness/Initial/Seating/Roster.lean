-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Seated
public import OAI.NumberTheory.EllipticRank.Ambient.Delivered

/-!
# Seated delivery
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square NSA
set_option synthInstance.maxSize 4096

def Roster : Prop :=
  ∃ K0 : ℝ, 10^12 ≤ K0 ∧ ∀ s : Soundstage,
    s.K0 = (std K0) → (Transfer.Prog.readProp ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => ∃ (i : (delta% ρ.2).K), i ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1)) (Transfer.Prog.push PUnit.{1} (fun
      (ρ : PUnit.{1}) => StationField) (fixed StationField) Transfer.Prog.empty (delta% s.toStageData.1))) →
    ∃ (z : Playhouse) (b : Showpiece z),
      z.sound = s ∧ b.Premiere ∧ Gauges (b.plates .mid .big) ∧ (b.plates .mid .big).Seated

end OAI.NumberTheory.EllipticRank.Casting
