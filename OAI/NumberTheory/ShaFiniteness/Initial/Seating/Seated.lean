-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

/-!
# Colored seats

Splitting the hot categories according to a numbering of places. We carry
this predicate through the nonstandard construction to obtain the real Venue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

def seatPoint {J : NSA.Obj} (j : J) : IPred J := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ x => x = (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _)
  (fun ρ => (delta% ρ.2)) J (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty J) j) (IPred J) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 J q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                                        (q4.run i)) (q6 : Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q2 (q4.run i))
                                                        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7
                                                        (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ρ.2) J _ j _ q5 q7 q6 :); have q11 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type _) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ x => x = ρ.2) (Transfer.Prog.push
                                                        ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2) J (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty J) j) (IPred J) (fun i => ⟨⟨PUnit.unit, q2
                                                        (q4.run i)⟩, q5 i⟩) q10 q9 :); (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.discharge _ _ _ _ _ q3 q12 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q13 :)
                                                      exact Transfer.doneClose _ _ q15))

namespace Plates
variable {plain : Bool} (z : Plates plain)

structure Seats (p : HPrime) (I : Type) [Fintype I]
    (e : fixed I ⟶ᵢ z.k.fin p) (P : Palette z.H I) : Prop where
  red {a} (U : z.C.Zone a) (i) :
    (P.pick {i} (z.red₂ p U)).dim * Fintype.card I = (z.red₂ p U).dim
  masks {s m} : z.Live s → z.Valid m → ∀ i, P.proj {i} (z.Y s p m) =
    z.fly s p m m (z.mask (seatPoint (e (std i))))

def Seated : Prop :=
  ∀ (p : HPrime), z.Has p → ∀ (I : Type) [Fintype I] [Nonempty I]
    (e : fixed I ⟶ᵢ z.k.fin p), (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × (I → FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2))) (fun ρ => Function.Bijective (delta% ρ.2)) (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => I → FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2)) (Arr (fixed I) (NF.fin z.k p)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) e)) →
    ∃ P, z.Seats p I e P

end Plates
end OAI.NumberTheory.RankCircuits.Square
