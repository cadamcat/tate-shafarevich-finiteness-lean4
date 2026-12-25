-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Supply
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.OffBook
public import OAI.NumberTheory.RankCircuits.Rectangle.MaskPage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096

namespace Playhouse
variable (z : Playhouse)

def coupon (s : Slot) (p : HPrime) (r : ℝˢ) : Prop :=
  ∃ m : ℕˢ, (Transfer.Prog.readProp ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × Nat.Primes) × ℕ) × ℝ) (fun ρ => Scenery.sale (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) s) p) m) r)) ∧
    m ≤ z.high.booking ∧
    m * p.log ≤ z.n * z.high.floorWide

/-- Nil-column rebates, before the rectangular sale wrappers.
Per slot, one internal table of savings; summed accuracy through Ceiling.
Proved in Payback. -/
def NilSale :=
  ∀ s, z.high.Live s → z.high.Dyad s →
    ∃ save : hPrimes ⟶ᵢ (fixed ℝ),
      (∀ p, z.high.Has p → z.coupon s p (save p)) ∧
        s.t*s.nu*(z.k.rd/2) ≤ₐ[Ceiling.v] hsumOn z.primes (fun p => save p)

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
