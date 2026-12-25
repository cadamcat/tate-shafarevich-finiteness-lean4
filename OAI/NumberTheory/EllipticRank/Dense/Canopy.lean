-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Dense.Grid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
set_option synthInstance.maxSize 4096

def logUnit (n : ℕˢ) : ℕˢ := @Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast (delta% ρ.2)) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2)
  (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)))))))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (fixed ℕ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌊Nat.cast ρ.2 / Real.log 2⌋₊) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                    (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                  exact Transfer.doneClose _ _ q9))

def base (n : ℕˢ) : ℕˢ := 2 ^ logUnit n

/-- The strut for `d`. Used with powers of base. -/
def GridMotor.slide {z : Chassis} (g : GridMotor z) (d : ℕˢ) :
    z.sigX.Arr z.w z.w :=
  g.strut (d • 1)

/-- Canopy conditions. -/
structure Canopy {z : Sheets true} (g : GridAction z) (W : ℕˢ) : Prop where
  large : 1 ≺ₐ[z.d.v] (W : ℝˢ)
  mod : z.G.Mod W
  zero : g.slide (base z.n ^ W) = 0
  last : (z.v 1).ker (g.slide (base z.n ^ (W-1))) = ⊥
  cap (X : z.C.Zone z.w) : X.dim ≤ z.G.res W * z.unit

end OAI.NumberTheory.RankCircuits.Square
