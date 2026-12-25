-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Ore
public import OAI.NumberTheory.EllipticRank.QBar.Base
public import OAI.NumberTheory.EllipticRank.XTR.Iter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Input

variable (z : Input)

abbrev Gauge := QGauge z.G z.P z.marks (z.G.res z.D) z.sig

def meanRoll [z.G.Small z.Ω] (f : z.Ω → z.G.R) :=
  Scale.sum f / z.G.res (hcard z.Ω)

set_option allowUnsafeReducibility true in
attribute [local reducible] Input.pair Input.pairShape in
/-- Acceptance predicate on coupon data. -/
def Accept {src fog dst : z.Reg} (x : z.Ore fog)
    (test : z.Ω ⟶ᵢ z.Map (z.pair src fog) dst) (S : ℝˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) × Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
    (delta% ρ.2))) × ℝ) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).accept { src := (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2), fog := (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2), noise := (delta% (delta% (delta% (delta% ρ.1).1).1).2), dst := fun x =>
                                                                                                                            (delta% (delta% (delta% ρ.1).1).2), test := (delta% (delta% ρ.1).2), S := (delta% ρ.2) }) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) × Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2)))
    (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) × Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
    (delta% ρ.2)) (Arr (Ω z) (Map z (pair z src fog) dst)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2))
    (fun ρ => Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (shapes z) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle
    (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) (Ore z fog) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% src.1)) (delta% fog.1)) x) (delta% dst.1)) test) S)

/-- Average of lengths for the coupon test. Used to charge arbitrary zones
(`Mill.cash`). -/
def gaugeAsk (q : z.Gauge) [z.G.Small z.Ω] {src fog dst : z.Reg}
    (U : q.C.Zone src) (N : q.C.Zone fog)
    (test : z.Ω → z.Map (z.pair src fog) dst) : z.G.R :=
  z.meanRoll fun w => ((U.prod N).image (test w)).dim

end Input

/-- Cold output signature. -/
structure Mill (z : Input) extends QGauge z.G z.P z.marks (z.G.res z.D) z.sig where
  δ_eq : δ = z.G.res z.d
  lip_eq : lip = z.G.res z.L
  idc (V : C.Obj) (N : ℕˢ) (lt : (N:ℝˢ) ≼ z.A) : V.IDC N
  /-- Depth-filtered enumeration. -/
  browse (n : ℕ) (a : z.Reg) : ℕˢ → C.Zone a
  legal_browse (n : ℕ) : Legal (browse n)
  enum_all {P : Probe} {a : P → z.Reg} (ha : Legal a)
      {U : ∀ p, C.Zone (a p)} (hu : Legal U) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : P ⟶ᵢ ℕˢ, ∀ p, browse n (a p) (i p) = U p
  vol_bound {a : z.Reg} (U : C.Zone a) : U.dim ≤ z.G.res (z.sz a)
  /-- Cold primitive zones. -/
  ingot {a : z.Reg} : z.Ore a → C.Zone a
  legal_ingot : Legal (fun (a : z.Reg) (x : z.Ore a) (_ : z.Fine x) => ingot x)
  proj_ingot {a b} {x : z.Ore a} {y : z.Ore b} (hx : z.Fine x)
    (f : z.Map a b) (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) × Bundle
      (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Projects (delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C
      (delta% (delta% ρ.1).2)) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (Input.Map z a b)
      (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => Bundle
      (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle
      (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) y) f))) :
    (ingot x).image f = ingot y
  prod_ingot {a b} {x : z.Ore a} {y : z.Ore b} (hx : z.Fine x) (hy : z.Fine y) :
    ingot (z.prodOre x y) = (ingot x).prod (ingot y)
  dim_ingot {a} {x : z.Ore a} (hx : z.Fine x) :
    z.normOre x =ₐ[z.G.v] (ingot x).dim.val
  ht_ingot {a} {x : z.Ore a} (hx : z.Fine x) :
    (ht (ingot x)).val ≤ₐ[z.G.v] z.feeOre x
  fee_ingot {a} {x : z.Ore a} (hx : z.Fine x) {b} (f : z.Map a b) :
    Oracle.master.eval (z.feeMap x f) =ₐ[z.G.v] ((ingot x).image f).dim.val
  cash [z.G.Small z.Ω] {src fog dst} {x : z.Ore fog} (hx : z.Fine x)
      {test : z.Ω ⟶ᵢ z.Map (z.pair src fog) dst} {S} (accept : z.Accept x test S)
      (U : C.Zone src) :
    let y : z.G.R := z.gaugeAsk toQGauge U (ingot x) test
    (lip * U.dim - 2 * lip * y - (1+δ) * ht U).val ≤ₐ[z.G.v] S

namespace Mill

variable {z : Input} (m : Mill z)

/-- With eligibility proof (for the legality tactic). -/
abbrev useOre {a} (x : z.Ore a) (_ : z.Fine x) := m.ingot x

theorem legal_useOre : Legal (@useOre z m) := m.legal_ingot

end Mill

theorem Input.legal_meanRoll (z : Input) [z.G.Small z.Ω] : Legal z.meanRoll := by
  unfold meanRoll
  simp only [div_eq_mul_inv]
  have sumLegal : Legal (Scale.sum (G := z.G) (I := z.Ω)) := by
    let : HFinite z.Ω := z.G.small_hFinite z.Ω
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (Ω z) → Scale.R z.G), Plot x → Plot fun i => Scale.sum (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
    refine fun J f hf => (?_ : Plot fun i => Scale.sum (f i))
    exact plot_reval (K := fun _ : J => z.Ω) (by exact Transfer.Prog.plot_readType ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.roll.Ω) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J))
      (by exact legal_auto (HMeasure.count (HFinset.univ (Ω z))) J) hf
  exact fun I =>
          plot_fun fun J r x a =>
            Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (sumLegal J) ‹Plot x›))
              (legal_auto (Scale.res z.G ↑(hcard (Ω z)))⁻¹ J)
