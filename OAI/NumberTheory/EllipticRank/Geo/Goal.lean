-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Env
public import OAI.NumberTheory.EllipticRank.Geo.Clock
public import OAI.NumberTheory.EllipticRank.SAM.Port
public import OAI.NumberTheory.EllipticRank.Housing.Action
public import OAI.NumberTheory.EllipticRank.Housing.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank.Housing

set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

/-- Activation property needed from Flux. -/
def Active (L : ℝˢ) {e : (fixed Env)} {S : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))} {V : C.Obj}
    (a : Action e S V) : Prop :=
  ∀ (g : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))), 
                      (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × ℝ) × Stock.Table (delta% (delta% ρ.1).2)) (fun ρ => Ready (delta% (delta% (delta% (delta% ρ.1).1).1).2)
                         (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)⁻¹ (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × ℝ) (fun ρ => Stock.Table (delta% (delta% ρ.1).2))
                        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
                        ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                        (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                        (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                        (fixed Env) Transfer.Prog.empty e) S) L) g)) → (a.gate g).ker = ⊥

/-- Failure of short-seed permutation expansion under activation hypotheses
(plus constraints on summation scale, length, and injectivity of
multiplication by two). -/
def Veto (L : ℝˢ) (e : (fixed Env)) (S : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))) : Prop :=
  ∀ {G : Scale} {kx : Sig G} {C : HX G kx} (h : EjS 2 ≤ G) (V : C.Obj),
    V.dim = 1 → (Hom.id V + Hom.id V).ker = ⊥ →
    ∀ a : Action e S V, Active L a → ¬ SAM.Port (clock h) V

/-- In explicit environment (so dependent transports can be handled
locally when plugging this into clients). -/
def Can (L : ℝˢ) (e : (fixed Env)) : Prop :=
  ∃ S : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)), 
                      (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Fits (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                        (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                        (fixed Env) Transfer.Prog.empty e) S)) ∧ Veto L e S

/-- Geo target: a fitting stock with veto. See `relative` in Geo/Relative. -/
def Goal : Prop :=
  ∀ L : ℝˢ, Large L → Can L (env L)

end OAI.NumberTheory.EllipticRank.Geo
