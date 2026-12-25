-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Law
public import OAI.NumberTheory.EllipticRank.Flux.Target
public import OAI.NumberTheory.EllipticRank.Housing.Closure
public import OAI.NumberTheory.EllipticRank.XTR.Input

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

open Housing Classical
variable {env : (fixed Env)} {S : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env))}

/-- Housing action with compatibility and approximate activation. -/
structure Motion (p : Job m) (env : (fixed Env)) (S : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env))) where
  action : Action env S p.V
  good_scalar : ∀ s : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)), 
                                   (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                     ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2))
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                     (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                     (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                     Env) (fixed Env) Transfer.Prog.empty env) S) s)) → p.Good (action.scalar s)
  good_gate : ∀ g : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)), 
                                (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                  ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                  (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                  (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                  Env) (fixed Env) Transfer.Prog.empty env) S) g)) → p.Good (action.gate g)
  tolInv : ℝˢ
  activate : ∀ g : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)), 
                               (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                 ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                 (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                 (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                 (fixed Env) Transfer.Prog.empty env) S) g)) → 
                                             (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × ℝ) × Stock.Table (delta% (delta% ρ.1).2)) (fun ρ => Ready (delta% (delta% (delta% (delta% ρ.1).1).1).2)
                                                (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)⁻¹ (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × ℝ) (fun ρ => Stock.Table
                                               (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ =>
                                               Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env))
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => ℝ) (fixed ℝ)
                                               (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S) tolInv) g)) →
    activateScale.Tiny (action.gate g).ker.dim.val

variable (r : Motion p env S)

theorem scalar_ok {s : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S))} (
                                     h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                       ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar
                                       (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                       (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S) s))) : Mobile (r.action.scalar s) :=
  Moves.good (r.good_scalar s h)

theorem gate_ok {g : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S))} (
                                  h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                    ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                    (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                    (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                    Env) (fixed Env) Transfer.Prog.empty env) S) g))) : Mobile (r.action.gate g) :=
  Moves.good (r.good_gate g h)

def scalar (s : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
  (fixed Env) Transfer.Prog.empty env) S))) : w.stone ⟶ₕ w.stone :=
  if h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock
    (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock
    (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
    (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S) s)) then w.compile _ (scalar_ok r h) else 0

def gate (g : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
  (fixed Env) Transfer.Prog.empty env) S))) : w.stone ⟶ₕ w.stone :=
  if h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock
    (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock
    (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
    (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S) g)) then w.compile _ (gate_ok r h) else 0

theorem scalar_eq {s : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S))} (
                                     h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                       ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar
                                       (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                       (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S) s))) :
    w.scalar r s = w.compile _ (scalar_ok r h) := dif_pos h

theorem gate_eq {g : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S))} (
                                  h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                    ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                    (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                    (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                    Env) (fixed Env) Transfer.Prog.empty env) S) g))) :
    w.gate r g = w.compile _ (gate_ok r h) := dif_pos h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Compiled Housing action (compile on the required domains, zero elsewhere). -/
def action : Action env S w.stone where
  scalar := w.scalar r
  gate := w.gate r
  legal_scalar := by unfold scalar; (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 _ _
                                     let q5 := fun (ρ : (_ : PUnit.{1}) × Env) => Stock ρ.2.d
                                     let q6 := fun (ρ : Sigma q5) => Stock.Scalar ρ.2
                                     let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env
                                     let q8 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) q5 (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) q5 q7) q7 S
                                     let q9 := Transfer.Prog.readType (Sigma q5) q6 q8
                                     let q12 := fun (ρ : Sigma q6) => Scalar ρ.1.2 ρ.2
                                     have q18 := Input.instLightGMarks z
                                     have q27 := @high _ qi1
                                     let q28 := stone w
                                     let q29 := w.K.zoneSpace
                                     have q30 := @scalar_ok _ qi1 m p env S r
                                     have q36 := @Hom.instAllLegal compileScale (Little.sig compileScale) w.K q28 q28
                                     have q42 := fun (q40 : NSA.Obj.El q9) (q41 : Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 q40)) => @scalar_ok _ qi1 m p _ _ r _ q41
                                     exact fun (q1 : Probe) => have q39 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q9) (q10 : Plot q4) => have q11 := (@legal_auto _ _ _
                                       (NSA.instAllLegalEl (fixed (Option (Sigma q5)))) q8 q2 :); have q13 := (Transfer.Prog.plot_readProp _ q12 (Transfer.Prog.plot_push _ q6 q11 q10) :); have q26 := (fun (q14 : Probe) (q15 : NSA.Obj.El
                                       (Arr q14.obj q2.obj)) (q16 : ∀ (j : NSA.Obj.El q14.obj), Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 (ieval q15 j)))) (q17 : Plot q16) =>
                                       have q19 := (@Action.legal_scalar z.G (Input.sig z) m.C env S p.V r.action q14 :); have q20 := (Plot.app (@legal_ieval_const q14.obj q2.obj q15 q14) (plot_id q14) :); have q21 := (Plot.app q19
                                       (Plot.app (Plot.asLegal q10 q14) q20) :); have q22 := (Plot.app (@legal_compile _ qi1 m p d b w q14) q21 :); have q24 := (fun (q23 : NSA.Obj.El q14.obj) => @scalar_ok _ qi1 m p _ _ r _ (q16 q23) :);
                                       (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (@plot_proof q14 _ q24) :) :); have q31 := (@plot_fun q2 (fun i => Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i))) (fun i x =>
                                       Hom q28 q28) (trivialSpace Unit) q29 (fun i => instLawTrivialSpaceUnit (Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i)))) (fun i x => Hom.instLawZoneSpace)
                                       (fun i h => compile w (r.action.scalar (q4 i)) (q30 h)) q26 :); have q37 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q2.obj)) (q34 : ∀ (j : NSA.Obj.El q32.obj), ¬Transfer.Prog.readProp
                                       (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 (ieval q33 j)))) (q35 : Plot q34) => @legal_auto _ _ _ q36 0 q32 :); have q38 := (@plot_fun q2 (fun i => ¬Transfer.Prog.readProp
                                       (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i))) (fun i x => Hom q28 q28) (trivialSpace Unit) q29 (fun i => instLawTrivialSpaceUnit ¬Transfer.Prog.readProp (Sigma q6) q12
                                       (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => 0) q37 :); (plot_dite q13 q31 q38 :) :);
                                       (@plot_fun q1 (fun i => NSA.Obj.El q9) (fun i x => Hom q28 q28) (internalSpace Dyn) q29 (fun i => instLawElInternalSpaceDyn q9) (fun i x => Hom.instLawZoneSpace) (fun i s =>
                                          if h : Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 s) then compile w (r.action.scalar s) (q42 s h) else 0) q39 :))
  legal_gate := by unfold gate; (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _ _
                                 let q5 := fun (ρ : (_ : PUnit.{1}) × Env) => Stock ρ.2.d
                                 let q6 := fun (ρ : Sigma q5) => Stock.Table ρ.2
                                 let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env
                                 let q8 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) q5 (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) q5 q7) q7 S
                                 let q9 := Transfer.Prog.readType (Sigma q5) q6 q8
                                 let q12 := fun (ρ : Sigma q6) => Gate ρ.1.2 ρ.2
                                 have q18 := Input.instLightGMarks z
                                 have q27 := @high _ qi1
                                 let q28 := stone w
                                 let q29 := w.K.zoneSpace
                                 have q30 := @gate_ok _ qi1 m p env S r
                                 have q36 := @Hom.instAllLegal compileScale (Little.sig compileScale) w.K q28 q28
                                 have q42 := fun (q40 : NSA.Obj.El q9) (q41 : Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 q40)) => @gate_ok _ qi1 m p _ _ r _ q41
                                 exact fun (q1 : Probe) => have q39 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q9) (q10 : Plot q4) => have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                   (fixed (Option (Sigma q5)))) q8 q2 :); have q13 := (Transfer.Prog.plot_readProp _ q12 (Transfer.Prog.plot_push _ q6 q11 q10) :); have q26 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q2.obj))
                                   (q16 : ∀ (j : NSA.Obj.El q14.obj), Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 (ieval q15 j)))) (q17 : Plot q16) => have q19 := (@Action.legal_gate z.G
                                   (Input.sig z) m.C env S p.V r.action q14 :); have q20 := (Plot.app (@legal_ieval_const q14.obj q2.obj q15 q14) (plot_id q14) :); have q21 := (Plot.app q19 (Plot.app (Plot.asLegal q10 q14) q20) :);
                                   have q22 := (Plot.app (@legal_compile _ qi1 m p d b w q14) q21 :); have q24 := (fun (q23 : NSA.Obj.El q14.obj) => @gate_ok _ qi1 m p _ _ r _ (q16 q23) :); (@Plot.app _ _ _ _ _ _ _ _ q22 q24
                                   (@plot_proof q14 _ q24) :) :); have q31 := (@plot_fun q2 (fun i => Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i))) (fun i x => Hom q28 q28) (trivialSpace Unit) q29
                                   (fun i => instLawTrivialSpaceUnit (Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i)))) (fun i x => Hom.instLawZoneSpace) (fun i h => compile w (r.action.gate (q4 i))
                                   (q30 h)) q26 :); have q37 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q2.obj)) (q34 : ∀ (j : NSA.Obj.El q32.obj), ¬Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4
                                   (ieval q33 j)))) (q35 : Plot q34) => @legal_auto _ _ _ q36 0 q32 :); have q38 := (@plot_fun q2 (fun i => ¬Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i))) (fun i x =>
                                   Hom q28 q28) (trivialSpace Unit) q29 (fun i => instLawTrivialSpaceUnit ¬Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 (q4 i))) (fun i x => Hom.instLawZoneSpace) (fun i h =>
                                   0) q37 :); (plot_dite q13 q31 q38 :) :); (@plot_fun q1 (fun i => NSA.Obj.El q9) (fun i x => Hom q28 q28) (internalSpace Dyn) q29 (fun i => instLawElInternalSpaceDyn q9) (fun i x => Hom.instLawZoneSpace)
                                                                               (fun i g => if h : Transfer.Prog.readProp (Sigma q6) q12 (Transfer.Prog.push (Sigma q5) q6 q9 q8 g) then compile w (r.action.gate g) (q42 g h) else 0) q39 :))
  identity := by
    rw [scalar_eq w r, ← compile_id]
    · exact w.compile_congr _ _ r.action.identity
    · (suffices q0 : ∀ {env : Env} {S : Stock env.d}, Scalar S (Stock.identity S) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env
          let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7) q7 S
          let q20 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q19
          have q25 := fun (q8 : ShelfModel.Stage) => have q23 := (fun (q9 : ShelfModel.Sample → Env) (q10 : Rep q8 env q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ q9
            (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q11 :); have q22 := (fun (q13 : Reidx q8) (q14 : (i : ShelfModel.Sample) → Stock (q9 (q13.run i)).d)
            (q15 : Rep q13.stage S q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ (fun i => q9 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q10 q13) :);
            have q17 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7) _ S _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Stock.Scalar ρ.2) _ _ q17 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.2) (fun ρ => Stock.identity ρ.2) _ q20 _ q17 q18 :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _ _ _ _ q12 q22 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Env) q23 :)
          have q27 := Transfer.doneClose _ _ q25
          have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 env q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
            (q6 : Rep q4.stage S q5) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push _ _ _ _ q7 S _ q5 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ env _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ env q2 q3 q4)) q6) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
            (Rep.reidx q3 q4) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7) _ S _ q5 q28 q6 :); have q30 := (Transfer.Prog.models_push _
            (fun ρ => Stock.Scalar ρ.2) q20 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (fun ρ => Stock.identity ρ.2) q19 q20 q27) _ (fun i => Stock.identity (q5 i)) q29 q26 :);
            have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => @q0 (q2 (q4.run q32)) (q5 q32) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q31 q33) :) :);
            have q36 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q36 :);
            (Transfer.discharge _ _ _ _ _ q37 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q38 :)
          exact Transfer.doneClose _ _ q40); clear env S r action; intro env S); exact Scalar.identity
  mul {a b} h k := by
    rw [scalar_eq w r, scalar_eq w r h,scalar_eq w r k, ← compile_comp]
    · exact w.compile_congr _ _ (r.action.mul h k)
    · (suffices q0 : ∀ {env : Env} {S : Stock env.d} {a : Stock.Scalar S}, Scalar S a → ∀ {b : Stock.Scalar S}, Scalar S b → Scalar S (Stock.mul S a b) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Env
          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q4 Transfer.Prog.empty env
          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8
          let q16 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q9 q8 S
          let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q16
          have q69 := fun (q38 : ShelfModel.Stage) => have q67 := (fun (q39 : ShelfModel.Sample → Env) (q40 : Rep q38 env q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q39
            (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q41 :); have q66 := (fun (q43 : Reidx q38) (q44 : (i : ShelfModel.Sample) → Stock (q39 (q43.run i)).d)
            (q45 : Rep q43.stage S q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q39 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q40 q43) :);
            have q47 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ q44 q46 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q47 :); have q65 := (fun (q49 : Reidx q43.stage)
            (q50 : (i : ShelfModel.Sample) → Stock.Scalar (q44 (q49.run i))) (q51 : Rep q49.stage a q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q39 (q43.run (q49.run i)))
            (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q40 q43) q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q44 (q49.run i)) q52 (Rep.reidx q45 q49) :);
            have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q53 :); have q64 := (fun (q55 : Reidx q49.stage) (q56 : (i : ShelfModel.Sample) → Stock.Scalar (q44 (q49.run (q55.run i)))) (q57 : Rep q55.stage b q56) =>
            have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q40 q43) q49) q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q39 (q43.run (q49.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q58 :);
            have q60 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q44 (q49.run (q55.run i))) q59 (@Rep.reidx _ q9 _ S _ (Rep.reidx q45 q49) q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
            Stock.Scalar ρ.2) q17 _ a _ (fun i => q50 (q55.run i)) q60 (Rep.reidx q51 q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q17 _ b _ q56 q61 q57 :); have q63 := (Transfer.Prog.fits _ (fun ρ =>
            Stock.Scalar ρ.1.1.2) (fun ρ => Stock.mul ρ.1.1.2 ρ.1.2 ρ.2) _ q17 _ q62 (@Transfer.Prog.rep_readType _ _ _ q16 _ q60) :); (Transfer.doneBase q55.stage _ q63 :) :); (Transfer.discharge _ _ _ _ _ q54 q64 :) :);
            (Transfer.discharge _ _ _ _ _ q48 q65 :) :); (Transfer.discharge _ _ _ _ _ q42 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Env) q67 :)
          let q76 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Scalar ρ.2) (fun ρ => Stock.Scalar ρ.1.2) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ =>
            Stock.Scalar ρ.2) q17 q16 a) b
          have q77 := Transfer.doneClose _ _ q69
          have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 env q2) => have q87 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Stock (q2 (q5.run i)).d)
            (q7 : Rep q5.stage S q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _
            (fun ρ => Stock ρ.2.d) q9 _ S _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q11 :); have q86 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Stock.Scalar (q6
            (q13.run i))) (q15 : Rep q13.stage a q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run i)) q18 (Rep.reidx q7 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ a _ q14 q19 q15 :);
            have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q20 :); have q85 := (fun (q22 : Reidx q13.stage) (q23 : ∀ (i : ShelfModel.Sample), Scalar (q6 (q13.run (q22.run i))) (q14 (q22.run i))) =>
            have q24 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q22) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run i))) q24 (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q22) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Stock.Scalar ρ.2) _ _ q25 :); have q84 := (fun (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → Stock.Scalar (q6 (q13.run (q22.run (q27.run i))))) (q29 : Rep q27.stage b q28) => have q30 := (Rep.reidx (Rep.reidx
            (Rep.reidx (Rep.reidx q3 q5) q13) q22) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q30 :);
            have q32 := (Rep.reidx (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q22) q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run (q27.run i)))) q31 q32 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ b _ q28 q33 q29 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q34 :); have q83 := (fun (q36 : Reidx q27.stage)
            (q37 : ∀ (i : ShelfModel.Sample), Scalar (q6 (q13.run (q22.run (q27.run (q36.run i))))) (q28 (q36.run i))) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run (q27.run
            (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ env _ q30 q36) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run (q27.run (q36.run i))))) q70
            (Rep.reidx q32 q36) :); have q72 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q22) q27) q36 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ a _ (fun i => q14 (q22.run (q27.run (q36.run i)))) q71 q72 :);
            have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q17 _ b _ (fun i => q28 (q36.run i)) q73 (@Rep.reidx _ q17 _ b q28 q29 q36) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q69) _ q74 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ (Transfer.Prog.read
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Scalar ρ.2) × Stock.Scalar ρ.1.2) (fun ρ => Stock.Scalar ρ.1.1.2) (fun ρ => Stock.mul ρ.1.1.2 ρ.1.2 ρ.2) q76 q17 q77) _ (fun i => Stock.mul (q6 (q13.run (q22.run
            (q27.run (q36.run i))))) (q14 (q22.run (q27.run (q36.run i)))) (q28 (q36.run i))) q71 q75 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q78 :); have q81 := (fun (q80 : ShelfModel.Sample) => q0 (q23
            (q27.run (q36.run q80))) (q37 q80) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q79 q81) :) :); (Transfer.dischargeProof _ _ _ k _ q35 q83 :) :); (Transfer.discharge _ _ _ _ _ q26 q84 :) :);
            (Transfer.dischargeProof _ _ _ h _ q21 q85 :) :); (Transfer.discharge _ _ _ _ _ q12 q86 :) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q88 :); (Transfer.discharge _ _ _ _ _ q89 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q90 :)
          exact Transfer.doneClose _ _ q92); clear env S r action a b h k; intro env S a h b k); exact h.mul k
  add_scalar h k l := by
    rw [scalar_eq w r, scalar_eq w r h,scalar_eq w r k, ← compile_add]
    · exact w.compile_congr _ _ (r.action.add_scalar h k l)
    · (suffices q0 : ∀ {env : Env} {S : Stock env.d} {a b : Stock.Scalar S}, Scalar S (a + b) → Scalar S (a + b) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          let q4 := fixed Env
          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q4 Transfer.Prog.empty env
          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8
          let q16 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q9 q8 S
          let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q16
          have q62 := fun (q31 : ShelfModel.Stage) => have q60 := (fun (q32 : ShelfModel.Sample → Env) (q33 : Rep q31 env q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q32
            (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q34 :); have q59 := (fun (q36 : Reidx q31) (q37 : (i : ShelfModel.Sample) → Stock (q32 (q36.run i)).d)
            (q38 : Rep q36.stage S q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q32 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q33 q36) :);
            have q40 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ q37 q39 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q40 :); have q58 := (fun (q42 : Reidx q36.stage)
            (q43 : (i : ShelfModel.Sample) → Stock.Scalar (q37 (q42.run i))) (q44 : Rep q42.stage qi1 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q32 (q36.run (q42.run i)))
            (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q33 q36) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q37 (q42.run i)) q45 (Rep.reidx q38 q42) :);
            have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q46 :); have q57 := (fun (q48 : Reidx q42.stage) (q49 : (i : ShelfModel.Sample) → Stock.Scalar (q37 (q42.run (q48.run i))))
            (q50 : Rep q48.stage qi2 q49) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q36) q42) q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q32 (q36.run (q42.run (q48.run i))))
            (@Transfer.Prog.models_empty q48.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q37 (q42.run (q48.run i))) q52 (@Rep.reidx _ q9 _ S _ (Rep.reidx q38 q42) q48) :);
            have q54 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ qi1 _ (fun i => q43 (q48.run i)) q53 (Rep.reidx q44 q48) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
            Stock.Scalar ρ.1.2) q17 _ qi2 _ q49 q54 q50 :); have q56 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) _ q17 _ q55 (@Transfer.Prog.rep_readType _ _ _ q16 _ q53) :);
            (Transfer.doneBase q48.stage _ q56 :) :); (Transfer.discharge _ _ _ _ _ q47 q57 :) :); (Transfer.discharge _ _ _ _ _ q41 q58 :) :); (Transfer.discharge _ _ _ _ _ q35 q59 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Env) q60 :)
          let q70 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Scalar ρ.2) (fun ρ => Stock.Scalar ρ.1.2) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ =>
            Stock.Scalar ρ.2) q17 q16 qi1) qi2
          have q71 := Transfer.doneClose _ _ q62
          have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 env q2) => have q79 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Stock (q2 (q5.run i)).d)
            (q7 : Rep q5.stage S q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _
            (fun ρ => Stock ρ.2.d) q9 _ S _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q11 :); have q78 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Stock.Scalar (q6
            (q13.run i))) (q15 : Rep q13.stage qi1 q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run i)) q18 (Rep.reidx q7 q13) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q19 :); have q77 := (fun
            (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Stock.Scalar (q6 (q13.run (q21.run i)))) (q23 : Rep q21.stage qi2 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run
            (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q21.run i))) q24
            (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ qi1 _ (fun i => q14 (q21.run i)) q25 (Rep.reidx q15 q21) :); have q27 := (Transfer.Prog.models_push _
            (fun ρ => Stock.Scalar ρ.1.2) q17 _ qi2 _ q22 q26 q23 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.1.2 (ρ.1.2 + ρ.2)) _ _ q27 :); have q76 := (fun (q29 : Reidx q21.stage)
            (q30 : ∀ (i : ShelfModel.Sample), Scalar (q6 (q13.run (q21.run (q29.run i)))) (q14 (q21.run (q29.run i)) + q22 (q29.run i))) => have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) q29 :);
            have q64 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q21.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q63 :); have q65 := (Rep.reidx (@Rep.reidx _ q9 _ S _
            (Rep.reidx q7 q13) q21) q29 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q21.run (q29.run i)))) q64 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
            Stock.Scalar ρ.2) q17 _ qi1 _ (fun i => q14 (q21.run (q29.run i))) q66 (Rep.reidx (Rep.reidx q15 q21) q29) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q17 _ qi2 _ (fun i => q22 (q29.run i)) q67
            (Rep.reidx q23 q29) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q68 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ (Transfer.Prog.read
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Scalar ρ.2) × Stock.Scalar ρ.1.2) (fun ρ => Stock.Scalar ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) q70 q17 q71) _ (fun i => q14 (q21.run (q29.run i)) + q22
            (q29.run i)) q66 q69 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q72 :); have q75 := (Transfer.finish _ _ q73 (fun (q74 : ShelfModel.Sample) => q0 (q30 q74)) :);
            (Transfer.doneBase q29.stage _ q75 :) :); (Transfer.dischargeProof _ _ _ l _ q28 q76 :) :); (Transfer.discharge _ _ _ _ _ q20 q77 :) :); (Transfer.discharge _ _ _ _ _ q12 q78 :) :); have q80 := (Transfer.Prog.models_push _
            (fun ρ => Env) q4 _ env _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q82 :)
          exact Transfer.doneClose _ _ q84); rename_i qc1 qc0; clear env S r action qc1 qc0 h k l; intro env S _ _ l); exact l
  add_gate h k l := by
    rw [gate_eq w r, gate_eq w r h,gate_eq w r k, ← compile_add]
    · exact w.compile_congr _ _ (r.action.add_gate h k l)
    · (suffices q0 : ∀ {env : Env} {S : Stock env.d} {a b : Stock.Table S}, Gate S (a + b) → Gate S (a + b) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          let q4 := fixed Env
          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q4 Transfer.Prog.empty env
          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8
          let q16 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q9 q8 S
          let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) q16
          have q62 := fun (q31 : ShelfModel.Stage) => have q60 := (fun (q32 : ShelfModel.Sample → Env) (q33 : Rep q31 env q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q32
            (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q34 :); have q59 := (fun (q36 : Reidx q31) (q37 : (i : ShelfModel.Sample) → Stock (q32 (q36.run i)).d)
            (q38 : Rep q36.stage S q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q32 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q33 q36) :);
            have q40 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ q37 q39 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q40 :); have q58 := (fun (q42 : Reidx q36.stage)
            (q43 : (i : ShelfModel.Sample) → Stock.Table (q37 (q42.run i))) (q44 : Rep q42.stage qi1 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q32 (q36.run (q42.run i)))
            (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q33 q36) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q37 (q42.run i)) q45 (Rep.reidx q38 q42) :);
            have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q46 :); have q57 := (fun (q48 : Reidx q42.stage) (q49 : (i : ShelfModel.Sample) → Stock.Table (q37 (q42.run (q48.run i)))) (q50 : Rep q48.stage qi2 q49) =>
            have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q36) q42) q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q32 (q36.run (q42.run (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) q51 :);
            have q53 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q37 (q42.run (q48.run i))) q52 (@Rep.reidx _ q9 _ S _ (Rep.reidx q38 q42) q48) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
            Stock.Table ρ.2) q17 _ qi1 _ (fun i => q43 (q48.run i)) q53 (Rep.reidx q44 q48) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q17 _ qi2 _ q49 q54 q50 :); have q56 := (Transfer.Prog.fits _ (fun ρ =>
            Stock.Table ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) _ q17 _ q55 (@Transfer.Prog.rep_readType _ _ _ q16 _ q53) :); (Transfer.doneBase q48.stage _ q56 :) :); (Transfer.discharge _ _ _ _ _ q47 q57 :) :);
            (Transfer.discharge _ _ _ _ _ q41 q58 :) :); (Transfer.discharge _ _ _ _ _ q35 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Env) q60 :)
          let q70 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Table ρ.2) (fun ρ => Stock.Table ρ.1.2) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ =>
            Stock.Table ρ.2) q17 q16 qi1) qi2
          have q71 := Transfer.doneClose _ _ q62
          have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 env q2) => have q79 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Stock (q2 (q5.run i)).d)
            (q7 : Rep q5.stage S q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _
            (fun ρ => Stock ρ.2.d) q9 _ S _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q11 :); have q78 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Stock.Table (q6
            (q13.run i))) (q15 : Rep q13.stage qi1 q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run i)) q18 (Rep.reidx q7 q13) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q19 :); have q77 := (fun
            (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Stock.Table (q6 (q13.run (q21.run i)))) (q23 : Rep q21.stage qi2 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run
            (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q21.run i))) q24
            (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q17 _ qi1 _ (fun i => q14 (q21.run i)) q25 (Rep.reidx q15 q21) :); have q27 := (Transfer.Prog.models_push _
            (fun ρ => Stock.Table ρ.1.2) q17 _ qi2 _ q22 q26 q23 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.1.2 (ρ.1.2 + ρ.2)) _ _ q27 :); have q76 := (fun (q29 : Reidx q21.stage) (q30 : ∀ (i : ShelfModel.Sample), Gate
            (q6 (q13.run (q21.run (q29.run i)))) (q14 (q21.run (q29.run i)) + q22 (q29.run i))) => have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) q29 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
            Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q21.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q63 :); have q65 := (Rep.reidx (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q21) q29 :);
            have q66 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q21.run (q29.run i)))) q64 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q17 _ qi1 _ (fun i => q14
            (q21.run (q29.run i))) q66 (Rep.reidx (Rep.reidx q15 q21) q29) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q17 _ qi2 _ (fun i => q22 (q29.run i)) q67 (Rep.reidx q23 q29) :);
            have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q68 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q17 _ (Transfer.Prog.read
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Table ρ.2) × Stock.Table ρ.1.2) (fun ρ => Stock.Table ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) q70 q17 q71) _ (fun i => q14 (q21.run (q29.run i)) + q22
            (q29.run i)) q66 q69 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q72 :); have q75 := (Transfer.finish _ _ q73 (fun (q74 : ShelfModel.Sample) => q0 (q30 q74)) :);
            (Transfer.doneBase q29.stage _ q75 :) :); (Transfer.dischargeProof _ _ _ l _ q28 q76 :) :); (Transfer.discharge _ _ _ _ _ q20 q77 :) :); (Transfer.discharge _ _ _ _ _ q12 q78 :) :); have q80 := (Transfer.Prog.models_push _
            (fun ρ => Env) q4 _ env _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q80 :); (Transfer.discharge _ _ _ _ _ q81 q79 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q82 :)
          exact Transfer.doneClose _ _ q84); rename_i qc1 qc0; clear env S r action qc1 qc0 h k l; intro env S _ _ l); exact l
  post {u a} h k := by
    rw [gate_eq w r, scalar_eq w r h,gate_eq w r k, ← compile_comp]
    · exact w.compile_congr _ _ (r.action.post h k)
    · (suffices q0 : ∀ {env : Env} {S : Stock env.d} {u : Stock.Scalar S}, Scalar S u → ∀ {a : Stock.Table S}, Gate S a → Gate S (Stock.post S u a) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Env
          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q4 Transfer.Prog.empty env
          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8
          let q16 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q9 q8 S
          let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q16
          let q30 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) q16
          have q70 := fun (q39 : ShelfModel.Stage) => have q68 := (fun (q40 : ShelfModel.Sample → Env) (q41 : Rep q39 env q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q40
            (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q67 := (fun (q44 : Reidx q39) (q45 : (i : ShelfModel.Sample) → Stock (q40 (q44.run i)).d)
            (q46 : Rep q44.stage S q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q40 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q41 q44) :);
            have q48 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ q45 q47 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q48 :); have q66 := (fun (q50 : Reidx q44.stage)
            (q51 : (i : ShelfModel.Sample) → Stock.Scalar (q45 (q50.run i))) (q52 : Rep q50.stage u q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q40 (q44.run (q50.run i)))
            (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q41 q44) q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q45 (q50.run i)) q53 (Rep.reidx q46 q50) :);
            have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q54 :); have q65 := (fun (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Stock.Table (q45 (q50.run (q56.run i)))) (q58 : Rep q56.stage a q57) =>
            have q59 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q44) q50) q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q40 (q44.run (q50.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) q59 :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q45 (q50.run (q56.run i))) q60 (@Rep.reidx _ q9 _ S _ (Rep.reidx q46 q50) q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
            Stock.Scalar ρ.2) q17 _ u _ (fun i => q51 (q56.run i)) q61 (Rep.reidx q52 q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q30 _ a _ q57 q62 q58 :); have q64 := (Transfer.Prog.fits _ (fun ρ =>
            Stock.Table ρ.1.1.2) (fun ρ => Stock.post ρ.1.1.2 ρ.1.2 ρ.2) _ q30 _ q63 (@Transfer.Prog.rep_readType _ _ _ q16 _ q61) :); (Transfer.doneBase q56.stage _ q64 :) :); (Transfer.discharge _ _ _ _ _ q55 q65 :) :);
            (Transfer.discharge _ _ _ _ _ q49 q66 :) :); (Transfer.discharge _ _ _ _ _ q43 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Env) q68 :)
          let q77 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Scalar ρ.2) (fun ρ => Stock.Table ρ.1.2) q30 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ =>
            Stock.Scalar ρ.2) q17 q16 u) a
          have q78 := Transfer.doneClose _ _ q70
          have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 env q2) => have q88 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Stock (q2 (q5.run i)).d)
            (q7 : Rep q5.stage S q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _
            (fun ρ => Stock ρ.2.d) q9 _ S _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q11 :); have q87 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Stock.Scalar (q6
            (q13.run i))) (q15 : Rep q13.stage u q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run i)) q18 (Rep.reidx q7 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ u _ q14 q19 q15 :);
            have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q20 :); have q86 := (fun (q22 : Reidx q13.stage) (q23 : ∀ (i : ShelfModel.Sample), Scalar (q6 (q13.run (q22.run i))) (q14 (q22.run i))) =>
            have q24 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q22) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run i))) q24 (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q22) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Stock.Table ρ.2) _ _ q25 :); have q85 := (fun (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → Stock.Table (q6 (q13.run (q22.run (q27.run i))))) (q29 : Rep q27.stage a q28) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q5) q13) q22) q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q31 :); have q33 := (Rep.reidx
            (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q22) q27 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run (q27.run i)))) q32 q33 :); have q35 := (Transfer.Prog.models_push _
            (fun ρ => Stock.Table ρ.2) q30 _ a _ q28 q34 q29 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q35 :); have q84 := (fun (q37 : Reidx q27.stage) (q38 : ∀ (i : ShelfModel.Sample), Gate (q6 (q13.run
            (q22.run (q27.run (q37.run i))))) (q28 (q37.run i))) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run (q27.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage)
            (@Rep.reidx _ q4 _ env _ q31 q37) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run (q27.run (q37.run i))))) q71 (Rep.reidx q33 q37) :); have q73 := (Rep.reidx (Rep.reidx
            (Rep.reidx q15 q22) q27) q37 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q17 _ u _ (fun i => q14 (q22.run (q27.run (q37.run i)))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
            Stock.Table ρ.1.2) q30 _ a _ (fun i => q28 (q37.run i)) q74 (@Rep.reidx _ q30 _ a q28 q29 q37) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q75 :); have q79 := (Transfer.Prog.models_push _
            (fun ρ => Stock.Table ρ.2) q30 _ (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Scalar ρ.2) × Stock.Table ρ.1.2) (fun ρ => Stock.Table ρ.1.1.2) (fun ρ =>
            Stock.post ρ.1.1.2 ρ.1.2 ρ.2) q77 q30 q78) _ (fun i => Stock.post (q6 (q13.run (q22.run (q27.run (q37.run i))))) (q14 (q22.run (q27.run (q37.run i)))) (q28 (q37.run i))) q72 q76 :); have q80 := (Transfer.Prog.tr_readProp _
            (fun ρ => Gate ρ.1.2 ρ.2) _ _ q79 :); have q82 := (fun (q81 : ShelfModel.Sample) => q0 (q23 (q27.run (q37.run q81))) (q38 q81) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q80 q82) :) :);
            (Transfer.dischargeProof _ _ _ k _ q36 q84 :) :); (Transfer.discharge _ _ _ _ _ q26 q85 :) :); (Transfer.dischargeProof _ _ _ h _ q21 q86 :) :); (Transfer.discharge _ _ _ _ _ q12 q87 :) :);
            have q89 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q89 :);
            (Transfer.discharge _ _ _ _ _ q90 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q91 :)
          exact Transfer.doneClose _ _ q93); clear env S r action u a h k; intro env S u h a k); exact k.post h
  pre {a u} h k := by
    rw [gate_eq w r, gate_eq w r h,scalar_eq w r k, ← compile_comp]
    · exact w.compile_congr _ _ (r.action.pre h k)
    · (suffices q0 : ∀ {env : Env} {S : Stock env.d} {a : Stock.Table S}, Gate S a → ∀ {u : Stock.Scalar S}, Scalar S u → Gate S (Stock.pre S a u) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Env
          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) q4 Transfer.Prog.empty env
          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8
          let q16 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q9 q8 S
          let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) q16
          let q30 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q16
          have q70 := fun (q39 : ShelfModel.Stage) => have q68 := (fun (q40 : ShelfModel.Sample → Env) (q41 : Rep q39 env q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q40
            (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q42 :); have q67 := (fun (q44 : Reidx q39) (q45 : (i : ShelfModel.Sample) → Stock (q40 (q44.run i)).d)
            (q46 : Rep q44.stage S q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q40 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q41 q44) :);
            have q48 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ q45 q47 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q48 :); have q66 := (fun (q50 : Reidx q44.stage)
            (q51 : (i : ShelfModel.Sample) → Stock.Table (q45 (q50.run i))) (q52 : Rep q50.stage a q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q40 (q44.run (q50.run i)))
            (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q41 q44) q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q45 (q50.run i)) q53 (Rep.reidx q46 q50) :);
            have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q54 :); have q65 := (fun (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Stock.Scalar (q45 (q50.run (q56.run i)))) (q58 : Rep q56.stage u q57) =>
            have q59 := (Rep.reidx (Rep.reidx (Rep.reidx q41 q44) q50) q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q40 (q44.run (q50.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) q59 :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q45 (q50.run (q56.run i))) q60 (@Rep.reidx _ q9 _ S _ (Rep.reidx q46 q50) q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
            Stock.Table ρ.2) q17 _ a _ (fun i => q51 (q56.run i)) q61 (Rep.reidx q52 q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q30 _ u _ q57 q62 q58 :); have q64 := (Transfer.Prog.fits _ (fun ρ =>
            Stock.Table ρ.1.1.2) (fun ρ => Stock.pre ρ.1.1.2 ρ.1.2 ρ.2) _ q17 _ q63 (@Transfer.Prog.rep_readType _ _ _ q16 _ q61) :); (Transfer.doneBase q56.stage _ q64 :) :); (Transfer.discharge _ _ _ _ _ q55 q65 :) :);
            (Transfer.discharge _ _ _ _ _ q49 q66 :) :); (Transfer.discharge _ _ _ _ _ q43 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Env) q68 :)
          let q77 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Table ρ.2) (fun ρ => Stock.Scalar ρ.1.2) q30 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ =>
            Stock.Table ρ.2) q17 q16 a) u
          have q78 := Transfer.doneClose _ _ q70
          have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 env q2) => have q88 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Stock (q2 (q5.run i)).d)
            (q7 : Rep q5.stage S q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _
            (fun ρ => Stock ρ.2.d) q9 _ S _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q11 :); have q87 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Stock.Table (q6
            (q13.run i))) (q15 : Rep q13.stage a q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run i)) q18 (Rep.reidx q7 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q17 _ a _ q14 q19 q15 :);
            have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q20 :); have q86 := (fun (q22 : Reidx q13.stage) (q23 : ∀ (i : ShelfModel.Sample), Gate (q6 (q13.run (q22.run i))) (q14 (q22.run i))) =>
            have q24 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q22) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run i))) q24 (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q22) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Stock.Scalar ρ.2) _ _ q25 :); have q85 := (fun (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → Stock.Scalar (q6 (q13.run (q22.run (q27.run i))))) (q29 : Rep q27.stage u q28) => have q31 := (Rep.reidx (Rep.reidx
            (Rep.reidx (Rep.reidx q3 q5) q13) q22) q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q31 :);
            have q33 := (Rep.reidx (@Rep.reidx _ q9 _ S _ (Rep.reidx q7 q13) q22) q27 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run (q27.run i)))) q32 q33 :);
            have q35 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q30 _ u _ q28 q34 q29 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar ρ.1.2 ρ.2) _ _ q35 :); have q84 := (fun (q37 : Reidx q27.stage)
            (q38 : ∀ (i : ShelfModel.Sample), Scalar (q6 (q13.run (q22.run (q27.run (q37.run i))))) (q28 (q37.run i))) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ (fun i => q2 (q5.run (q13.run (q22.run (q27.run
            (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ env _ q31 q37) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q9 _ S _ (fun i => q6 (q13.run (q22.run (q27.run (q37.run i))))) q71
            (Rep.reidx q33 q37) :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q22) q27) q37 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q17 _ a _ (fun i => q14 (q22.run (q27.run (q37.run i)))) q72 q73 :);
            have q75 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2) q30 _ u _ (fun i => q28 (q37.run i)) q74 (@Rep.reidx _ q30 _ u q28 q29 q37) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q70) _ q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q17 _ (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) × Stock.Table ρ.2) × Stock.Scalar ρ.1.2)
            (fun ρ => Stock.Table ρ.1.1.2) (fun ρ => Stock.pre ρ.1.1.2 ρ.1.2 ρ.2) q77 q17 q78) _ (fun i => Stock.pre (q6 (q13.run (q22.run (q27.run (q37.run i))))) (q14 (q22.run (q27.run (q37.run i)))) (q28 (q37.run i))) q72 q76 :);
            have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate ρ.1.2 ρ.2) _ _ q79 :); have q82 := (fun (q81 : ShelfModel.Sample) => q0 (q23 (q27.run (q37.run q81))) (q38 q81) :); (Transfer.doneBase q37.stage _
            (Transfer.finish _ _ q80 q82) :) :); (Transfer.dischargeProof _ _ _ k _ q36 q84 :) :); (Transfer.discharge _ _ _ _ _ q26 q85 :) :); (Transfer.dischargeProof _ _ _ h _ q21 q86 :) :); (Transfer.discharge _ _ _ _ _ q12 q87 :) :);
            have q89 := (Transfer.Prog.models_push _ (fun ρ => Env) q4 _ env _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q89 :);
            (Transfer.discharge _ _ _ _ _ q90 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q91 :)
          exact Transfer.doneClose _ _ q93); clear env S r action a u h k; intro env S a h u k); exact h.pre k
  missing h k := by
    rw [gate_eq w r h, ← compile_zero]
    exact w.compile_congr _ _ (r.action.missing h k)
  square a b c d h := by
    rw [gate_eq w r a,gate_eq w r b,gate_eq w r c,gate_eq w r d, ← compile_comp,← compile_comp]
    exact w.compile_congr _ _ (r.action.square a b c d h)

/-- Tiny kernel upgrade. -/
theorem active : Geo.Active r.tolInv (w.action r) := by
  intro g h
  have k : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock
    (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock
    (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
    (fixed Env) Transfer.Prog.empty env) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Env) (fixed Env) Transfer.Prog.empty env)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env) S) g)) := by 
                             (suffices q0 : ∀ {env : Env} {S : Stock env.d} (capture : ℝ) (g : Stock.Table S), Ready env S capture⁻¹ g → Gate S g from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty env
                                 let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7
                                 let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8 q7 S)
                                 have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 env q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                                   (q6 : Rep q4.stage S q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ q5 q11 q6 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q12 :); have q34 := (fun
                                   (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q4.stage r.tolInv q9) => have q33 := (fun (q14 : Reidx q4.stage) (q15 : (i : ShelfModel.Sample) → Stock.Table (q5 (q14.run i))) (q16 : Rep q14.stage g q15) =>
                                   have q18 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q4) q14) :);
                                   have q19 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q14.run i)) q18 (Rep.reidx q6 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r.tolInv _
                                   (fun i => q9 (q14.run i)) q19 (Rep.reidx q10 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q17 _ g _ q15 q20 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                   Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2⁻¹ ρ.2) _ _ q21 :); have q32 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Ready (q2 (q4.run (q14.run (q23.run i)))) (q5 (q14.run (q23.run i))) (q9 (q14.run
                                   (q23.run i)))⁻¹ (q15 (q23.run i))) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ (fun i => q2 (q4.run (q14.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage)
                                   (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q23) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q14.run (q23.run i))) q25 (@Rep.reidx _ q8 _ S _
                                   (Rep.reidx q6 q14) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q17 _ g _ (fun i => q15 (q23.run i)) q26 (Rep.reidx q16 q23) :); have q28 := (Transfer.Prog.tr_readProp _
                                   (fun ρ => Gate ρ.1.2 ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 _ _ (q24 q29) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q28 q30) :) :);
                                   (Transfer.dischargeProof _ _ _ h _ q22 q32 :) :); (Transfer.discharge _ _ _ _ _ q13 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q34 :) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ env _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q37 :);
                                   (Transfer.discharge _ _ _ _ _ q38 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q39 :)
                                 exact Transfer.doneClose _ _ q41); clear env S r active g h; intro env S capture g h); exact h.gate
  change (w.gate r g).ker = _
  rw [gate_eq w r k]
  exact (w.compile_inj _ (r.activate _ k h)).ker

/-- Now eligible for veto. -/
theorem noPort (q : p.toRequest.Setup) : XTR.NoPort w.stone := by
  let c : Motion p q.e q.S := ⟨q.action,q.good_scalar,q.good_gate,q.tolInv,q.activate⟩
  refine ⟨w.dim_stone,w.stone_double,Geo.clock (by (set_option backward.isDefEq.respectTransparency false in
                                                    have qq2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 2) 5 rfl)
                                                    have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                    have qq5 := @Iff.mp _ (¬Tropic.Cmp qq4 (Ej 2) (Ej 5) (Tropic.Step.one qq4)) (@Iff.refl _) qq2
                                                    have qq6 := Tropic.Step.cmp_link qq4 (Scale.v compileScale) (Ej 5) (Tropic.Step.one qq4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq5)
                                                    have qq7 := Tropic.spot_intro qq4 ({ base := 5, env := Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) (Tropic.fork qq4 1 (fun h => Scale.v (EjS 2)) fun h => Ej 5) }) 0
                                                      (Tropic.Step.one qq4) 5 rfl rfl
                                                    have qq8 := Tropic.spot_intro qq4 ({ base := 5, env := Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) (Tropic.fork qq4 1 (fun h => Scale.v (EjS 2)) fun h => Ej 5) }) 1 (Scale.v
                                                      (EjS 2)) 5 rfl rfl
                                                    have qq10 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Scale.v compileScale) (Ej 2))
                                                    have qq12 := Tropic.checked qq4 ({ base := 5, env := Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) (Tropic.fork qq4 1 (fun h => Scale.v (EjS 2)) fun h => Ej 5) }) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                    have qq14 := Tropic.Mag.forceOut _ _ _ _ _ _ qq7 _ _ (@Tropic.spot_intro qq4 _ 2 _ 5 rfl rfl) qq5 qq6 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ (@Tropic.spot_intro qq4 _ 2 _ 5 rfl rfl) _ _ qq7
                                                      (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq5) (@Tropic.Mag.leftMark qq4 _ _ _ qq10)) (@Tropic.checked qq4 _ _ 5 rfl rfl)
                                                    have qq16 := fun (qq1 : ¬EjS 2 ≤ compileScale) => have qq9 := (Tropic.Step.cmp_z qq4 (Scale.v compileScale) (Scale.v (EjS 2)) (Tropic.Step.one qq4) qq1 :);
                                                      have qq11 := (Tropic.Mag.weak _ _ _ _ _ _ qq8 _ _ qq7 (And.left (EjS_cmp 2)) qq9 (Tropic.Mag.rightMark _ _ _ _ qq10) :);
                                                      have qq13 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq7 _ _ qq8 qq1 qq6 _ qq11 qq12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq13 qq14) :)
                                                    exact byContradiction qq16)), ?_, ?_,
    q.veto _ _ w.dim_stone w.stone_double.ker (w.action c) (w.active c)⟩
  all_goals rw [Geo.q_clock]; (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let qq2 : (Hy ℝ) := hnatCast Geo.n
                                  let qq4 := fixed ℝ
                                  have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq6 : Tropic.Kit := { K := NSA.Obj.El qq4, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                  let qq7 := Q 510000000
                                  let qq8 := Tropic.Step.zero qq6
                                  have qq10 := fun (qq3 : Tropic.Good qq6 false false qq7) => @Iff.mp (0 < qq7) (¬Tropic.Good qq6 true true qq7) (Tropic.Op.ltNot qq6 qq8 qq7) (@And.left _ _ (@Q_large _))
                                    (Tropic.Step.of_zero qq6 qq7 true qq3)
                                  let qq11 := Tropic.Step.one qq6
                                  have qq12 := Tropic.Step.cmp_link qq6 (Scale.v XTR.ledgerD) qq7 qq11 (@And.right _ _ (@QS_cmp _)) qq10
                                  let qq13 := qq2 ^ 1048576
                                  let qq14 : (Tropic.Basis qq6) := { base := 4194309, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq11) fun h => qq7) (Tropic.fork qq6 2 (fun h => qq2) fun h => qq13) }
                                  have qq15 := Tropic.spot_intro qq6 qq14 0 qq11 4194309 rfl rfl
                                  let qq16 := Tropic.Step.two qq6
                                  have qq17 := @Iff.mp _ (¬Tropic.Cmp qq6 qq16 qq7 qq11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                  have qq18 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq14 1 qq7 4194309 rfl rfl) _ _ qq15 (@And.right _ _ (@QS_cmp _)) qq10 (@Tropic.Mag.rightMark qq6 _ qq16 _ (@Tropic.Mag.rootMark qq6 _))
                                  have qq19 := Tropic.checked qq6 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4194309 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4194309 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 4194309 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4194309 1))))) 4194309 rfl rfl
                                  have qq20 := Tropic.Mag.forceOut _ _ _ _ _ _ qq15 _ _ (Tropic.spot_intro qq6 qq14 1 qq7 4194309 rfl rfl) qq17 qq12 _ qq18 qq19
                                  let qq21 := Tropic.Mag.join qq6 qq16 (Scale.v XTR.ledgerD)
                                  have qq22 := Tropic.Mag.ofUnit _ _ qq21 _ (Tropic.Mag.ofOne _ _ _ qq15)
                                  have qq26 := Tropic.spot_intro qq6 qq14 3 qq13 4194309 rfl rfl
                                  have qq29 := fun (qq27 : Tropic.Good qq6 false false qq2) => @Iff.mp (0 < qq2) (¬Tropic.Good qq6 true true qq2) (Tropic.Op.ltNot qq6 qq8 qq2) (@And.left _ _ Geo.n_trigger)
                                    (Tropic.Step.of_zero qq6 qq2 true qq27)
                                  have qq30 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq6 qq14 2 qq2 4194309 rfl rfl) _ _ qq26 _ (@Eq.refl (NSA.Obj.El qq4) qq13) qq29
                                  have qq31 := Tropic.Mag.ofUnit _ _ qq21 _ (Tropic.Mag.negUnit _ _ _ qq30)
                                  have qq33 := Tropic.Step.pow_zero_link qq6 qq2 qq13 1048575 rfl
                                  have qq34 := @Cash.Proof.epsL (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                  have qq35 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 1 1 qq34
                                  have qq36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq35 rfl
                                  let qq37 := @Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4)
                                    (Tropic.X.NF.setup qq6)))
                                  have qq38 := Tropic.X.NF.powDouble _ qq37 1 _ _ (@Tropic.X.NF.powFirst qq6 _) qq36
                                  have qq39 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 2 2 qq34
                                  have qq40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq39 rfl
                                  have qq41 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 4 4 qq34
                                  have qq42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq41 rfl
                                  have qq43 := Tropic.X.NF.powDouble _ qq37 4 _ _ (Tropic.X.NF.powDouble _ qq37 2 _ _ qq38 qq40) qq42
                                  have qq44 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 8 8 qq34
                                  have qq45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq44 rfl
                                  have qq46 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 16 16 qq34
                                  have qq47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq46 rfl
                                  have qq48 := Tropic.X.NF.powDouble _ qq37 16 _ _ (Tropic.X.NF.powDouble _ qq37 8 _ _ qq43 qq45) qq47
                                  have qq49 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 32 32 qq34
                                  have qq50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 rfl
                                  have qq51 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 64 64 qq34
                                  have qq52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 rfl
                                  have qq53 := Tropic.X.NF.powDouble _ qq37 64 _ _ (Tropic.X.NF.powDouble _ qq37 32 _ _ qq48 qq50) qq52
                                  have qq54 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 128 128 qq34
                                  have qq55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
                                  have qq56 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 256 256 qq34
                                  have qq57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
                                  have qq58 := Tropic.X.NF.powDouble _ qq37 256 _ _ (Tropic.X.NF.powDouble _ qq37 128 _ _ qq53 qq55) qq57
                                  have qq59 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 512 512 qq34
                                  have qq60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq59 rfl
                                  have qq61 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 1024 1024 qq34
                                  have qq62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
                                  have qq63 := Tropic.X.NF.powDouble _ qq37 1024 _ _ (Tropic.X.NF.powDouble _ qq37 512 _ _ qq58 qq60) qq62
                                  have qq64 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 2048 2048 qq34
                                  have qq65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq64 rfl
                                  have qq66 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 4096 4096 qq34
                                  have qq67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq66 rfl
                                  have qq68 := Tropic.X.NF.powDouble _ qq37 4096 _ _ (Tropic.X.NF.powDouble _ qq37 2048 _ _ qq63 qq65) qq67
                                  have qq69 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 8192 8192 qq34
                                  have qq70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq69 rfl
                                  have qq71 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 16384 16384 qq34
                                  have qq72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq71 rfl
                                  have qq73 := Tropic.X.NF.powDouble _ qq37 16384 _ _ (Tropic.X.NF.powDouble _ qq37 8192 _ _ qq68 qq70) qq72
                                  have qq74 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 32768 32768 qq34
                                  have qq75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq74 rfl
                                  have qq76 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 65536 65536 qq34
                                  have qq77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq76 rfl
                                  have qq78 := Tropic.X.NF.powDouble _ qq37 65536 _ _ (Tropic.X.NF.powDouble _ qq37 32768 _ _ qq73 qq75) qq77
                                  have qq79 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 131072 131072 qq34
                                  have qq80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq79 rfl
                                  have qq81 := Tropic.X.NF.powDouble _ qq37 131072 _ _ qq78 qq80
                                  have qq82 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 262144 262144 qq34
                                  have qq83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq82 rfl
                                  have qq84 := Tropic.X.NF.powDouble _ qq37 262144 _ _ qq81 qq83
                                  have qq85 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq6) qq2 _ _ _ 524288 524288 qq34
                                  have qq86 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq85 rfl
                                  have qq87 := Tropic.X.NF.powDouble _ qq37 524288 _ _ qq84 qq86
                                  let qq88 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq2 (nat_lit 1048576) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                  have qq89 := Tropic.X.NF.powEnd qq6 qq2 qq13 1048576 qq37 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq88) rfl (Tropic.X.NF.atom qq6 qq2) qq87
                                  let qq90 := @Cash.Proof.pre (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                  have qq91 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq92 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq88)
                                  have qq93 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq91 qq92
                                  have qq94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq6 qq13 qq7) qq89 (Tropic.X.NF.atom qq6 qq7) qq93
                                  have qq95 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq13 qq7) (@And.right _ _ Geo.n_trigger))
                                  have qq96 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq97 := @Cash.Proof.azl (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.z (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6))
                                  have qq98 := @Cash.Proof.both _ (Tropic.X.NF.setup qq6) _ _ _ _ _ _ _ qq96 qq91 qq97
                                  have qq99 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq13 _ _ _ qq94 qq95) qq98
                                  have qq100 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq102 := @Cash.Proof.azr (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨0, 1, 0⟩) qq88)
                                  have qq103 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq6) _ _ _ _ _ qq91 qq102
                                  have qq105 := @Cash.Proof.cLeaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) qq88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq109 := fun (qq32 : ¬Tropic.Cmp qq6 qq16 qq13 qq7) => have qq101 := (Tropic.X.D.small qq6 true qq13 true qq7 (@Cash.Proof.leaf (NSA.Obj.El qq4) (Tropic.X.NF.setup qq6) (⟨1, 0, 0⟩) qq90)
                                    (Tropic.X.NF.atom qq6 qq7) qq32 :); have qq104 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq101 qq100) qq99 qq103 :); have qq106 := (Tropic.Step.sign_zero _ _
                                    (Tropic.Step.pow_even qq6 qq2 qq13 524288 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ qq104 qq89 qq105) :); have qq107 := (@Iff.mp (Tropic.Good qq6 false false qq13)
                                    (Tropic.Good qq6 false false qq2) qq33 qq106 :); (@Iff.mp (0 < qq2) (¬Tropic.Good qq6 true true qq2) (Tropic.Op.ltNot qq6 qq8 qq2) (@And.left _ _ Geo.n_trigger) (Tropic.Step.of_zero qq6 qq2 true qq107) :)
                                  have qq113 := fun (qq110 : Tropic.Good qq6 false false qq13) => have qq111 := (Tropic.Step.of_zero qq6 qq2 true (@Iff.mp _ _ qq33 qq110) :);
                                    (@Iff.mp (0 < qq2) (¬Tropic.Good qq6 true true qq2) (Tropic.Op.ltNot qq6 qq8 qq2) (@And.left _ _ Geo.n_trigger) qq111 :)
                                  have qq114 := Tropic.Mag.leftMark qq6 qq21 qq16 (Scale.v XTR.ledgerD) (Tropic.Mag.rootMark qq6 qq21)
                                  have qq115 := Tropic.Mag.weak qq6 qq14 qq21 qq16 qq13 (Tropic.Pack.spot (Nat.pow 4194309 3)) qq26 qq7 (Tropic.Pack.spot (Nat.pow 4194309 1)) (Tropic.spot_intro qq6 qq14 1 qq7 4194309 rfl rfl)
                                    (byContradiction qq109) qq113 qq114
                                  have qq116 := Tropic.Mag.plus _ _ _ _ qq18 _ (Tropic.Mag.plus _ _ _ _ qq31 _ qq115)
                                  have qq119 := fun (qq1 : ¬Scale.Mod XTR.ledgerD qq2) => have qq23 := (Tropic.Mag.strong _ _ qq21 _ _ _ qq15 _ _ (Tropic.spot_intro qq6 qq14 2 qq2 4194309 rfl rfl) qq1 qq12 :);
                                    have qq24 := (Tropic.Mag.times qq6 qq14 qq21 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4194309 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4194309 0)))) qq23 1048575 :);
                                    have qq25 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq22 1048575) _ qq24 :); have qq117 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq15 _ _
                                    (Tropic.spot_intro qq6 qq14 2 qq2 4194309 rfl rfl) qq1 qq12 _ (Tropic.Mag.plus _ _ _ _ qq25 _ qq116) (@Tropic.checked qq6 qq14 _ 4194309 rfl rfl) :);
                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq20 qq117) :)
                                  exact byContradiction qq119)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let qq2 : (Hy ℝ) := hnatCast Geo.n
                                  have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                  let qq6 := Q 510000000
                                  let qq7 := Tropic.Step.zero qq5
                                  have qq9 := fun (qq3 : Tropic.Good qq5 false false qq6) => @Iff.mp (0 < qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 qq7 qq6) (@And.left _ _ (@Q_large _))
                                    (Tropic.Step.of_zero qq5 qq6 true qq3)
                                  let qq10 := Tropic.Step.one qq5
                                  have qq11 := Tropic.Step.cmp_link qq5 (Scale.v XTR.ledgerD) qq6 qq10 (@And.right _ _ (@QS_cmp _)) qq9
                                  have qq15 := fun (qq13 : Tropic.Good qq5 false false qq2) => @Iff.mp (0 < qq2) (¬Tropic.Good qq5 true true qq2) (Tropic.Op.ltNot qq5 qq7 qq2) (@And.left _ _ Geo.n_trigger)
                                    (Tropic.Step.of_zero qq5 qq2 true qq13)
                                  let qq16 := Tropic.Step.cost qq5 qq6
                                  let qq17 := qq2 ^ 1048576
                                  let qq18 : (Tropic.Basis qq5) := { base := 4194311, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq16) (Tropic.fork qq5 1 (fun h => Tropic.Step.cost qq5 qq2) fun h => qq2)) (Tropic.fork qq5 4
                                    (Tropic.fork qq5 3 (fun h => qq17) fun h => qq6) (Tropic.fork qq5 5 (fun h => qq10) fun h => Scale.v XTR.ledgerD)) }
                                  have qq19 := Tropic.spot_intro qq5 qq18 1 (Tropic.Step.cost qq5 qq2) 4194311 rfl rfl
                                  let qq20 := Tropic.Step.two qq5
                                  have qq21 := Tropic.Mag.weak _ _ _ qq20 _ _ (Tropic.spot_intro qq5 qq18 2 qq2 4194311 rfl rfl) _ _ qq19 (Tropic.Step.cost_lb qq5 qq2) qq15 (Tropic.Mag.twoMark qq5 qq2)
                                  have qq22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq5 _ qq2 _ (@Tropic.Mag.marked qq5 _ qq2 qq2 _ (@Tropic.spot_intro qq5 _ 1 _ 4194311 rfl rfl) (@Tropic.Mag.rootMark qq5 qq2)) 1048576) _
                                    (Tropic.Mag.times _ _ _ _ qq21 1048576)
                                  have qq23 := Tropic.spot_intro qq5 qq18 0 qq16 4194311 rfl rfl
                                  have qq25 := Tropic.spot_intro qq5 qq18 5 qq10 4194311 rfl rfl
                                  have qq26 := Tropic.spot_intro qq5 qq18 6 (Scale.v XTR.ledgerD) 4194311 rfl rfl
                                  have qq27 := Tropic.Mag.ofOne qq5 qq18 (Tropic.Pack.spot (Nat.pow 4194311 5)) qq25
                                  have qq28 := Tropic.Mag.negUnit qq5 qq18 (Tropic.Pack.spot (Nat.pow 4194311 5)) qq27
                                  have qq29 := Tropic.Mag.ofUnit qq5 qq18 qq2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4194311 5))) qq28
                                  have qq30 := Tropic.Step.cmp_link _ qq20 _ _ (Tropic.Step.cost_lb qq5 qq6) qq9
                                  have qq34 := Tropic.checked qq5 qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4194311 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4194311 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 4194311 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4194311 6))))) 4194311 rfl rfl
                                  have qq38 := Tropic.spot_intro qq5 qq18 3 qq17 4194311 rfl rfl
                                  have qq40 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
                                  have qq41 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 1 1 qq40
                                  have qq42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq41 rfl
                                  let qq43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))
                                  have qq44 := Tropic.X.NF.powDouble _ qq43 1 _ _ (@Tropic.X.NF.powFirst qq5 _) qq42
                                  have qq45 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 2 2 qq40
                                  have qq46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq45 rfl
                                  have qq47 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 4 4 qq40
                                  have qq48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq47 rfl
                                  have qq49 := Tropic.X.NF.powDouble _ qq43 4 _ _ (Tropic.X.NF.powDouble _ qq43 2 _ _ qq44 qq46) qq48
                                  have qq50 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 8 8 qq40
                                  have qq51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq50 rfl
                                  have qq52 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 16 16 qq40
                                  have qq53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq52 rfl
                                  have qq54 := Tropic.X.NF.powDouble _ qq43 16 _ _ (Tropic.X.NF.powDouble _ qq43 8 _ _ qq49 qq51) qq53
                                  have qq55 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 32 32 qq40
                                  have qq56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq55 rfl
                                  have qq57 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 64 64 qq40
                                  have qq58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq57 rfl
                                  have qq59 := Tropic.X.NF.powDouble _ qq43 64 _ _ (Tropic.X.NF.powDouble _ qq43 32 _ _ qq54 qq56) qq58
                                  have qq60 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 128 128 qq40
                                  have qq61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq60 rfl
                                  have qq62 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 256 256 qq40
                                  have qq63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq62 rfl
                                  have qq64 := Tropic.X.NF.powDouble _ qq43 256 _ _ (Tropic.X.NF.powDouble _ qq43 128 _ _ qq59 qq61) qq63
                                  have qq65 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 512 512 qq40
                                  have qq66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq65 rfl
                                  have qq67 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 1024 1024 qq40
                                  have qq68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq67 rfl
                                  have qq69 := Tropic.X.NF.powDouble _ qq43 1024 _ _ (Tropic.X.NF.powDouble _ qq43 512 _ _ qq64 qq66) qq68
                                  have qq70 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 2048 2048 qq40
                                  have qq71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq70 rfl
                                  have qq72 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 4096 4096 qq40
                                  have qq73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq72 rfl
                                  have qq74 := Tropic.X.NF.powDouble _ qq43 4096 _ _ (Tropic.X.NF.powDouble _ qq43 2048 _ _ qq69 qq71) qq73
                                  have qq75 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 8192 8192 qq40
                                  have qq76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq75 rfl
                                  have qq77 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 16384 16384 qq40
                                  have qq78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq77 rfl
                                  have qq79 := Tropic.X.NF.powDouble _ qq43 16384 _ _ (Tropic.X.NF.powDouble _ qq43 8192 _ _ qq74 qq76) qq78
                                  have qq80 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 32768 32768 qq40
                                  have qq81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq80 rfl
                                  have qq82 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 65536 65536 qq40
                                  have qq83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq82 rfl
                                  have qq84 := Tropic.X.NF.powDouble _ qq43 65536 _ _ (Tropic.X.NF.powDouble _ qq43 32768 _ _ qq79 qq81) qq83
                                  have qq85 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 131072 131072 qq40
                                  have qq86 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq85 rfl
                                  have qq87 := Tropic.X.NF.powDouble _ qq43 131072 _ _ qq84 qq86
                                  have qq88 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 262144 262144 qq40
                                  have qq89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq88 rfl
                                  have qq90 := Tropic.X.NF.powDouble _ qq43 262144 _ _ qq87 qq89
                                  have qq91 := @Cash.Proof.preB _ (Tropic.X.NF.setup qq5) qq2 _ _ _ 524288 524288 qq40
                                  have qq92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq91 rfl
                                  have qq93 := Tropic.X.NF.powDouble _ qq43 524288 _ _ qq90 qq92
                                  let qq94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 (nat_lit 1048576) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
                                  let qq95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) qq94
                                  have qq96 := Tropic.X.NF.powEnd qq5 qq2 qq17 1048576 qq43 qq95 rfl (Tropic.X.NF.atom qq5 qq2) qq93
                                  have qq98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) qq95
                                  have qq101 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq99 qq100
                                  have qq102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq17 qq6) qq96 (Tropic.X.NF.atom qq5 qq6) qq101
                                  have qq103 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq17 qq6) (@And.right _ _ Geo.n_trigger))
                                  have qq104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq105 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq6 (nat_lit 1) (@Cash.Proof.eps
                                    (Hy ℝ) (Tropic.X.NF.setup qq5))))
                                  have qq106 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq104 qq105
                                  have qq110 := fun (qq39 : ¬Tropic.Cmp qq5 qq20 qq6 qq17) => have qq97 := (Tropic.X.D.small qq5 true qq6 true qq17 qq95 qq96 qq39 :); have qq107 := (Tropic.X.D.plus _ _ _ _ _ _
                                    (Tropic.X.D.negate _ _ _ _ _ qq97 qq98) (Tropic.X.D.good _ _ qq6 _ _ _ qq102 qq103) qq106 :); have qq108 := (Tropic.X.D.doneNeg _ _ _ _ _ qq107 (Tropic.X.NF.atom qq5 qq6) qq99 :);
                                    (@Iff.mp (0 < qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 qq7 qq6) (@And.left _ _ (@Q_large _)) qq108 :)
                                  have qq111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 4 qq6 4194311 rfl rfl) _ _ qq38 (byContradiction qq110) qq9 (Tropic.Mag.twoMark qq5 qq2)
                                  have qq116 := fun (qq1 : ¬Grow qq2 (Scale.v XTR.ledgerD) 1) => have qq12 := (Tropic.Step.cmp_z qq5 qq2 (Scale.v XTR.ledgerD) qq10 qq1 :); have qq36 := (fun (qq24 : Tropic.Cmp qq5 qq20 qq16 qq10) =>
                                    have qq31 := (Tropic.Mag.weak _ _ _ _ _ _ qq23 _ _ qq25 qq24 qq30 (Tropic.Mag.twoMark qq5 qq2) :); have qq32 := (Tropic.Mag.forceMark _ _ _ _ _ qq23 _ (Tropic.Mag.plus _ _ _ _ qq29 _ qq31)
                                    (@Tropic.checked qq5 qq18 _ 4194311 rfl rfl) :); have qq33 := (Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq25 (And.left (QS_cmp 510000000)) qq12 qq32 :);
                                    have qq35 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq25 _ _ qq26 qq1 qq11 _ qq33 qq34 :); (Tropic.Mag.finish _ _ qq35 :) :); have qq37 := (Tropic.Mag.weak qq5 qq18 qq2 qq20 qq16 (Tropic.Pack.spot
                                    (Nat.pow 4194311 0)) qq23 qq6 (Tropic.Pack.spot (Nat.pow 4194311 4)) (Tropic.spot_intro qq5 qq18 4 qq6 4194311 rfl rfl) (Tropic.Step.cost_ub _ _ qq36) qq30 (Tropic.Mag.twoMark qq5 qq2) :);
                                    have qq112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq18 qq2 _ (@Tropic.Mag.ofPow qq5 qq18 qq2 _ (Tropic.spot_intro qq5 qq18 2 qq2 4194311 rfl rfl) qq17 _
                                    (@Tropic.spot_intro qq5 qq18 3 qq17 4194311 rfl rfl) 1048576 rfl qq15)) _ (Tropic.Mag.plus _ _ _ _ qq37 _ qq111) :); have qq113 := (Tropic.Mag.forceMark _ _ _ _ _
                                    (@Tropic.spot_intro qq5 _ 0 _ 4194311 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq112) (@Tropic.checked qq5 qq18 _ 4194311 rfl rfl) :); have qq114 := (Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq25 (And.left
                                    (QS_cmp 510000000)) qq12 qq113 :); have qq115 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq25 _ _ qq26 qq1 qq11 _ qq114 qq34 :); (Tropic.Mag.finish _ _ qq115 :)
                                  exact byContradiction qq116))
