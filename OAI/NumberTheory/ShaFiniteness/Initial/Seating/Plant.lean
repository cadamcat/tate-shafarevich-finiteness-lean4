-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.EllipticRank.FQ.Plant

/-!
# Colored Plant predicate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.FQ.Plant

open Gems OAI.NumberTheory.RankCircuits NSA Growth HX Classical
set_option synthInstance.maxSize 4096

variable {z : Input} (P : Plant z) (p : z.P)
  {I : Type} (τ : z.loc ⟶ᵢ fixed I)

def Admits [Fintype I] : Prop :=
  Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → I)) × (delta% (delta% ρ.1).2).Label) (fun ρ => ∀ (i : I), (∑ v ∈ (delta% (delta% (delta% ρ.1).1).2).group
    (delta% ρ.2) with (delta% (delta% ρ.1).2) v = i, (delta% (delta% (delta% ρ.1).1).2).K.wt v) * Nat.cast (Fintype.card I) = 1) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → I)) (fun ρ =>
    (delta% (delta% ρ.1).2).Label) (Input.P z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V → I) (Arr (Input.loc z) (fixed I)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) τ) p)

structure Fits [Fintype I] (c : Palette P.H I) : Prop where
  dim {a} (U : P.C.Zone a) (i : I) :
    (c.pick {i} (P.red p U)).dim * Fintype.card I = (P.red p U).dim
  veil (s : Set I) {a} {x : z.Ore a} {r : z.Voices a}
    (h : z.Clear x r) (m : IPred z.loc)
    (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).Label) × ((delta% (delta% ρ.1).2).K.V → Prop)) × ((delta% (delta% (delta% ρ.1).1).2).K.V → I)) (fun ρ =>
      ∀ v ∈ (delta% (delta% (delta% (delta% ρ.1).1).1).2).group (delta% (delta% (delta% ρ.1).1).2), (delta% (delta% ρ.1).2) v ↔ (delta% ρ.2) v ∉ s) (Transfer.Prog.push
      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).Label) × ((delta% (delta% ρ.1).2).K.V → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K.V → I) (Arr (Input.loc z) (fixed I)) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).Label) (fun ρ => (delta% (delta% ρ.1).2).K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).Label) (Input.P z)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) p) m) τ))) :
    c.pick s (P.red p (P.ingot x)) = P.mute p x (z.blind r m)

def Colored : Prop :=
  ∀ p ∈ z.marks, ∀ {I : Type} [Fintype I] (τ : z.loc ⟶ᵢ fixed I),
    Admits p τ → ∃ c, P.Fits p τ c

end OAI.NumberTheory.EllipticRank.FQ.Plant
