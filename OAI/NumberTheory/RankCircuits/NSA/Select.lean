-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Legal

/-!
# Legal selection: flattened index
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
set_option synthInstance.maxSize 4096

universe u v w

/-- Selection on an internal dependent pair index.
Specify the desired pointwise property `P`; to select values legally
it suffices to know how to select legally after reindexing on a single
internal index. E.g., one can use this to lift representative arrays. -/
theorem select2 {I : Obj.{u}} [Testable I] {J : I → Obj.{v}}
    [∀ i, Testable (J i)] {α : ∀ i, J i → Type w} {S : Space} [∀ i j, Law (α i j) S]
    (hJ : Legal J) (P : ∀ i j, α i j → Prop)
    (select : ∀ (K : Obj.{max u v}) [Testable K] (i : K → I), Legal i →
      ∀ j : ∀ k, J (i k), Legal j →
      ∃ z : ∀ k, α (i k) (j k), Legal z ∧ ∀ k, P (i k) (j k) (z k)) :
    ∃ t : ∀ i j, α i j, Legal t ∧ ∀ i j, P i j (t i j) := by
  obtain ⟨J,rfl⟩ := hJ.internal
  obtain ⟨z,hz,h⟩ := select (ISigma J) ISigma.fst (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst)
                                                        (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v)
    (I ⟶ᵢ fixed (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›)) ISigma.snd
    (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2) (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (I ⟶ᵢ fixed (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
    (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) ‹Plot x›))
  let Goal (r : ∀ i : I, J i → Σ j, Obj.El (J j)) :=
    ∃ t : ∀ i j, α (r i j).1 (r i j).2,
      Legal t ∧ ∀ i j, P (r i j).1 (r i j).2 (t i j)
  let r (i : I) (j : J i) : Σ i, Obj.El (J i) :=
    ⟨ISigma.fst (ISigma.mk i j), ISigma.snd (ISigma.mk i j)⟩
  have g : Goal r := ⟨fun i j => z (ISigma.mk i j),by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (hz J_2) (Transfer.Prog.plot_read
                                                        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.plot_push
                                                        ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2)
                                                        (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (I ⟶ᵢ fixed (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                        (Type u)) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)),fun _ _ => h _⟩
  have e : r = fun i j => ⟨i,j⟩ := by
    funext i j
    exact ISigma.mk_inj (ISigma.eta _)
  rw [e] at g
  exact g

end OAI.NumberTheory.RankCircuits.NSA
