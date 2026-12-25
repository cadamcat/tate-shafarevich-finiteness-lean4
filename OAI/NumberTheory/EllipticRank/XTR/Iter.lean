-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Lattice program. Input is one table of cuts indexed by I.
P indexes program parameters/output coordinates.
-/
inductive Schematic {I : NSA.Obj.{0}} :
    {P : NSA.Obj.{0}} → (P → (I → V.Sub) → V.Sub) → Prop
  | read {P : NSA.Obj.{0}} {r : P → I} (h : Legal r) :
      Schematic (I := I) (fun p x => x (r p))
  | const {P : NSA.Obj.{0}} {c : P → V.Sub} (h : Legal c) :
      Schematic (I := I) (fun p _ => c p)
  | inf {P : NSA.Obj.{0}} {f g : P → (I → V.Sub) → V.Sub}
      (a : Schematic f) (b : Schematic g) :
      Schematic (fun p x => f p x ⊓ g p x)
  | sup {P : NSA.Obj.{0}} {f g : P → (I → V.Sub) → V.Sub}
      (a : Schematic f) (b : Schematic g) :
      Schematic (fun p x => f p x ⊔ g p x)
  | join {P J : NSA.Obj.{0}} [G.Small J]
      {f : P → J → (I → V.Sub) → V.Sub}
      (a : Schematic (P := P ×ᵢ J) (fun z => f (ifst z) (isnd z))) :
      Schematic (fun p x => ⋁ₕ j, f p j x)

/-- Internal-depth completeness at D steps. -/
def IDC (V : C.Obj) (D : ℕˢ) : Prop :=
  ∀ {I : NSA.Obj.{0}} [Testable I]
    {x : I → V.Sub}, Legal x →
    ∀ {f : ℕˢ → I → (I → V.Sub) → V.Sub},
    Schematic (fun p => f (ifst p) (isnd p)) →
    ∃ y : ℕˢ → I → V.Sub, Legal y ∧ y 0 = x ∧
      ∀ t < D, ∀ i, y (t+1) i = f t i (y t)

namespace Schematic
variable {I P : NSA.Obj.{0}} {f : P → (I → V.Sub) → V.Sub}

theorem legal (h : Schematic f) : Legal f := by
  induction h with
  | @join P J _ f _ ih =>
      have hf : Legal f := by
        let g (z : P ×ᵢ J) := f (ifst z) (isnd z)
        have hg : Legal g := ih
        have := show Legal (fun p j => g (ipair p j)) by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (hg J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
          (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
          (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) J) J_2) (Plot.app
          (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›))
        simpa [g] using this
      exact fun I_1 =>
              plot_fun fun J_1 r x a =>
                plot_fun fun J_2 r x_1 a =>
                  Plot.app
                    (Plot.app
                      (Plot.app (Plot.app (Sub.legal_join J_2) (legal_auto J J_2))
                        (plot_proof fun i => ‹Scale.Small G J›))
                      (legal_auto V J_2))
                    (plot_fun fun J_3 r_1 x_2 a =>
                      Plot.app
                        (Plot.app
                          (Plot.app (hf J_3)
                            (Plot.app (Plot.asLegal ‹Plot x› J_3)
                              (Plot.app (legal_ieval_const r J_3)
                                (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))))
                          ‹Plot x_2›)
                        (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                          (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))
  | @inf _ f g _ _ u w | @sup _ f g _ _ u w =>
      have hf : Legal f := u
      have hg : Legal g := w
      first | (exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1) :) (Plot.app (Plot.app (hf J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                                                         (legal_ieval_const r J_1) (plot_id J_1) :) :) :) a_1 :) :) (Plot.app (Plot.app (hg J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                (legal_ieval_const r J_1) (plot_id J_1) :) :) :) a_1 :) :)) | (exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 =>
                                                                                 (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_1) (legal_auto V J_1) :) (Plot.app (Plot.app (hf J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                                                    (legal_ieval_const r J_1) (plot_id J_1) :) :) :) a_1 :) :) (Plot.app (Plot.app (hg J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
        (plot_id J_1) :) :) :) a_1 :) :))
  | _ => first | (rename_i p4_1 p4_2 p4_3; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app a_1 (Plot.app (‹Legal p4_2› J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :)) | (rename_i p4_1 p4_2 p4_3; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app (‹Legal p4_2› J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :))

theorem reindex {Q : NSA.Obj.{0}} {a : Q → P} (h : Schematic f) (k : Legal a) :
    Schematic (fun q => f (a q)) := by
  induction h generalizing Q with
  | read => exact .read (by (rename_i p4_1 p4_2 p4_3; exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (‹Legal p4_2› J) (Plot.app (k J) ‹Plot x›)))
  | const => exact .const (by (rename_i p4_1 p4_2 p4_3; exact fun I => plot_fun fun J r x a_1 => Plot.app (‹Legal p4_2› J) (Plot.app (k J) ‹Plot x›)))
  | inf _ _ u w => exact .inf (u k) (w k)
  | sup _ _ u w => exact .sup (u k) (w k)
  | @join P J _ f _ u =>
      apply Schematic.join (f := fun q => f (a q))
      simpa only [ifst_ipair,isnd_ipair] using
        u (a := fun p => ipair (a (ifst p)) (isnd p)) (by exact fun I => plot_fun fun J_1 r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                                                            (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) J) J_1) (Plot.app (k J_1)
          (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Q) J) J_1) ‹Plot x›)))) (Transfer.Prog.plot_read
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Q) J) J_1) ‹Plot x›))))

theorem ite {g : P → (I → V.Sub) → V.Sub}
    {c : P → Prop} [DecidablePred c]
    (h : Schematic f) (k : Schematic g) (l : Legal c) :
    Schematic (fun p x => if c p then f p x else g p x) := by
  have hf := h.inf (.const (c := fun p => if c p then ⊤ else ⊥) (by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (l J) ‹Plot x›) (legal_auto ⊤ J) (legal_auto ⊥ J)))
  have hg := k.inf (.const (c := fun p => if c p then ⊥ else ⊤) (by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (l J) ‹Plot x›) (legal_auto ⊥ J) (legal_auto ⊤ J)))
  convert hf.sup hg using 1
  funext p x; split <;> simp

theorem subst {K : NSA.Obj.{0}} {F : P → I → (K → V.Sub) → V.Sub}
    (h : Schematic f) (k : Schematic (fun z => F (ifst z) (isnd z))) :
    Schematic (fun p x => f p (fun i => F p i x)) := by
  induction h with
  | @read _ r l =>
    simpa only [ifst_ipair,isnd_ipair] using
      k.reindex (a := fun p => ipair p (r p)) (by (rename_i p4_1; exact fun I_1 => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                                                     (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
        (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty p4_1) I) J) ‹Plot x›) (Plot.app
        (l J) ‹Plot x›))))
  | const l => exact .const l
  | inf _ _ u w => exact .inf (u k) (w k)
  | sup _ _ u w => exact .sup (u k) (w k)
  | @join P J _ f _ u =>
    apply join (f := fun p j x => f p j (fun i => F p i x))
    apply u (F := fun z => F (ifst z))
    simpa only [ifst_ipair,isnd_ipair] using
      k.reindex (a := fun z => ipair (ifst (ifst z)) (isnd z)) (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                                                                     (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) I) J_1)
        (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) J) J_1) (Transfer.Prog.plot_read
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (P ×ᵢ J)) I) J_1) ‹Plot x›))))) (Transfer.Prog.plot_read
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (P ×ᵢ J)) I) J_1) ‹Plot x›))))

end Schematic
end OAI.NumberTheory.RankCircuits.HX.Obj
