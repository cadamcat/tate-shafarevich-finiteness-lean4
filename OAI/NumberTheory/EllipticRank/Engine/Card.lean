-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Entail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

/-- Guard and output expression. On wires, to serve as zone presentation. -/
@[ext] structure Card (B : Budget G s) (a : Target s) where
  g : Guard s
  x : Expr a
  ok : B.Ok g
  good : B.Good x

namespace Card

abbrev space := (internalSpace Dyn.{1}).prod (internalSpace Dyn.{1})

instance : Law (Card B a) space := Law.pull (fun E => (E.g,E.x))
instance : AllLegal (Card B a) :=
  ⟨fun E I => ⟨legal_all E.g I,legal_all E.x I⟩⟩

theorem legal_mk : Legal (@Card.mk _ _ B) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Target s), Plot (α := fun i => Target s) (S := internalSpace Dyn) x → ∀ (x_1 : Obj.El ↑I → Guard s), Plot (α := fun i => Guard s) (S := internalSpace Dyn) x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Expr
    (x i)), Plot (α := fun i => Expr (x i)) (S := internalSpace Dyn) x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I), Budget.Ok B (x_1 i)), Plot (α := fun i => Budget.Ok B (x_1 i)) (S := trivialSpace Unit) x_3 → ∀ (x_4 : ∀ (i : Obj.El ↑I), Budget.Good B
    (x_2 i)), Plot (α := fun i => Budget.Good B (x_2 i)) (S := trivialSpace Unit) x_4 → Plot (α := fun i => Card B (x i)) (S := space) fun i => { g := x_1 i, x := x_2 i, ok := x_3 i, good := x_4 i } from fun I => plot_fun (α := fun i =>
    Target s) (β := fun i x => (g : Guard s) → (x_1 : Expr x) → Budget.Ok B g → Budget.Good B x_1 → Card B x) fun J r x a => plot_fun (α := fun i => Guard s) (β := fun i x_1 => (x_2 : Expr
    (x i)) → Budget.Ok B x_1 → Budget.Good B x_2 → Card B (x i)) fun J_1 r x_1 a => plot_fun (α := fun i => Expr (x (ieval r i))) (β := fun i x_2 => Budget.Ok B (x_1 i) → Budget.Good B x_2 → Card B (x (ieval r i))) fun J_2 r_1 x_2 a =>
    plot_fun (α := fun i => Budget.Ok B (x_1 (ieval r_1 i))) (β := fun i x_3 => Budget.Good B (x_2 i) → Card B (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a => plot_fun (α := fun i => Budget.Good (a := x (ieval r (ieval r_1
    (ieval r_2 i)))) B (x_2 (ieval r_2 i))) (β := fun i x_4 => Card B (x (ieval r (ieval r_1 (ieval r_2 i))))) fun J_4 r_3 x_4 a => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun j => Target s)
    (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_3) => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => Target s) (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_2) => x (ieval r (ieval r_1 j))) (Plot.reindex
    (α := fun j => Target s) (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex (α := fun i => Target s) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => Target s) (S := internalSpace Dyn) x› r : Plot
    (α := fun j => Target s) (S := internalSpace Dyn) fun j => x (ieval r j)) r_1 : Plot (α := fun j => Target s) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 j))) r_2 : Plot (α := fun j => Target s) (S := internalSpace Dyn)
    fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) r_3) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (α := fun j => Guard s) (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_3) => x_1 (ieval r_1 (ieval r_2 j)))
    (Plot.reindex (α := fun j => Guard s) (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_2) => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => Guard s) (S := internalSpace Dyn) (x := x_1) ‹Plot (α := fun i => Guard s)
    (S := internalSpace Dyn) x_1› r_1 : Plot (α := fun j => Guard s) (S := internalSpace Dyn) fun j => x_1 (ieval r_1 j)) r_2 : Plot (α := fun j => Guard s) (S := internalSpace Dyn) fun j => x_1 (ieval r_1 (ieval r_2 j))) r_3) (fun j => x_2
    (ieval r_2 (ieval r_3 j)))
    (Plot.reindex (α := fun j => Expr (x (ieval r (ieval r_1 (ieval r_2 j))))) (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_3) => (x_2 (ieval r_2 j) : Expr (x (ieval r (ieval r_1 (ieval r_2 j)))))) (Plot.reindex (α := fun i => Expr (x
       (ieval r (ieval r_1 i)))) (S := internalSpace Dyn) (x := x_2) ‹Plot (α := fun i => Expr (x (ieval r (ieval r_1 i)))) (S := internalSpace Dyn) x_2› r_2 : Plot (α := fun j => Expr (x (ieval r (ieval r_1 (ieval r_2 j)))))
       (S := internalSpace Dyn) fun j => x_2 (ieval r_2 j)) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex (α := fun i => Budget.Ok B (x_1 (ieval r_1 (ieval r_2 i)))) (x := x_3) ‹Plot (α := fun i => Budget.Ok B (x_1 (ieval r_1
      (ieval r_2 i)))) (S := trivialSpace Unit) x_3› r_3) x_4 ‹Plot (α := fun i => Budget.Good (a := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) B (x_2 (ieval r_2 (ieval r_3 i)))) (S := trivialSpace Unit) x_4›
  refine fun I a ha g hg x hx ok hok good hgood => (?_ : Plot (α := fun i => Card B (a i)) (S := space) fun i => { g := g i, x := x i, ok := ok i, good := good i })
  exact ⟨hg,hx⟩

theorem legal_g : Legal (@Card.g _ _ B) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Target s), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Card B (x i)), Plot x_1 → Plot fun i => (x_1 i).g from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I a ha E h => (?_ : Plot fun i => (E i).g); exact h.1

theorem legal_x : Legal (@Card.x _ _ B) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Target s), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Card B (x i)), Plot x_1 → Plot fun i => (x_1 i).x from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I a ha E h => (?_ : Plot fun i => (E i).x); exact h.2

variable (E : Card B a)

def into (f : Socket s) : Card B a :=
  ⟨plug f ▷ E.g,plug f ⋆ₑ E.x,E.ok.inPlug f,E.good.inPlug f⟩

theorem legal_into : Legal (@into _ _ B) := by unfold into; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → Target s) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                 (x_1 : (j : Obj.El ↑J_1) → Card B (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : Obj.El ↑J_2 → Socket s) (a : Plot x_2) => Plot.app
                                                 (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
  (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) =>
  Alphabet.Guard ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) => Finset (Alphabet.Claim ρ.1.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => Alphabet.Op ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun
  (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.Op ρ.1.1.2) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) =>
  Alphabet.Socket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) ‹Plot x_2›) (legal_auto 0 J_2)))) (Plot.app (Plot.app (legal_g J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))
  (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun
  (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun
  (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) => (ρ.1.2 ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2)
  (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) =>
                                                          Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) => Alphabet.Op ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.Op ρ.1.1.2) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => Alphabet.Socket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) ‹Plot x_2›) (legal_auto 0 J_2)))) (Plot.app (Plot.app (legal_x J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (plot_proof fun (i : Obj.El ↑J_2) => (fun {s : AlphabetH} {G : Scale} {B : Budget G s} {a : Target s} (E : Card B a) (f : Socket s) => Budget.Ok.inPlug E.ok f) (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun (i : Obj.El ↑J_2) => (fun {s : AlphabetH} {G : Scale} {B : Budget G s} {a : Target s} (E : Card B a) (f : Socket s) => Budget.Good.inPlug E.good f) (x_1 (ieval r_1 i)) (x_2 i))

def On (U : Region s) := E.g.On U ∧ E.x.On U

theorem on_into (f) : (E.into f).On f.range :=
  ⟨E.g.onPlug f,E.x.onPlug f⟩

@[simp] theorem into_into (f i) : (E.into f).into i = E.into (i.comp f) := by
  apply Card.ext
  · simp [into,← Op.mul_load]
  · simp [into,← Op.mul_act]

theorem On.mono {E : Card B a} {U V} (h : E.On U) (l : U ⊆ V) : E.On V :=
  ⟨h.1.mono l,h.2.mono l⟩

theorem On.congr {E : Card B a} {U} (h : E.On U) {f i : Socket s}
    (e : ∀ j ∈ U, f j = i j) : E.into f = E.into i :=
  Card.ext (h.1.post_congr _ _ 0 e) (h.2.post_congr _ _ 0 e)

/-- Guard with lock to another expression. -/
def lock (r : Sensor a) (y : Expr a) : Guard s :=
  E.g ⊔ {see r 0 (E.x-y)}

/-- Guard with output test. -/
def full (r : Sensor a) : Guard s :=
  E.g ⊔ {see r 0 E.x}

theorem legal_lock : Legal (@lock _ _ B) := by unfold lock; exact fun I => plot_fun (α := fun i => Target s) (β := fun i x => Card B x → Sensor x → Expr x → Guard s) fun J r x a => plot_fun (α := fun i => Card B (x i)) (β := fun i x_1 =>
                                                 Sensor (x i) → Expr (x i) → Guard s) fun J_1 r x_1 a => plot_fun (α := fun i => Sensor (x (ieval r i))) (β := fun i x_2 => Expr (x (ieval r i)) → Guard s) fun J_2 r_1 x_2 a => plot_fun
                                                 (α := fun i => Expr (x (ieval r (ieval r_1 i)))) (β := fun i x => Guard s) fun J_3 r_2 x_3 a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2)
                                                 (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
  (Type 1)) Transfer.Prog.empty (claims s)) J_3) (Plot.app (α := fun i => Card B (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x => Guard s) (Plot.app (α := fun i => Target s) (β := fun i x => Card B x → Guard s) (legal_g J_3)
  (x := fun i => x (ieval r (ieval r_1 (ieval r_2 i)))) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_4 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot (α := fun i => Target s)
  (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app
  (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 i))) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x_4 => Card B (x (ieval r x_4)))
  (T := space) (f := fun x => x_1) (Plot.asLegal (α := fun i => Card B (x (ieval r i))) ‹Plot (α := fun i => Card B (x (ieval r i))) (S := space) x_1› J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1)
  (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun ρ => Finset ρ.1.2)
  (fun ρ => {ρ.2}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) J_3) (Transfer.Prog.plot_read
  ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2) (fun ρ =>
  { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.plot_push
  ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ => Alphabet.Sensor ρ.1.2 ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_3) (Plot.app (α := fun i => Obj.El ↑J)
    (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_4 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot (α := fun i => Target s) (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x =>
    Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3)
    (plot_id J_3)))))) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x_4 => Sensor (x (ieval r (ieval r_1 x_4)))) (T := internalSpace Dyn) (f := fun x => x_2) (Plot.asLegal (α := fun i => Sensor (x (ieval r (ieval r_1 i)))) ‹Plot
    (α := fun i => Sensor (x (ieval r (ieval r_1 i)))) (S := internalSpace Dyn) x_2› J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3))
    (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => HSub.hSub
    (α := Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_3) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_4 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot (α := fun i => Target s)
    (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app
    (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (α := fun i => Card B (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => Expr (x (ieval r (ieval r_1
    (ieval r_2 i))))) (Plot.app (α := fun i => Target s) (β := fun i x => Card B x → Expr x) (legal_x J_3)
  (x := fun i => x (ieval r (ieval r_1 (ieval r_2 i)))) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_4 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot (α := fun i => Target s)
    (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app
    (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3)
    (plot_id J_3)))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 i))) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x_4 => Card B (x (ieval r x_4))) (T := space) (f := fun x => x_1) (Plot.asLegal (α := fun i => Card B (x (ieval r i))) ‹Plot (α := fun i => Card B (x (ieval r i))) (S := space) x_1› J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot (α := fun i => Expr (x (ieval r (ieval r_1 (ieval r_2 i))))) (S := internalSpace Dyn) x_3›)))))))
theorem legal_full : Legal (@full _ _ B) := by unfold full; exact fun I => plot_fun (α := fun i => Target s) (β := fun i x => Card B x → Sensor x → Guard s) fun J r x a => plot_fun (α := fun i => Card B (x i)) (β := fun i x_1 => Sensor
                                                 (x i) → Guard s) fun J_1 r x_1 a => plot_fun (α := fun i => Sensor (x (ieval r i))) (β := fun i x => Guard s) fun J_2 r_1 x_2 a => Transfer.Prog.plot_read
                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable
                                                 (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) J_2) (Plot.app (α := fun i => Card B (x (ieval r (ieval r_1 i)))) (β := fun i x => Guard s) (Plot.app (α := fun i =>
  Target s) (β := fun i x => Card B x → Guard s) (legal_g J_2) (x := fun i => x (ieval r (ieval r_1 i))) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_3 => x) (Plot.asLegal
  (α := fun i => Target s) ‹Plot (α := fun i => Target s) (S := internalSpace Dyn) x› J_2) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x =>
  Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2))))) (x := fun i => x_1 (ieval r_1 i)) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x_3 => Card B (x (ieval r x_3))) (T := space) (f := fun x => x_1) (Plot.asLegal (α := fun i =>
  Card B (x (ieval r i))) ‹Plot (α := fun i => Card B (x (ieval r i))) (S := space) x_1› J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => {ρ.2}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
  (Type 1)) Transfer.Prog.empty (claims s)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
  Alphabet.Claim ρ.1.1.1.1.2) (fun ρ => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) × ℝ)
  (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ => Alphabet.Sensor ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_3 => x) (Plot.asLegal
    (α := fun i => Target s) ‹Plot (α := fun i => Target s) (S := internalSpace Dyn) x› J_2) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x =>
    Obj.El ↑J_1) (legal_ieval_const r_1 J_2)
    (plot_id J_2))))) ‹Plot (α := fun i => Sensor (x (ieval r (ieval r_1 i)))) (S := internalSpace Dyn) x_2›) (legal_auto 0 J_2)) (Plot.app (α := fun i => Card B (x (ieval r (ieval r_1 i)))) (β := fun i x_3 => Expr (x (ieval r (ieval r_1 i)))) (Plot.app (α := fun i => Target s) (β := fun i x => Card B x → Expr x) (legal_x J_2) (x := fun i => x (ieval r (ieval r_1 i))) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Target s) (T := internalSpace Dyn) (f := fun x_3 => x) (Plot.asLegal (α := fun i => Target s) ‹Plot (α := fun i => Target s) (S := internalSpace Dyn) x› J_2) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2))))) (x := fun i => x_1 (ieval r_1 i)) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x_3 => Card B (x (ieval r x_3))) (T := space) (f := fun x => x_1) (Plot.asLegal (α := fun i => Card B (x (ieval r i))) ‹Plot (α := fun i => Card B (x (ieval r i))) (S := space) x_1› J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2)))))))))

@[simp] theorem lock_zero (r) : E.lock r 0 = E.full r := by simp [lock,full]

theorem plug_lock (f r y) : plug f ▷ E.lock r y = (E.into f).lock r (plug f ⋆ₑ y) := by
  simp [lock,into]

theorem plug_full (f r) : plug f ▷ E.full r = (E.into f).full r := by simp [full,into]

variable {r : Sensor a}

theorem ok_lock (hr : B.sense r) {y} (hy : B.Good y) : B.Ok (E.lock r y) :=
  E.ok.sup (Budget.see_ok hr (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                  have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                  exact Classical.byContradiction q6)) (E.good.sub hy))

theorem ok_full (hr : B.sense r) : B.Ok (E.full r) :=
  E.ok.sup (Budget.see_ok hr (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                  have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                  exact Classical.byContradiction q6)) E.good)

variable {E} {U : Region s}

theorem On.lock (h : E.On U) (r) {y : Expr a} (hy : y.On U) :
    (E.lock r y).On U := by simp [Card.lock,h.1,h.2.sub hy]

theorem On.full (h : E.On U) (r) : (E.full r).On U := by simp [Card.full,h.1,h.2]

theorem On.cut_lock (h : E.On U) (r) {y : Expr a} (hy : y.On Uᶜ) :
    cut U ▷ E.lock r y = E.full r := by
  simp [Card.lock,Card.full,h.1.cut_eq,h.2.cut_eq,hy.cut_zero]
