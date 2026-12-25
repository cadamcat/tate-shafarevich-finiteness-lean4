-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Clock
public import OAI.NumberTheory.RankCircuits.HX.SumHom
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open IPred

/-- Signed phase action. -/
structure Beat (c : Clock G) (X : C.Obj) where
  w : ℤˢ → (X ⟶ₕ X)
  legal_w : Legal w
  zero : w 0 = .id X
  add (a b) : w (a+b) = (w a).comp (w b)
  period (t) : w (c.N * t) = .id X
  half : w ((c.N/2 : ℕˢ) : ℤˢ) = -Hom.id X
  two_ker : (Hom.id X + Hom.id X).ker = ⊥

variable {c : Clock G} {X Z : C.Obj}

def Beat.Locks (u : Beat c X) (v : Beat c Z) (f : X ⟶ₕ Z) : Prop :=
  ∀ a, f.comp (u.w a) = (v.w a).comp f

def Beat.Stable (u : Beat c X) (U : X.Sub) : Prop :=
  ∀ a, (u.w a).image U ≤ U

/-- Lattice realization of internal masks by subobjects.
`I` arbitrary, not assumed testable. -/
structure Screen (I : NSA.Obj.{0}) (X : C.Obj) where
  atSet : IPred I → X.Sub
  legal_atSet : Legal atSet
  full : atSet fullP = ⊤
  empty : atSet emptyP = ⊥
  cap {u v t} : (∀ i, i ∈ t ↔ i ∈ u ∧ i ∈ v) → atSet t = atSet u ⊓ atSet v
  cup {u v t} : (∀ i, i ∈ t ↔ i ∈ u ∨ i ∈ v) → atSet t = atSet u ⊔ atSet v

variable {I D : NSA.Obj.{0}}

/-- Poly-size finite automaton reading coordinates with margins
recognizes the retention mask on a good domain. -/
def Reads {α : NSA.Obj.{0}} (P : ℝˢ)
    (x : α ⟶ᵢ I ⟶ᵢ fixed ℝ) (good θ : IPred α) : Prop :=
  ∃ (A : NSA.Obj.{0}) (_ : HFinite A) (s : fixed ℕ ⟶ᵢ α ⟶ᵢ A) (n : ℕˢ),
    (hcard A : ℝˢ) ≤ P ∧ (n : ℝˢ) ≤ P ∧
    (∀ a, a ∈ good → ∀ b, b ∈ good → s 0 a = s 0 b) ∧
    (∀ (t : ℕˢ), t < n → ∀ h : A, ∃ i : I,
      ∀ a, a ∈ good → ∀ b, b ∈ good → s t a = h → s t b = h →
        |x a i - x b i| ≤ P⁻¹ → s (t+1) a = s (t+1) b) ∧
    (∀ a, a ∈ good → ∀ b, b ∈ good → s n a = s n b →
      (a ∈ θ → b ∈ θ))

/-- Label spaces A,B,C' (input, control, output) have momenta x,y,z
indexed by I. For design in D and integer phase shift depending on control
we get an arrow X ⟶ Z specified even on parts restricted to sets of controls,
respecting conservation of momentum. -/
structure Rig (I D : NSA.Obj.{0}) (c : Clock G) (X Z : C.Obj) where
  A : NSA.Obj.{0}
  B : NSA.Obj.{0}
  C' : NSA.Obj.{0}
  x : A ⟶ᵢ I ⟶ᵢ fixed ℝ
  y : B ⟶ᵢ I ⟶ᵢ fixed ℝ
  z : C' ⟶ᵢ I ⟶ᵢ fixed ℝ
  sx : Screen A X
  sz : Screen C' Z
  u : Beat c X
  v : Beat c Z
  stable_x (p) : u.Stable (sx.atSet p)
  stable_z (p) : v.Stable (sz.atSet p)
  shift : D → (B ⟶ᵢ fixed ℤ) → IPred B → (X ⟶ₕ Z)
  legal_shift : Legal shift
  lock (d s p) : u.Locks v (shift d s p)
  plus (d s) {p q r} :
    (∀ b, b ∈ r ↔ b ∈ p ∨ b ∈ q) → (∀ b, b ∈ p → b ∈ q → False) →
    shift d s r = shift d s p + shift d s q
  phase (d : D) (s t : B ⟶ᵢ fixed ℤ) (p : IPred B) (j : ℤˢ) :
    (∀ b, b ∈ p → t b = s b + j) →
    shift d t p = (v.w j).comp (shift d s p)
  momentum (d s p) (l : IPred A) (r : IPred C') :
    (∀ a, a ∈ l → ∀ b, b ∈ p → ∀ c',
      (∀ i, |x a i - (z c' i + y b i)| ≤ (c.M : ℝˢ)⁻¹) → c' ∈ r) →
    (shift d s p).image (sx.atSet l) ≤ sz.atSet r

namespace Rig
variable (r : Rig I D c X Z)

def bare (d : D) := r.shift d (iconst _ (0 : ℤˢ)) fullP

def freq {A : NSA.Obj.{0}} (θ : D ⟶ᵢ IPred A) (a : A) : ℝˢ :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun ρ => ℝ) (fun ρ => Nat.cast
    (Nat.card { d // (delta% (delta% ρ.1).2) d (delta% ρ.2) }) / Nat.cast (Nat.card (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2)) A (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
    (delta% (delta% ρ.1).2) → (delta% ρ.2) → Prop) (Arr D (IPred A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty D) A) θ) a) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred A) _ (fun i => q4 i → Prop) q6 q9 :);
         have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q25 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → q4 (q12.run i) → Prop) (q14 : Rep q12.stage θ q13) => have q23 := (fun
         (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run i))) (q17 : Rep q15.stage a q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D _ (fun i => q2 (q12.run
         (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q12.run (q15.run i))) q18
         (Rep.reidx (Rep.reidx q5 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → Prop) (Arr D (IPred A)) _ θ _ (fun i => q13 (q15.run i)) q19 (@Rep.reidx _ _ _ θ q13 q14 q15) :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ a _ q16 q20 q17 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.card { d // ρ.1.2 d ρ.2 }) / Nat.cast (Nat.card ρ.1.1.1.2)) _ (fixed ℝ) _ q21
         (@Transfer.tr_std q15.stage Type ℝ) :); (Transfer.doneBase q15.stage _ q22 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q12) q23 :) :); (Transfer.discharge _ _ (Arr D (IPred A)) _ _ q11 q25 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
       exact Transfer.doneClose _ _ q31))

/-- Coverage by readable retention masks; loss budget h.
Parameter P for polynomial bounds. -/
structure Laser (P p : ℝˢ) (h : G.R) where
  bound_x (a i) : |r.x a i| ≤ P
  bound_y (b i) : |r.y b i| ≤ P
  bound_z (a i) : |r.z a i| ≤ P
  dim_x : X.dim ≤ G.res P
  nonneg : 0 ≤ p
  le_one : p ≤ 1
  θ : D ⟶ᵢ IPred r.A
  good : IPred r.A
  coverage (a) : a ∈ good → p ≤ freq θ a
  reads (d) : Reads P r.x good (θ d)
  loss (d) :
    (X.dim - (r.sx.atSet good).dim) +
      (r.sx.atSet (θ d) ⊓ (r.bare d).ker).dim ≤ h

end Rig

/-- One programmable arrow, as internal parameters. The shift can
depend on control's momentum vector. -/
abbrev Play (I D : NSA.Obj.{0}) := D ×ᵢ ((I ⟶ᵢ fixed ℝ) ⟶ᵢ fixed ℤ)

/-- Multiple rows each with arbitrarily many columns. -/
abbrev Choir (I D : NSA.Obj.{0}) (m : ℕˢ) :=
  HFin m ⟶ᵢ fixed ℕ ⟶ᵢ Play I D

abbrev Stage (X : C.Obj) (k : ℕˢ) [G.Small (HFin k)] :=
  Πₕ _ : HFin k, X

namespace Rig
variable (r : Rig I D c X Z)

def eval (a : Play I D) : X ⟶ₕ Z :=
  r.shift (ifst a) (icomp (isnd a) r.y) fullP

theorem legal_eval : Legal r.eval := by
  have := r.legal_shift
  unfold eval
  exact fun I_1 =>
          plot_fun fun J r_1 x a =>
            Plot.app
              (Plot.app
                (Plot.app (r.legal_shift J)
                  (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                    (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                      (legal_auto
                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                          (GermKit.U.standard Type)
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                            Transfer.Prog.empty D)
                          ((I ⟶ᵢ fixed ℝ) ⟶ᵢ fixed ℤ))
                        J)
                      ‹Plot x›)))
                (Transfer.Prog.plot_read
                  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) ×
                    (ρ.1.1.1.2 → ρ.1.1.2))
                  (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2)
                  (Transfer.Prog.plot_push
                    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))
                    (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
                    (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
                      (fun ρ => ρ.1.2 → ρ.2)
                      (legal_auto
                        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
                          (GermKit.U.standard Type)
                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                            (GermKit.U.standard Type)
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                              Transfer.Prog.empty r.B)
                            (I ⟶ᵢ fixed ℝ))
                          (fixed ℤ))
                        J)
                      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                        (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                          (fun ρ => ρ.1.2 × ρ.2)
                          (legal_auto
                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                              (GermKit.U.standard Type)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                Transfer.Prog.empty D)
                              ((I ⟶ᵢ fixed ℝ) ⟶ᵢ fixed ℤ))
                            J)
                          ‹Plot x›)))
                    (legal_auto r.y J))))
              (legal_auto fullP J)

variable {m : ℕˢ} [G.Small (HFin m)] (k : ℕˢ) [G.Small (HFin k)]

def run (M : Choir I D m) : Stage X k ⟶ₕ Stage Z m :=
  Hom.pi fun i => Hom.copi fun j => r.eval (M i (hval j))

theorem legal_run : Legal (r.run (m:=m) k) := by
  unfold run; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi J) (legal_auto (HFin m) J)) (plot_proof fun i => ‹Scale.Small G (HFin m)›)) (legal_auto (Stage X k) J)) (plot_fun
    fun J_1 r x a => legal_auto Z J_1)) (plot_fun fun J_1 r_2 x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi J_1) (legal_auto (HFin k) J_1)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (legal_auto Z J_1))
    (plot_fun fun J r x a => legal_auto X J)) (plot_fun fun J_2 r_3 x_2 a => Plot.app (legal_eval r J_2) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_2) (legal_auto (fixed ℕ) J_2)) (legal_auto (Play I D) J_2)) (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_ieval J_2) (legal_auto (HFin m) J_2)) (legal_auto (fixed ℕ ⟶ᵢ Play I D) J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))
    (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J_2) ‹Plot x_2›)))))

end Rig

/-- Short list of matrix trials, with testable index count. -/
structure Menu (I D : NSA.Obj.{0}) (m : ℕˢ) where
  seeds : NSA.Obj.{0}
  [test : Testable seeds]
  [nonempty : Nonempty seeds]
  trial : seeds ⟶ᵢ Choir I D m

attribute [instance] Menu.test Menu.nonempty

/-- Uniform conclusion: for each rig with these common parameters,
whose k-pack of inputs fits in V by any monomorphism, there is a
successful menu entry. Races are thus over a single testable menu
(critical in the sparse discipline). -/
def Menu.Solves {m : ℕˢ} [G.Small (HFin m)] (M : Menu I D m)
    (V : C.Obj) (c : Clock G) (P : ℝˢ) (ε : G.R) : Prop :=
  ∀ {k : ℕˢ} [G.Small (HFin k)] {X Z : C.Obj}
    (r : Rig I D c X Z) {p : ℝˢ} {h : G.R},
    r.Laser P p h → (k : ℝˢ) ≤ p * m →
    ∀ f : Stage X k ⟶ₕ V, f.ker = ⊥ →
    ∀ b : G.R, 0 ≤ b → G.res m ≤ b^2 →
      ∃ s, (r.run k (M.trial s)).ker.dim ≤ G.res m * h + b * X.dim + ε

end OAI.NumberTheory.EllipticRank.SAM
