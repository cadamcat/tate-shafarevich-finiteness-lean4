-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Rush
public import OAI.NumberTheory.EllipticRank.Low.FilmSize
public import OAI.NumberTheory.RankCircuits.NSA.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

structure Spool (h : Hall r) where
  compiler : Compiler h.B
  budget : h.J → ℝˢ
  cap : ℝˢ
  pos (j) : 0 ≤ budget j
  capped (j) : budget j ≤ cap
  cap_nonneg : 0 ≤ cap

  wall {P : Probe} {A : P → r.sig.Wire} :
    Legal A →
      Rush compiler budget (fun p => (⊥ : Film h (A p))) ∧
      Rush compiler budget (fun p => (⊤ : Film h (A p)))

  Script : ∀ {x}, Film h x → Prop
  bot {x} : Script (⊥ : Film h x)
  top {x} : Script (⊤ : Film h x)
  image {x y} {U : Film h x} (f : r.sig.Arr x y) : Script U → Script (U.image f)
  ker {x y} {U : Film h x} (f : r.sig.Arr x y) : Script U → Script (U.ker f)
  prod {x y} {U : Film h x} {V : Film h y} : Script U → Script V → Script (U.prod V)
  pi {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)} :
    Legal A → Legal U → (∀ i, Script (U i)) → Script (Film.pi U)

  lag : ∀ {x}, Film h x → Film h x

  lag_script {x} {U : Film h x} : Script U → Script (lag U)
  lag_rush {I : NSA.Obj.{3}} {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)} :
    Rush compiler budget (fun i => (⊥ : Film h (A i))) →
    Rush compiler (fun j => budget j + 64) U →
      Rush compiler budget (fun i => lag (U i))

namespace Spool

structure Stock (s : Spool h) {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    (U : ∀ i, Film h (A i)) : Prop where
  script (i) : s.Script (U i)
  rush : Rush s.compiler s.budget U

/-- Point-stock. -/
def Cheap (s : Spool h) (U : Film h a) : Prop :=
  s.Stock (fun _ : Probe.solo => U)

def Dubs (s : Spool h) (t : Tune r.G r.L) (U : Film h a) : Prop :=
  ∃ V, s.Cheap V ∧ V.Same t U

/-- Final properties: lag doesn't change sufficiently nice films,
and sparsely indexed families admit cheap lifts jointly. -/
class Ready (s : Spool h) (t : Tune r.G r.L) : Prop where
  lag {x} {U : Film h x} : s.Script U → (s.lag U).Same t U
  joint {P : Probe} {A : P → r.sig.Wire} {U : ∀ p, Film h (A p)} :
    Legal A → Legal U → (∀ p, s.Dubs t (U p)) →
    ∃ V, s.Stock V ∧ ∀ p, (V p).Same t (U p)

variable {s : Spool h} {I J : NSA.Obj.{3}}

section
variable {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}

theorem Stock.pull (hU : s.Stock U) (g : J → I) (hg : IsInternal g) :
    s.Stock (fun j => U (g j)) :=
  ⟨fun _ => hU.script _, hU.rush.pull g hg⟩

theorem Stock.split (p p' : IPred I) (cp : ∀ i, i ∈ p' ↔ i ∉ p)
    (l : s.Stock (fun x : ISub p => U (ival x)))
    (rgt : s.Stock (fun x : ISub p' => U (ival x))) :
    s.Stock U :=
  ⟨fun i => by
    by_cases hi : i ∈ p
    · rw [← ival_isub i hi]; exact l.script _
    · rw [← ival_isub i ((cp i).mpr hi)]; exact rgt.script _,
    Rush.split p p' cp l.rush rgt.rush⟩

theorem Stock.legal (hU : s.Stock U) (hA : Legal A) : Legal U := hU.rush.legal hA

theorem Stock.cheap (hU : s.Stock U) (i : I) : s.Cheap (U i) :=
  hU.pull _ (isInternal_const ..)

end

theorem Cheap.script {U : Film h a} (hU : s.Cheap U) : s.Script U :=
  Stock.script hU (std PUnit.unit)

theorem Cheap.stock {U : Film h a} (hU : s.Cheap U) : s.Stock (fun _ : I => U) :=
  Stock.pull hU (fun _ => std PUnit.unit) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                 (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) q4
                                                 (@Transfer.tr_std q1 (Type 3) (PUnit.{4})) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : NSA.Obj.El (Arr I Probe.solo.obj))
                                                 (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → PUnit.{4}) (q10 : Rep q8.stage q7 q9) => have q21 := (fun (q11 : NSA.Obj.El I) (q12 : Reidx q8.stage)
                                                 (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q15 := (@Transfer.tr_std q12.stage (PUnit.{4}) PUnit.unit :);
                                                 have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                                 (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) q16 (@Transfer.tr_std q12.stage
                                                 (Type 3) (PUnit.{4})) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Probe.solo.obj) _ q7 _ (fun i => q9 (q12.run i)) q17 (Rep.reidx q10 q12) :);
                                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q11 _ q13 q18 q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Probe.solo.obj q7 q11) _ q19 :);
                                                 (Transfer.tr_eq _ _ _ (ieval q7 q11) _ _ q15 q20 :) :); (Transfer.tr_all _ _ (fun i => std PUnit.unit = ieval q7 i) (fun i i_1 => PUnit.unit = q9 i i_1) (Rep.reidx q3 q8) q21 :) :);
                                                 have q24 := (@Transfer.tr_ex q1 (Arr I Probe.solo.obj) (fun i => q2 i → PUnit.{4}) (fun g => ∀ (i : NSA.Obj.El I), std PUnit.unit = ieval g i) (fun i g =>
                                                 ∀ (i : q2 i), PUnit.unit = g i) q6 q23 :); have q27 := (fun (q25 : ShelfModel.Sample) => @AutoInt.solve (q2 q25) (PUnit.{4}) (fun i => PUnit.unit) :); (Transfer.doneBase q1 _
                                                 (Transfer.finish _ _ q24 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q29 :)
                                               exact AutoInt.of_spec (Transfer.doneClose _ _ q31)))

theorem Cheap.dubs {U : Film h a} (hU : s.Cheap U) : s.Dubs t U :=
  ⟨_,hU,.refl⟩

theorem Dubs.of_same {U V : Film h a} (hU : s.Dubs t U) (e : U.Same t V) : s.Dubs t V :=
  let ⟨_,hu,f⟩ := hU
  ⟨_,hu,f.trans e⟩

variable {P : Probe}

theorem stock_bot (s : Spool h) {A : P → r.sig.Wire} (hA : Legal A) :
    s.Stock (fun p => (⊥ : Film h (A p))) :=
  ⟨fun _ => s.bot,(s.wall hA).1⟩

theorem cheap_bot (s : Spool h) : s.Cheap (⊥ : Film h a) :=
  s.stock_bot (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J)

theorem cheap_top (s : Spool h) : s.Cheap (⊤ : Film h a) :=
  ⟨fun _ => s.top,(s.wall (A := fun _ : Probe.solo => a) (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J)).2⟩

variable (g : I → P) (A B : P → r.sig.Wire)

theorem lag_stock {U : ∀ i, Film h (A (g i))}
    {d : h.J → ℝˢ} (run : Rush s.compiler d U)
    (bd : ∀ j, d j ≤ s.budget j + 64)
    (ok : ∀ i, s.Script (U i))
    (hg : IsInternal g) (hA : Legal A) :
    s.Stock (fun i => s.lag (U i)) :=
  ⟨fun i => s.lag_script (ok i),
    s.lag_rush ((s.wall hA).1.pull g hg) (run.relax bd)⟩

theorem lag_prod {U : ∀ i, Film h (A (g i))} {V : ∀ i, Film h (B (g i))}
    (hU : s.Stock U) (hV : s.Stock V)
    (hg : IsInternal g) (hA : Legal A) (hB : Legal B) :
    s.Stock (fun i => s.lag ((U i).prod (V i))) :=
  lag_stock (hA := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) g (fun p => Knobs.prod (A p) (B p)) (hU.rush.product
    (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) g A B hV.rush hg)
    (by intro; linarith) (fun i => s.prod (hU.script i) (hV.script i)) hg

theorem lag_io (f : ∀ p, r.sig.Arr (A p) (B p)) {U : ∀ i, Film h (A (g i))}
    (hU : s.Stock U)
    (hg : IsInternal g) (hA : Legal A) (hB : Legal B)
    (hf : Legal f) :
    s.Stock (fun i => s.lag ((U i).image (f (g i)))) ∧
    s.Stock (fun i => s.lag ((U i).ker (f (g i)))) :=
  let ⟨r₁,r₂⟩ := hU.rush.io (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hf := by exact fun I => hf I) g A B f (s.wall hB).1 hg
  ⟨lag_stock (hA := by exact fun I => hB I) g B r₁ (by intro; linarith) (fun i => s.image _ (hU.script i)) hg,
   lag_stock (hA := by exact fun I => hA I) g A r₂ (by intro; linarith) (fun i => s.ker _ (hU.script i)) hg⟩

end Spool
