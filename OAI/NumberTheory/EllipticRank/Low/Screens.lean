-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Schedule

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h} [Sized h t] [s.Ready t]

def Screens (U : Film h a) (u : (s.low t).Zone a) : Prop :=
  Plays (p := s.bill t) U u

namespace Screens
variable {U V : Film h a} {u v : (s.low t).Zone a}

theorem mem (e : Screens U u) {o : Obs r.L} (x : (s.low t).Pin o a) :
    x ∈ₕ u ↔ x ∈ₕ U.montage :=
  Plays.watch e x

theorem size (e : Screens U u) : u.dim = U.len t := Plays.size e

theorem dim (e : Screens U u) : t.Span U.montage.dim u.dim := by
  rw [e.size]; exact U.span_dim

theorem le_iff (e : Screens U u) (k : Screens V v) :
    u ≤ v ↔ U.montage ⊆[t.zoom ⊤] V.montage :=
  Zone.le_iff.trans (Plays.incl e k _)

theorem eq_iff (e : Screens U u) (k : Screens V v) :
    u = v ↔ U.Same t V :=
  Plays.equate e k

theorem unique (e : Screens U u) (k : Screens U v) : u = v :=
  Plays.eq e k

theorem same (e : Screens U u) (k : Screens V u) : U.Same t V := Plays.same e k

theorem change (e : Screens U u) (k : U.Same t V) : Screens V u :=
  Plays.of_same e k

theorem dubs (e : Screens U u) : s.Dubs t U := Plays.ok e

theorem exists_rep (u : (s.low t).Zone a) : ∃ U, Screens U u :=
  ⟨_, Slide.play _⟩

theorem of_mem (k : ∀ x : (s.low t).Pin ⊤ a, x ∈ₕ u ↔ x ∈ₕ U.montage) : Screens U u :=
  let ⟨_,e⟩ := exists_rep u
  e.change (Film.same_of_mem (fun x => (e.mem x).symm.trans (k x)))

theorem lag (e : Screens U u) (k : s.Script U) : Screens (s.lag U) u :=
  e.change (Spool.Ready.lag k).symm

theorem bot : Screens ⊥ (⊥ : (s.low t).Zone a) := Slide.plays_bot

theorem prod (e : Screens U u) {V : Film h b} {v : (s.low t).Zone b} (k : Screens V v) :
    Screens (U.prod V) (u.prod v) := Slide.plays_prod e k

theorem image (e : Screens U u) (f : r.sig.Arr a b) :
    Screens (U.image f) (u.image f) := Slide.plays_image e _

theorem ker (e : Screens U u) (f : r.sig.Arr a b) :
    Screens (U.ker f) (u.ker f) := Slide.plays_ker e _

theorem inf (e : Screens U u) (k : Screens V v) : Screens (U ⊓ V) (u ⊓ v) :=
  of_mem (by simp [e.mem,k.mem])

theorem leak (e : Screens U u) (k : Screens V v) :
    t.Span (U.montage.leak V.montage) (u.leak v) := by
  rw [Zone.leak, e.size, (e.inf k).size]
  exact U.span_leak V

theorem plot {I : Probe} {A : I → r.sig.Wire} {u : ∀ i, (s.low t).Zone (A i)} :
    Plot u ↔ ∃ U, Plot U ∧ ∀ i, Screens (U i) (u i) :=
  Plays.plot

theorem legal {I : NSA.Obj} [Testable I] {A : I → r.sig.Wire}
    {u : ∀ i, (s.low t).Zone (A i)} :
    Legal u ↔ ∃ U : ∀ i, Film h (A i), Legal U ∧ ∀ i, Screens (U i) (u i) :=
  Plays.legal

theorem rplot {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    {u : ∀ i, (s.low t).Zone (A i)} :
    (s.low t).rplot u ↔ ∃ U, s.Stock U ∧ ∀ i, Screens (U i) (u i) := Iff.rfl

section
variable {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire}
  {U : ∀ i, Film h (A i)} {u : ∀ i, (s.low t).Zone (A i)}

theorem piZone (e : ∀ i, Screens (U i) (u i)) (hA : Legal A) (hU : Legal U) :
    Screens (Film.pi U) ((s.low t).piZone u) :=
  Slide.plays_pi hA hU e

theorem pi (e : ∀ i, Screens (U i) (u i)) (hA : Legal A) (hU : Legal U) :
    Screens (Film.pi U) (Zone.pi u) := by
  rw [Zone.pi, if_pos (And.intro hA (Screens.legal.mpr ⟨_,hU,e⟩))]
  exact piZone e hA hU

end

end Screens

namespace Spool

def project (s : Spool h) (t : Tune r.G r.L) [Sized h t] [s.Ready t]
    (U : Film h a) (ok : s.Dubs t U) : (s.low t).Zone a :=
  (s.bill t).cast U ok

theorem screens (s : Spool h) (t : Tune r.G r.L) [Sized h t] [s.Ready t]
    (U : Film h a) (ok : s.Dubs t U) :
    Screens U (s.project t U ok) :=
  (s.bill t).plays U ok

theorem legal_project : Legal (fun a => s.project (a := a) t) :=
  (s.bill t).legal_cast

def roof (s : Spool h) (t : Tune r.G r.L) [Sized h t] [s.Ready t]
    (a : r.sig.Wire) : (s.low t).Zone a :=
  s.project t ⊤ s.cheap_top.dubs

theorem legal_roof : Legal (s.roof t) := by unfold roof; exact fun (I : Probe) => @plot_fun.{2, 1, 2, 2} I (fun (i : NSA.Obj.El.{3} (Probe.obj I)) => Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) (fun
                                              (i : NSA.Obj.El.{3} (Probe.obj I)) => @Zone (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)) (internalSpace.{2} Dyn.{1}) (@zoneSpace (Reel.L r) (Reel.sig r)
                                              (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)) (fun (i : NSA.Obj.El.{3} (Probe.obj I)) => @instLawInternalSpaceDyn r) (fun (i : NSA.Obj.El.{3} (Probe.obj I)) => @zoneLaw (Reel.L r) (Reel.sig r)
                                              (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)) (fun (i : NSA.Obj.El.{3} (Probe.obj I)) (a : Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) =>
                                              @project r h a s t ‹@Sized r h t› ‹@Ready r h s t› (@Top.top.{1} (@Film r h a) (@Film.instTop r h a)) (@Cheap.dubs r h a t s (@Top.top.{1} (@Film r h a) (@Film.instTop r h a))
                                              (@cheap_top r h a s))) fun (J : Probe) (r_1 : NSA.Obj.El.{3} (Arr.{3, 3} (Probe.obj J) (Probe.obj I))) (x : NSA.Obj.El.{3} (Probe.obj J) → Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r)))
                                              (a : @Plot.{2, 2} J (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) (internalSpace.{2} Dyn.{1}) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) =>
                                              @instLawInternalSpaceDyn r) x) => @Plot.app.{0, 1, 0, 2} J (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Dubs r h (x i) s t (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i)))) (fun
                                              (i : NSA.Obj.El.{3} (Probe.obj J)) (x_1 : @Dubs r h (x i) s t (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i)))) => @Zone (Reel.L r) (Reel.sig r)
                                              (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) (x i)) (trivialSpace.{0} Unit) (@zoneSpace (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)) (fun
                                              (i : NSA.Obj.El.{3} (Probe.obj J)) => instLawTrivialSpaceUnit (@Dubs r h (x i) s t (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i))))) (fun (i : NSA.Obj.El.{3} (Probe.obj J))
                                              (x_1 : @Dubs r h (x i) s t (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i)))) => @zoneLaw (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) (x i)) (fun
                                              (i : NSA.Obj.El.{3} (Probe.obj J)) => @project r h (x i) s t ‹@Sized r h t› ‹@Ready r h s t› (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i)))) (@Plot.app.{2, 1, 2, 2} J (fun
  (i : NSA.Obj.El.{3} (Probe.obj J)) => @Film r h (x i)) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) (x_1 : @Film r h (x i)) => @Dubs r h (x i) s t x_1 → @Zone (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) (x i))
  (@Hall.filmSpace r h) (Space.hom.{0, 2} (trivialSpace.{0} Unit) (@zoneSpace (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›))) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Film.instLawFilmSpace r h (x i)) (fun
  (i : NSA.Obj.El.{3} (Probe.obj J)) (x_1 : @Film r h (x i)) => @instLawForallHom.{0, 1, 0, 2} (@Dubs r h (x i) s t x_1) (fun (ok : @Dubs r h (x i) s t x_1) => @Zone (Reel.L r) (Reel.sig r)
                                                       (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)
                                                         (x i)) (trivialSpace.{0} Unit) (@zoneSpace (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)) (instLawTrivialSpaceUnit (@Dubs r h (x i) s t x_1)) fun (x_2 : @Dubs r h (x i) s t x_1) => @zoneLaw (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) (x i)) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @project r h (x i) s t ‹@Sized r h t› ‹@Ready r h s t›) (@Plot.app.{2, 1, 2, 2} J (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) (x : Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) => (U : @Film r h x) → @Dubs r h x s t U → @Zone (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) x) (internalSpace.{2} Dyn.{1}) (Space.hom.{2, 2} (@Hall.filmSpace r h) (Space.hom.{0, 2} (trivialSpace.{0} Unit) (@zoneSpace (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @instLawInternalSpaceDyn r) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) (x : Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) => @instLawForallHom.{2, 1, 2, 2} (@Film r h x) (fun (U : @Film r h x) => @Dubs r h x s t U → @Zone (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) x) (@Hall.filmSpace r h) (Space.hom.{0, 2} (trivialSpace.{0} Unit) (@zoneSpace (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›))) (@Film.instLawFilmSpace r h x) fun (x_1 : @Film r h x) => @instLawForallHom.{0, 1, 0, 2} (@Dubs r h x s t x_1) (fun (ok : @Dubs r h x s t x_1) => @Zone (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) x) (trivialSpace.{0} Unit) (@zoneSpace (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›)) (instLawTrivialSpaceUnit (@Dubs r h x s t x_1)) fun (x_2 : @Dubs r h x s t x_1) => @zoneLaw (Reel.L r) (Reel.sig r) (@low r h s t ‹@Sized r h t› ‹@Ready r h s t›) x) (fun (x : NSA.Obj.El.{3} (Probe.obj J)) (a : Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) => @project r h a s t ‹@Sized r h t› ‹@Ready r h s t›) (@legal_project r h t s ‹@Sized r h t› ‹@Ready r h s t› J) x a) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i))) (@Plot.app.{2, 1, 2, 2} J (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Film r h) (internalSpace.{2} Dyn.{1}) (@Hall.filmSpace r h) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @instLawInternalSpaceDyn r) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Film.instLawFilmSpace r h) (fun (x : NSA.Obj.El.{3} (Probe.obj J)) (a : Knobs.Wire (@Sig.toKnobs (Reel.L r) (Reel.sig r))) => @Top.top.{1} (@Film r h a) (@Film.instTop r h a)) (@Film.legal_top r h J) x a)) (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Cheap.dubs r h (x i) t s (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h
                                                       (x i))) (@cheap_top r h (x i) s)) (@plot_proof J (fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Dubs r h (x i) s t (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i)))) fun (i : NSA.Obj.El.{3} (Probe.obj J)) => @Cheap.dubs r h (x i) t s (@Top.top.{1} (@Film r h (x i)) (@Film.instTop r h (x i))) (@cheap_top r h (x i) s))

theorem roof_screens : Screens ⊤ (s.roof t a) := s.screens ..

theorem mem_roof {o} (x : (s.low t).Pin o a) : x ∈ₕ s.roof t a := by
  rw [roof_screens.mem,Film.montage_top]; exact Sub.mem_top

theorem roof_all (u : (s.low t).Zone a) : u ≤ s.roof t a := by
  rw [Zone.le_iff]; exact fun x _ => mem_roof x

end Spool
