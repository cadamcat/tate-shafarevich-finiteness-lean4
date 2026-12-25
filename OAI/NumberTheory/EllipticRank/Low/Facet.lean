-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Stable
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

structure Facet (p : b.P) (a : b.W) (X : b.Q.H.Obj) where
  high : Band b.Q.H (core a)
  low : Band b.H a
  lit : (b.ruby p).Lit high low
  plate : X ≃ₕ high.obj

namespace Facet
variable {b} {p : b.P} {X Y : b.Q.H.Obj}

def space (b : Booth) := ((b.Q.H.zoneSpace.prod b.Q.H.zoneSpace).prod
  (b.H.zoneSpace.prod b.H.zoneSpace)).prod b.Q.H.zoneSpace

instance : Law (b.Facet p a X) (space b) :=
  Law.pull (β := Σ z : Band b.Q.H (core a) × Band b.H a, X ≃ₕ z.1.obj)
    (fun h => ⟨(h.high,h.low),h.plate⟩)

instance : AllLegal (b.Facet p a X) := ⟨fun h I =>
  ⟨⟨legal_all h.high I,legal_all h.low I⟩,legal_all h.plate I⟩⟩

theorem legal_mk : Legal (@mk b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot (α := fun i => NSA.Obj.El b.P) (S := internalSpace Dyn) x → ∀ (x_1 : NSA.Obj.El ↑I → W b), Plot (α := fun i => W b)
    (S := internalSpace Dyn) x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot (α := fun i => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Band b.Q.H
    (core (x_1 i))), Plot (α := fun i => Band b.Q.H (core (x_1 i))) (S := Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace) x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Band (H b) (x_1 i)), Plot (α := fun i => Band (H b) (x_1 i)) (S := Space.prod
    (H b).zoneSpace (H b).zoneSpace) x_4 → ∀ (x_5 : ∀ (i : NSA.Obj.El ↑I), Lamp.Lit (ruby b (x i)) (x_3 i) (x_4 i)), Plot (α := fun i => Lamp.Lit (ruby b (x i)) (x_3 i) (x_4 i))
    (S := trivialSpace Unit) x_5 → ∀ (x_6 : (i : NSA.Obj.El ↑I) → x_2 i ≃ₕ Band.obj (x_3 i)), Plot (α := fun i => x_2 i ≃ₕ Band.obj (x_3 i)) (S := b.Q.H.zoneSpace) x_6 → Plot (α := fun i => Facet b (x i) (x_1 i) (x_2 i)) (S := space b)
    fun i => { high := x_3 i, low := x_4 i, lit := x_5 i, plate := x_6 i } from fun I => plot_fun (α := fun i => NSA.Obj.El b.P) (β := fun i x => {a : W b} → {X : HX.Obj b.Q.H} → (high : Band b.Q.H (core a)) → (low : Band
    (H b) a) → Lamp.Lit (ruby b x) high low → X ≃ₕ Band.obj high → Facet b x a X) fun J r x a => plot_fun (α := fun i => W b) (β := fun i x_1 => {X : HX.Obj b.Q.H} → (high : Band b.Q.H (core x_1)) → (low : Band (H b) x_1) → Lamp.Lit (ruby b
    (x i)) high low → X ≃ₕ Band.obj high → Facet b (x i) x_1 X) fun J_1 r x_1 a => plot_fun (α := fun i => HX.Obj b.Q.H) (β := fun i x_2 => (high : Band b.Q.H (core (x_1 i))) → (low : Band (H b) (x_1 i)) → Lamp.Lit (ruby b (x
    (ieval r i))) high low → x_2 ≃ₕ Band.obj high → Facet b (x (ieval r i)) (x_1 i) x_2) fun J_2 r_1 x_2 a => plot_fun (α := fun i => Band b.Q.H (core (x_1 (ieval r_1 i)))) (β := fun i x_3 => (low : Band (H b) (x_1
    (ieval r_1 i))) → Lamp.Lit (ruby b (x (ieval r (ieval r_1 i)))) x_3 low → x_2 i ≃ₕ Band.obj x_3 → Facet b (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i)) fun J_3 r_2 x_3 a => plot_fun (α := fun i => Band (H b) (x_1 (ieval r_1
    (ieval r_2 i)))) (β := fun i x_4 => Lamp.Lit (ruby b (x (ieval r (ieval r_1 (ieval r_2 i))))) (x_3 i) x_4 → x_2 (ieval r_2 i) ≃ₕ Band.obj (x_3 i) → Facet b (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) (x_2
    (ieval r_2 i))) fun J_4 r_3 x_4 a => plot_fun (α := fun i => Lamp.Lit (ruby b (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (x_3 (ieval r_3 i)) (x_4 i)) (β := fun i x_5 => x_2 (ieval r_2 (ieval r_3 i)) ≃ₕ Band.obj (A := core (x_1
    (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_3 (ieval r_3 i)) → Facet b (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))) fun J_5 r_4 x_5 a => plot_fun
    (α := fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))) ≃ₕ Band.obj (A := core (x_1 (ieval r_1 (ieval r_2 (ieval r_3
    (ieval r_4 i)))))) (x_3 (ieval r_3 (ieval r_4 i)))) (β := fun i x_6 => Facet b (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) fun J_6 r_5 x_6 a => h J_6 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) (Plot.reindex (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_5) => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_4) => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_3) => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_2) => x (ieval r (ieval r_1 j))) (Plot.reindex (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex (α := fun i => NSA.Obj.El b.P) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => NSA.Obj.El b.P) (S := internalSpace Dyn) x› r : Plot (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) fun j => x (ieval r j)) r_1 : Plot (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 j))) r_2 : Plot (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) r_3 : Plot (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) r_4 : Plot (α := fun j => NSA.Obj.El b.P) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) r_5) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))) (Plot.reindex (α := fun j => W b) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_5) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (α := fun j => W b) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (α := fun j => W b) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_3) => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => W b) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => W b) (S := internalSpace Dyn) (x := x_1) ‹Plot (α := fun i => W b) (S := internalSpace Dyn) x_1› r_1 : Plot (α := fun j => W b) (S := internalSpace Dyn) fun j => x_1 (ieval r_1 j)) r_2 : Plot (α := fun j => W b) (S := internalSpace Dyn) fun j => x_1 (ieval r_1 (ieval r_2 j))) r_3 : Plot (α := fun j => W b) (S := internalSpace Dyn) fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) r_4 : Plot (α := fun j => W b) (S := internalSpace Dyn) fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) r_5) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4
    (ieval r_5 j))))) (Plot.reindex (α := fun j => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_5) => x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (α := fun j => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_4) => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (α := fun j => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_3) => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) (x := x_2) ‹Plot (α := fun i => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) x_2› r_2 : Plot (α := fun j => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) fun j => x_2 (ieval r_2 j)) r_3 : Plot (α := fun j => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) fun j => x_2 (ieval r_2 (ieval r_3 j))) r_4 : Plot (α := fun j => HX.Obj b.Q.H) (S := Space.prod (internalSpace Dyn) (Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace)) fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) r_5) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (α := fun j => Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (S := Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace) (x := fun (j : NSA.Obj.El ↑J_5) => (x_3 (ieval r_3 (ieval r_4 j)) : Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))))) (Plot.reindex (α := fun j => Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))))) (S := Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace) (x := fun (j : NSA.Obj.El ↑J_4) => (x_3 (ieval r_3 j) : Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))))) (Plot.reindex (α := fun i => Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 i))))) (S := Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace) (x := x_3) ‹Plot (α := fun i => Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 i))))) (S := Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace) x_3› r_3 : Plot (α := fun j => Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))))) (S := Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace) fun j => x_3 (ieval r_3 j)) r_4 : Plot (α := fun j => Band b.Q.H (core (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (S := Space.prod b.Q.H.zoneSpace b.Q.H.zoneSpace) fun j => x_3 (ieval r_3 (ieval r_4 j))) r_5) (fun j => x_4 (ieval r_4 (ieval r_5 j))) (Plot.reindex (α := fun j => Band (H b) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (S := Space.prod (H b).zoneSpace (H b).zoneSpace) (x := fun (j : NSA.Obj.El ↑J_5) => (x_4 (ieval r_4 j) : Band (H b) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (Plot.reindex (α := fun i => Band (H b) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))
    (S := Space.prod (H b).zoneSpace (H b).zoneSpace) (x := x_4) ‹Plot (α := fun i => Band (H b) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (S := Space.prod (H b).zoneSpace (H b).zoneSpace) x_4› r_4 : Plot (α := fun j => Band (H b) (x_1
      (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (S := Space.prod (H b).zoneSpace (H b).zoneSpace) fun j => x_4
      (ieval r_4 j)) r_5) (fun j => x_5 (ieval r_5 j)) (Plot.reindex (α := fun i => Lamp.Lit (a := x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (ruby b (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i))) (x := x_5) ‹Plot (α := fun i => Lamp.Lit (a := x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (ruby b (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i))) (S := trivialSpace Unit) x_5› r_5) x_6 ‹Plot (α := fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))) ≃ₕ Band.obj (A := core (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (S := b.Q.H.zoneSpace) x_6›
  refine fun I p hp a ha X hX u hu v hv k hk F hF => (?_ : Plot (α := fun i => Facet b (p i) (a i) (X i)) (S := space b) fun i => { high := u i, low := v i, lit := k i, plate := F i })
  exact ⟨⟨hu,hv⟩,hF⟩

theorem legal_high : Legal (@high b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → W b), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Facet b (x i) (x_1 i)
    (x_2 i)), Plot x_3 → Plot fun i => (x_3 i).high from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I p hp a ha X hX u hu => (?_ : Plot fun i => (u i).high); exact hu.1.1

theorem legal_low : Legal (@low b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → W b), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Facet b (x i) (x_1 i)
    (x_2 i)), Plot x_3 → Plot fun i => (x_3 i).low from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I p hp a ha X hX u hu => (?_ : Plot fun i => (u i).low); exact hu.1.2

theorem legal_plate : Legal (@plate b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → W b), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Facet b (x i) (x_1 i)
    (x_2 i)), Plot x_3 → Plot fun i => (x_3 i).plate from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I p hp a ha X hX u hu => (?_ : Plot fun i => (u i).plate); exact hu.2

variable (h : b.Facet p a X)

abbrev obj := h.low.obj
theorem legal_obj : Legal (@obj b) := by unfold obj; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Band.legal_obj J_3) (Plot.app
                                           (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_low J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)

theorem has_gate : ∃ T, Portal.Maps T h.lit.gate h.plate.hom (Hom.id _) :=
  have id : (Hom.id h.obj).Bijective := (Iso.refl _).bijective
  Portal.exists_left h.plate.injective id.1 (by rw [h.plate.range_eq,id.2.range]; exact Portal.top _)

def gate : Portal b.tune X h.obj := h.has_gate.choose

theorem maps_plate : h.gate.Maps h.lit.gate h.plate.hom (Hom.id _) := h.has_gate.choose_spec

theorem view (z) : h.lit.gate.view (b.tune.shot h.plate.hom z) = h.gate.view z := by
  simpa using h.maps_plate z

theorem maps_symm : h.lit.gate.Maps h.gate h.plate.symm.hom (Hom.id _) := by
  apply Portal.Maps.cancel_mono _ h.maps_plate h.plate.injective
  have : h.plate.hom.comp h.plate.symm.hom = Hom.id _ := by ext; simp
  rw [this,Hom.id_comp]; exact Portal.id _

theorem test {U : X.Sub} {u : h.obj.Sub} :
    h.gate.Matches U u ↔ h.lit.gate.Matches (h.plate.image U) u :=
  have e : (Hom.id _).image u = u := Iso.image_refl u
  ⟨fun g => by simpa only [e] using h.maps_plate.image g,
   fun g => by simpa only [Iso.symm_image_image,e] using h.maps_symm.image g⟩

theorem roll {U : X.Sub} {u : h.obj.Sub} (e : h.gate.Matches U u)
    {T t} (k : b.t.Fix T t) : h.gate.Matches (U.roll T) (u.roll t) := by
  rw [h.test, Hom.image_roll]
  exact b.gate_roll _ (h.test.mp e) k

theorem back {U : X.Sub} {u : h.obj.Sub} (e : h.gate.Matches U u)
    {T t} (k : b.t.Fix T t) : h.gate.Matches (U.back T) (u.back t) := by
  have q (W : X.Sub) : h.plate.image W = h.plate.symm.preimage W := by
    rw [Iso.preimage_eq, Iso.symm_symm]
  rw [h.test,q,Hom.preimage_back,← q]
  exact b.gate_back _ (h.test.mp e) k

theorem stable {F : X ⟶ₕ X} {f : h.obj ⟶ₕ h.obj} (e : h.gate.Maps h.gate F f)
    (k : ∀ U, F.image U ≤ U) (w : h.obj.Sub) : f.image w ≤ w := by
  have g := h.maps_plate.comp (e.comp h.maps_symm)
  rw [Hom.id_comp,Hom.comp_id] at g
  refine b.stable _ g (fun U => ?_) w
  rw [Hom.image_comp,Hom.image_comp,Hom.image_le,Iso.image_symm]
  exact k _

variable {R : Band b.Q.H (core a)} {r : Band b.H a}

abbrev blank (i : (b.ruby p).Lit R r) : b.Facet p a R.obj :=
  ⟨_,_,i, Iso.refl _⟩

theorem legal_blank : Legal (@blank b) := by unfold blank; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                               (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                               (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                               (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Band.legal_obj J_4) (Plot.app (legal_core J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4)
                                               (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app
                                               (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
                                               (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_proof
                                               fun i => x_4 i)) (Plot.app (Iso.legal_refl J_4) (Plot.app (Plot.app (Band.legal_obj J_4) (Plot.app (legal_core J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4))))))

theorem gate_blank (i : (b.ruby p).Lit R r) : (blank i).gate = i.gate := by
  apply Portal.ext; apply AddEquiv.ext; intro z
  rw [← view]
  change i.gate.view (b.tune.shot (Hom.id _) z) = _
  rw [Tune.shot_id,Hom.id_apply]

def relabel (e : Y = X) : b.Facet p a Y := e.symm ▸ h

theorem legal_relabel : Legal (@relabel b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → W b), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_2 → ∀ (x_3 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Facet b
    (x_1 i) (x i) (x_2 i)), Plot x_4 → ∀ (x_5 : ∀ (i : NSA.Obj.El ↑I), x_3 i = x_2 i), Plot x_5 → Plot fun i => relabel (x_4 i) (x_5 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun
    fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => h J_5 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) (fun j => x_2 (ieval r_2 (ieval r_3
    (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) (fun j => x_3 (ieval r_3 (ieval r_4 j))) (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4) (fun j => x_4 (ieval r_4 j))
    (Plot.reindex ‹Plot x_4› r_4) x_5 ‹Plot x_5›
  refine fun I a ha p hp X hX Y hY g hg e he => (?_ : Plot fun i => relabel (g i) (e i))
  have : Y = X := funext e
  subst Y; exact hg

theorem relabel_obj (e : Y = X) : (h.relabel e).obj = h.obj := by cases e; rfl

end Facet
end Booth
