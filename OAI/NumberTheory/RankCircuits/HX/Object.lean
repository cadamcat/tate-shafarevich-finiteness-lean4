-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.ZoneDim
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Objects and elements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G}

/-- The fundamental objects of our category: (bounded) subquotients. -/
@[ext]
protected structure Obj (C : HX G kx) where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : den ≤ num

namespace Obj

variable {C : HX G kx} {s : Obs G}

/-! ## Legality -/

instance : Law C.Obj
    ((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)) :=
  Law.pull (β := (Σ A : kx.Wire, C.Zone A × C.Zone A)) (fun X => ⟨X.wire,X.num,X.den⟩)

instance : AllLegal C.Obj :=
  ⟨fun X I => ⟨legal_all X.wire I,legal_all X.num I,legal_all X.den I⟩⟩

theorem legal_mk : Legal (@Obj.mk G kx C) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → kx.Wire), Plot (α := fun i => kx.Wire) (S := internalSpace Dyn) x → ∀ (x_1 : (i : Obj.El ↑I) → C.Zone (x i)), Plot (α := fun i => C.Zone (x i))
    (S := C.zoneSpace) x_1 → ∀ (x_2 : (i : Obj.El ↑I) → C.Zone (x i)), Plot (α := fun i => C.Zone (x i)) (S := C.zoneSpace) x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I), x_2 i ≤ x_1 i), Plot (α := fun i => x_2 i ≤ x_1 i)
    (S := trivialSpace Unit) x_3 → Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) fun i => { wire := x i, num := x_1 i, den := x_2 i, le := x_3 i } from fun I => plot_fun
    (α := fun i => kx.Wire) (β := fun i x => (num den : C.Zone x) → den ≤ num → HX.Obj C) fun J r x a => plot_fun (α := fun i => C.Zone (x i)) (β := fun i x_1 => (den : C.Zone (x i)) → den ≤ x_1 → HX.Obj C) fun J_1 r x_1 a => plot_fun
    (α := fun i => C.Zone (x (ieval r i))) (β := fun i x_2 => x_2 ≤ x_1 i → HX.Obj C) fun J_2 r_1 x_2 a => plot_fun (α := fun i => x_2 i ≤ x_1 (ieval r_1 i)) (β := fun i x => HX.Obj C) fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r
    (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => kx.Wire) (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_2) => x (ieval r (ieval r_1 j))) (Plot.reindex (α := fun j => kx.Wire) (S := internalSpace Dyn) (x := fun
    (j : Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex (α := fun i => kx.Wire) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => kx.Wire) (S := internalSpace Dyn) x› r : Plot (α := fun j => kx.Wire) (S := internalSpace Dyn) fun j => x
    (ieval r j)) r_1 : Plot (α := fun j => kx.Wire) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 j))) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => C.Zone (x (ieval r (ieval r_1 j))))
    (S := C.zoneSpace) (x := fun (j : Obj.El ↑J_2) => (x_1 (ieval r_1 j) : C.Zone (x (ieval r (ieval r_1 j))))) (Plot.reindex (α := fun i => C.Zone (x (ieval r i))) (S := C.zoneSpace) (x := x_1) ‹Plot (α := fun i => C.Zone (x (ieval r i)))
    (S := C.zoneSpace) x_1› r_1 : Plot (α := fun j => C.Zone (x (ieval r (ieval r_1 j)))) (S := C.zoneSpace) fun j => x_1 (ieval r_1 j)) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => C.Zone (x (ieval r (ieval r_1 i))))
    (S := C.zoneSpace) (x := x_2) ‹Plot (α := fun i => C.Zone (x (ieval r (ieval r_1 i)))) (S := C.zoneSpace) x_2› r_2) x_3 ‹Plot (α := fun i => LE.le (α := C.Zone (x (ieval r (ieval r_1 (ieval r_2 i))))) (x_2 (ieval r_2 i)) (x_1 (ieval r_1
    (ieval r_2 i)))) (S := trivialSpace Unit) x_3›
  refine fun I A hA U hU V hV h hh => (?_ : Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) fun i => { wire := A i, num := U i, den := V i, le := h i })
  exact ⟨hA,hU,hV⟩

theorem legal_wire : Legal (@wire G kx C) := legal_fun fun _ _ h => h.1
theorem legal_num : Legal (@num G kx C) := legal_fun fun _ _ h => h.2.1
theorem legal_den : Legal (@den G kx C) := legal_fun fun _ _ h => h.2.2


/-! ## Representatives -/

def El (X : C.Obj) (s : Obs G) : Type 1 :=
  (C.repr s X.num) ⧸ (C.repr s X.den).addSubgroupOf (C.repr s X.num)

instance (X : C.Obj) : AddCommGroup (X.El s) :=
  inferInstanceAs (AddCommGroup ((C.repr s X.num) ⧸
    (C.repr s X.den).addSubgroupOf (C.repr s X.num)))

def view (X : C.Obj) (p : C.Pin s X.wire) (h : p ∈ₕ X.num) : X.El s :=
  QuotientAddGroup.mk (⟨p,h⟩ : C.repr s X.num)

variable {X : C.Obj} {p q : C.Pin s X.wire}

@[elab_as_elim] theorem El.ind {motive : X.El s → Prop} (x : X.El s)
    (view : ∀ p h, motive (X.view p h)) : motive x :=
  QuotientAddGroup.induction_on x (fun p => view p.1 p.2)

@[simp] theorem view_eq {h : p ∈ₕ X.num} {k : q ∈ₕ X.num} :
    X.view p h = X.view q k ↔ p - q ∈ₕ X.den :=
  QuotientAddGroup.eq_iff_sub_mem

@[simp] theorem view_zero (X : C.Obj) :
    X.view 0 X.num.zero_mem = (0 : X.El s) := rfl

@[simp] theorem view_eq_zero {h : p ∈ₕ X.num} :
    X.view p h = 0 ↔ p ∈ₕ X.den := by rw [← view_zero, view_eq, sub_zero]

@[simp] theorem add_view {h : p ∈ₕ X.num} {k : q ∈ₕ X.num} :
    X.view p h + X.view q k = X.view (p+q) (X.num.add_mem h k) := rfl

@[simp] theorem neg_view {h : p ∈ₕ X.num} :
    -X.view p h = X.view (-p) (X.num.neg_mem h) := rfl

@[simp] theorem sub_view {h : p ∈ₕ X.num} {k : q ∈ₕ X.num} :
    X.view p h - X.view q k = X.view (p-q) (X.num.sub_mem h k) := rfl

theorem exists_view {P : X.El s → Prop} :
    (∃ x, P x) ↔ ∃ p h, P (X.view p h) := by
  constructor
  · rintro ⟨x,H⟩
    induction x using El.ind
    exact ⟨_,_,H⟩
  · exact fun ⟨_,_,H⟩ => ⟨_,H⟩

theorem forall_view {P : X.El s → Prop} :
    (∀ x, P x) ↔ ∀ p h, P (X.view p h) :=
  ⟨fun H _ _ => H _, fun H x => El.ind x H⟩

instance : Law (X.El s) (C.pinSpace s).witness :=
  Law.present (fun p x => ∃ h, x = X.view p h)

theorem legal_view : Legal (@view G kx C s) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → C.Pin s (x i).wire), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Zone.contains (x i).num (x_1 i)), Plot x_2 → Plot fun i => view (x i)
    (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j))
    (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I X hX p hp h hh => (?_ : Plot fun i => view (X i) (p i) (h i))
  exact (plot_present (fun i p x => ∃ h, x = (X i).view p h) _).mpr
    ⟨p,hp,fun i => ⟨h i,rfl⟩⟩

instance : AllLegal (X.El s) := ⟨by
  intro x
  induction x using El.ind
  rename_i p4_1 p4_2
  exact fun I =>
          Plot.app (Plot.app (Plot.app (legal_view I) (legal_auto X I)) (legal_auto p4_1 I))
            (plot_proof fun i => ‹Zone.contains X.num p4_1›)⟩

theorem plot_el {I : Probe} {X : I → C.Obj} {x : ∀ i, (X i).El s} (hx : Plot x) :
    ∃ p : ∀ i, C.Pin s (X i).wire, Plot p ∧
      ∃ h : ∀ i, p i ∈ₕ (X i).num, x = fun i => (X i).view (p i) (h i) := by
  obtain ⟨p,hp,H⟩ := (plot_present (fun i p x => ∃ h, x = (X i).view p h) _).mp hx
  choose h e using H
  exact ⟨p,hp,h,funext e⟩

theorem legal_zero : Legal (fun X : C.Obj => (0 : X.El s)) := by
  simp only [← view_zero]; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_view J) ‹Plot x›) (Plot.app (C.legal_zero s J) (Plot.app (legal_wire J) ‹Plot x›))) (plot_proof fun i => Zone.zero_mem (x i).num)

theorem legal_add :
    Legal (fun (X : C.Obj) (x y : X.El s) => x + y) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → El (x i) s), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → El (x i) s), Plot x_2 → Plot fun i => x_1 i + x_2 i from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I X hX x hx y hy => (?_ : Plot fun i => x i + y i)
  obtain ⟨p,hp,h,rfl⟩ := plot_el hx
  obtain ⟨q,hq,k,rfl⟩ := plot_el hy
  simp only [add_view]
  exact Plot.app
          (Plot.app (Plot.app (legal_view I) hX)
            (Plot.app (Plot.app (Plot.app (C.legal_add s I) (Plot.app (legal_wire I) hX)) hp) hq))
          (plot_proof fun i => Zone.add_mem (X i).num (h i) (k i))

theorem legal_neg : Legal (fun (X : C.Obj) (x : X.El s) => -x) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → El (x i) s), Plot x_1 → Plot fun i => -x_1 i from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I X hX x hx => (?_ : Plot fun i => -x i)
  obtain ⟨p,hp,h,rfl⟩ := plot_el hx
  simp only [neg_view]
  exact Plot.app
          (Plot.app (Plot.app (legal_view I) hX)
            (Plot.app (Plot.app (HX.legal_neg I) (Plot.app (legal_wire I) hX)) hp))
          (plot_proof fun i => Zone.neg_mem (X i).num (h i))

theorem legal_sub :
    Legal (fun (X : C.Obj) (x y : X.El s) => x - y) := by
  simp only [sub_eq_add_neg]; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_add J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (legal_neg J_2) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)

end Obj
end OAI.NumberTheory.RankCircuits.HX
