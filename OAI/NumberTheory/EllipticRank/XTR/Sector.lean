-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.HX.Sub

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Subquotient hi/lo; also a cut on an identity arrow.
Hence uses componentwise order (not interval inclusion). -/
@[ext] structure Sector (V : C.Obj) where
  lo : V.Sub
  hi : V.Sub
  le : lo ≤ hi

namespace Sector

instance : Law (Sector V) (C.zoneSpace.prod C.zoneSpace) :=
  Law.pull fun s => (s.lo, s.hi)
instance : AllLegal (Sector V) :=
  ⟨fun s I => ⟨legal_all s.lo I, legal_all s.hi I⟩⟩

theorem legal_mk : Legal (@Sector.mk G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i)), Plot (α := fun i =>
    Obj.Sub (x i)) (S := C.zoneSpace) x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i)), Plot (α := fun i => Obj.Sub (x i)) (S := C.zoneSpace) x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), x_1 i ≤ x_2 i), Plot (α := fun i => x_1 i ≤ x_2 i)
    (S := trivialSpace Unit) x_3 → Plot (α := fun i => Sector (x i)) (S := Space.prod C.zoneSpace C.zoneSpace) fun i => { lo := x_1 i, hi := x_2 i, le := x_3 i } from fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x =>
    (lo hi : Obj.Sub x) → lo ≤ hi → Sector x) fun J r x a => plot_fun (α := fun i => Obj.Sub (x i)) (β := fun i x_1 => (hi : Obj.Sub (x i)) → x_1 ≤ hi → Sector (x i)) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Obj.Sub (x (ieval r i)))
    (β := fun i x_2 => x_1 i ≤ x_2 → Sector (x (ieval r i))) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => x_1 (ieval r_1 i) ≤ x_2 i) (β := fun i x_3 => Sector (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r
    (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun i => HX.Obj C) a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j =>
    Obj.Sub (x (ieval r (ieval r_1 j)))) (Plot.reindex (α := fun i => Obj.Sub (x (ieval r i))) a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => Obj.Sub (x (ieval r (ieval r_1 i)))) a_2 r_2) x_3 a_3
  refine fun I V hV l hl r hr h hh => (?_ : Plot (α := fun i => Sector (V i)) (S := Space.prod C.zoneSpace C.zoneSpace) fun i => { lo := l i, hi := r i, le := h i })
  exact ⟨hl,hr⟩
theorem legal_lo : Legal (@lo G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Sector (x i)), Plot x_1 → Plot fun i => (x_1 i).lo from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex a r) x_1 a_1
  refine fun I V hV s hs => (?_ : Plot fun i => (s i).lo); exact hs.1
theorem legal_hi : Legal (@hi G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Sector (x i)), Plot x_1 → Plot fun i => (x_1 i).hi from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex a r) x_1 a_1
  refine fun I V hV s hs => (?_ : Plot fun i => (s i).hi); exact hs.2

variable (s : Sector V)

def obj : C.Obj :=
  ⟨V.wire, s.hi.zone, s.lo.zone, Sub.zone_le.mpr s.le⟩

/-- Lifting a cut. -/
def up (U : s.obj.Sub) : V.Sub :=
  ⟨U.zone, s.lo.lo.trans U.lo, U.hi.trans s.hi.hi⟩

/-- Descending a cut: intersect then project. -/
def down (U : V.Sub) : s.obj.Sub :=
  s.obj.hull U.zone

theorem legal_obj : Legal (@obj G κ C) := by unfold obj; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_wire J_1) (Plot.app
                                               (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Sub.legal_zone J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                               (plot_id J_1)))) (Plot.app (Plot.app (legal_hi J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Sub.legal_zone J_1) (Plot.app
                                               (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_lo J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                               (plot_id J_1)))) a_1))) (plot_proof fun i => (fun {G} {κ} {C} {V} s => Sub.zone_le.mpr s.le) (x_1 i))
theorem legal_up : Legal (@up G κ C) := by unfold up; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                                             (x_1 : (j : NSA.Obj.El ↑J_1) → Sector (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Obj.Sub (obj (x_1
                                             (ieval r_1 j)))) (a_2 : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                             (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.app (legal_obj J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                             (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)) (plot_proof fun (i : NSA.Obj.El ↑J_2) =>
                                             (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (s : Sector V) (U : Obj.Sub (obj s)) => LE.le.trans s.lo.lo U.lo) (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun (i : NSA.Obj.El ↑J_2) =>
  (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (s : Sector V) (U : Obj.Sub (obj s)) => LE.le.trans U.hi s.hi.hi) (x_1 (ieval r_1 i)) (x_2 i))
theorem legal_down : Legal (@down G κ C) := by unfold down; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (legal_hull J_2) (Plot.app (Plot.app (legal_obj J_2)
                                                 (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) a_2)

@[simp] theorem up_zone (U : s.obj.Sub) : (s.up U).zone = U.zone := rfl

@[simp] theorem up_bot : s.up ⊥ = s.lo := rfl
@[simp] theorem up_top : s.up ⊤ = s.hi := rfl
@[simp] theorem up_inf (U W) : s.up (U ⊓ W) = s.up U ⊓ s.up W := rfl
@[simp] theorem up_sup (U W) : s.up (U ⊔ W) = s.up U ⊔ s.up W := rfl

@[simp] theorem up_le_up {U W} : s.up U ≤ s.up W ↔ U ≤ W := by
  rw [← Sub.zone_le]
  exact Sub.zone_le (U := U) (V := W)

theorem up_injective : Function.Injective s.up := by
  intro U W h; exact le_antisymm ((s.up_le_up).mp h.le) ((s.up_le_up).mp h.ge)

@[simp] theorem up_inj {U W} : s.up U = s.up W ↔ U = W := s.up_injective.eq_iff

@[simp] theorem lo_le (U) : s.lo ≤ s.up U := s.up_le_up.mpr bot_le
@[simp] theorem le_hi (U) : s.up U ≤ s.hi := s.up_le_up.mpr le_top

theorem up_down (U) : s.up (s.down U) = U ⊓ s.hi ⊔ s.lo := rfl

theorem up_down' (U) : s.up (s.down U) = (U ⊔ s.lo) ⊓ s.hi := by
  rw [up_down, sup_comm U, sup_inf_assoc_of_le _ s.le, sup_comm]

theorem up_down_of_between {U} (l : s.lo ≤ U) (h : U ≤ s.hi) :
    s.up (s.down U) = U := by
  rw [up_down, inf_eq_left.mpr h, sup_eq_left.mpr l]

@[simp] theorem down_up (U) : s.down (s.up U) = U :=
  s.up_injective (s.up_down_of_between (s.lo_le U) (s.le_hi U))

theorem down_mono : Monotone s.down := by
  intro U W h
  rw [← s.up_le_up, up_down, up_down]
  exact sup_le_sup_right (inf_le_inf_right _ h) _

@[simp] theorem down_bot : s.down ⊥ = ⊥ := s.up_injective (by simp [up_down])
@[simp] theorem down_top : s.down ⊤ = ⊤ := s.up_injective (by simp [up_down'])

theorem dim_up (U) : (s.up U).dim = U.dim + s.lo.dim := by
  change U.zone.dim - V.den.dim =
    (U.zone.dim - s.lo.zone.dim) + (s.lo.zone.dim - V.den.dim)
  ring

theorem dim_obj : s.obj.dim = s.hi.dim - s.lo.dim :=
  (eq_sub_iff_add_eq).mpr (s.dim_up ⊤).symm

@[simp] theorem leak_up (U W) : (s.up U).leak (s.up W) = U.leak W := by
  rw [Sub.leak,← up_inf,dim_up,dim_up,Sub.leak]
  ring

theorem dim_down (U : V.Sub) :
    (s.down U).dim = (U ⊓ s.hi).dim - (U ⊓ s.lo).dim := by
  have d := s.dim_up (s.down U)
  rw [up_down] at d
  have e := (U ⊓ s.hi).dim_inf_add_sup s.lo
  rw [d, inf_assoc, inf_eq_right.mpr s.le] at e
  linarith only [e]

/-- Compose intervals. Obj equality by reduction. -/
def sub (t : Sector s.obj) : Sector V :=
  ⟨s.up t.lo, s.up t.hi, s.up_le_up.mpr t.le⟩

theorem legal_sub : Legal (@sub G κ C) := by unfold sub; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                                               (x_1 : (j : NSA.Obj.El ↑J_1) → Sector (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Sector (obj (x_1
                                               (ieval r_1 j)))) (a_2 : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_up J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (legal_lo J_2) (Plot.app (Plot.app
                                               (legal_obj J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))) (Plot.app (Plot.app (Plot.app (legal_up J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app (Plot.app
                                               (legal_obj J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (s : Sector V) (t : Sector (obj s)) =>
  (up_le_up s).mpr t.le) (x_1 (ieval r_1 i)) (x_2 i))

theorem sub_obj (t : Sector s.obj) : (s.sub t).obj = t.obj := rfl

theorem sub_down (t : Sector s.obj) (U : V.Sub) :
    (s.sub t).down U = t.down (s.down U) := by
  apply (s.sub t).up_injective
  rw [up_down]
  change U ⊓ s.up t.hi ⊔ s.up t.lo = s.up (t.up (t.down _))
  rw [up_down, up_sup, up_inf, s.up_down, sup_comm _ s.lo,
    sup_inf_assoc_of_le _ (s.lo_le t.hi), inf_assoc,
    inf_eq_right.mpr (s.le_hi t.hi), sup_comm s.lo, sup_assoc, sup_eq_right.mpr (s.lo_le t.lo)]

def full (V : C.Obj) : Sector V := ⟨⊥,⊤,bot_le⟩

theorem legal_full : Legal (@full G κ C) := by unfold full; exact fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i => Sector) fun J r x a => Plot.app (α := fun i => LE.le (α := Obj.Sub (x i)) ⊥ ⊤) (β := fun i x_1 => Sector (x i))
                                                 (Plot.app (α := fun i => Obj.Sub (x i)) (β := fun i x_1 => ⊥ ≤ x_1 → Sector (x i)) (Plot.app (α := fun i => Obj.Sub (x i)) (β := fun i x_1 => (hi : Obj.Sub (x i)) → x_1 ≤ hi → Sector (x i))
                                                 (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (lo hi : Obj.Sub x) → lo ≤ hi → Sector x) (legal_mk J) a) (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (Sub.legal_bot J) a))
                                                 (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (Sub.legal_top J) a)) (x := fun i => (fun {G : Scale} {κ : Sig G} {C : HX G κ} (V : HX.Obj C) => (bot_le : LE.le
                                                 (α := Obj.Sub V) ⊥ ⊤)) (x i)) (plot_proof (p := fun i => LE.le (α := Obj.Sub (x i)) ⊥ ⊤) fun i => (fun {G : Scale} {κ : Sig G} {C : HX G κ} (V : HX.Obj C) => (bot_le : LE.le
  (α := Obj.Sub V) ⊥ ⊤)) (x i))

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj

/-! Sectors on V also serve as cuts on the identity vertical arrow V → V. -/

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Sector
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

instance : Lattice (Sector V) where
  le a b := a.lo ≤ b.lo ∧ a.hi ≤ b.hi
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,h.2.trans g.2⟩
  le_antisymm _ _ h g := Sector.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)
  sup a b := ⟨_,_,sup_le_sup a.le b.le⟩
  inf a b := ⟨_,_,inf_le_inf a.le b.le⟩
  le_sup_left _ _ := ⟨le_sup_left,le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right,le_sup_right⟩
  sup_le _ _ _ h g := ⟨sup_le h.1 g.1,sup_le h.2 g.2⟩
  inf_le_left _ _ := ⟨inf_le_left,inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right,inf_le_right⟩
  le_inf _ _ _ h g := ⟨le_inf h.1 g.1,le_inf h.2 g.2⟩

instance : BoundedOrder (Sector V) where
  top := ⟨⊤,⊤,le_rfl⟩
  bot := ⟨⊥,⊥,le_rfl⟩
  le_top _ := ⟨le_top,le_top⟩
  bot_le _ := ⟨bot_le,bot_le⟩

variable (a b : Sector V)

theorem le_def : a ≤ b ↔ a.lo ≤ b.lo ∧ a.hi ≤ b.hi := .rfl

@[simp] theorem lo_top : (⊤ : Sector V).lo = ⊤ := rfl
@[simp] theorem lo_bot : (⊥ : Sector V).lo = ⊥ := rfl
@[simp] theorem lo_inf : (a ⊓ b).lo = a.lo ⊓ b.lo := rfl
@[simp] theorem lo_sup : (a ⊔ b).lo = a.lo ⊔ b.lo := rfl

@[simp] theorem hi_top : (⊤ : Sector V).hi = ⊤ := rfl
@[simp] theorem hi_bot : (⊥ : Sector V).hi = ⊥ := rfl
@[simp] theorem hi_inf : (a ⊓ b).hi = a.hi ⊓ b.hi := rfl
@[simp] theorem hi_sup : (a ⊔ b).hi = a.hi ⊔ b.hi := rfl

theorem legal_top : Legal (fun X : C.Obj => (⊤ : X.Sector)) := by exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a :) (Plot.app (Sub.legal_top J) a :) :) (Plot.app (Sub.legal_top J) a :) :)
                                                                                                            (plot_proof fun i => instBoundedOrder._proof_1) :)
theorem legal_bot : Legal (fun X : C.Obj => (⊥ : X.Sector)) := by exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a :) (Plot.app (Sub.legal_bot J) a :) :) (Plot.app (Sub.legal_bot J) a :) :)
                                                                                                            (plot_proof fun i => instBoundedOrder._proof_3) :)
theorem legal_inf : Legal (fun (X : C.Obj) (a b : X.Sector) => a ⊓ b) := by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe)
                                                                              (r : NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → Sector (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El
                                                                              (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Sector (x (ieval r (ieval r_1 j)))) (a_2 : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2)
                                                                              (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app
                                                                              (Sub.legal_inf J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app
                                                                              (legal_lo J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                                              (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_lo J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                                              (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_2) (Plot.app
                                                                              (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app
                                                                              (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                                              (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                                              (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))) (plot_proof fun (i : NSA.Obj.El ↑J_2) =>
  (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (a b : Sector V) => inf_le_inf a.le b.le) (x_1 (ieval r_1 i)) (x_2 i))
theorem legal_sup : Legal (fun (X : C.Obj) (a b : X.Sector) => a ⊔ b) := by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe)
                                                                              (r : NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → Sector (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El
                                                                              (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Sector (x (ieval r (ieval r_1 j)))) (a_2 : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2)
                                                                              (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app
                                                                              (Sub.legal_sup J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app
                                                                              (legal_lo J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                                              (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_lo J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                                              (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_2) (Plot.app
                                                                              (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app
                                                                              (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                                              (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                                              (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))) (plot_proof fun (i : NSA.Obj.El ↑J_2) =>
  (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (a b : Sector V) => sup_le_sup a.le b.le) (x_1 (ieval r_1 i)) (x_2 i))

/-- Vertical image on the interval [a,b] in the arrow lattice, as a sector in V. -/
def through : Sector V := ⟨a.hi,b.lo ⊔ a.hi,le_sup_right⟩

theorem legal_through : Legal (@through G κ C) := by unfold through; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app
                                                       (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app (Plot.asLegal a J_2)
                                                       (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                                                       (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                       (Plot.app (legal_lo J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)) (Plot.app (Plot.app
                                                       (legal_hi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                       (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i => (fun {G} {κ} {C} {V} a b => le_sup_right) (x_1 (ieval r_1 i)) (x_2 i))

theorem through_dim : (a.through b).obj.dim = b.lo.leak a.hi := by
  rw [dim_obj]
  change (b.lo ⊔ a.hi).dim - _ = _
  unfold through Sub.leak
  dsimp
  linarith [b.lo.dim_inf_add_sup a.hi]

end OAI.NumberTheory.RankCircuits.HX.Obj.Sector
