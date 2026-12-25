-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Object
public import Mathlib.Tactic.Linarith

/-!
# Subspaces

`X.Sub` for `X : C.Obj`. Membership notation as for zones:
`x ∈ₕ U` expands to `U.contains x`, so annotate the RHS if needed.
`U ≤ V` means inclusion on elements at every precision; at top
precision alone suffices (`Obj.Sub.le_iff`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

namespace Obj

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

/-- Subspaces, presented as the zones between the denominator
and numerator (inclusive). -/
protected structure Sub (X : C.Obj) where
  zone : C.Zone X.wire
  lo : X.den ≤ zone
  hi : zone ≤ X.num

namespace Sub

instance : Law X.Sub C.zoneSpace := Law.pull zone

instance : AllLegal X.Sub := ⟨fun U => legal_all U.zone⟩

theorem legal_mk : Legal (@Obj.Sub.mk G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → C.Zone (x i).wire), Plot (α := fun i =>
    C.Zone (x i).wire) (S := C.zoneSpace) x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), (x i).den ≤ x_1 i), Plot (α := fun i => (x i).den ≤ x_1 i) (S := trivialSpace Unit) x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), x_1 i ≤ (x i).num), Plot
    (α := fun i => x_1 i ≤ (x i).num) (S := trivialSpace Unit) x_3 → Plot (α := fun i => Obj.Sub (x i)) (S := C.zoneSpace) fun i => { zone := x_1 i, lo := x_2 i, hi := x_3 i } from fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x =>
    (zone : C.Zone x.wire) → x.den ≤ zone → zone ≤ x.num → Obj.Sub x) fun J r x a => plot_fun (α := fun i => C.Zone (x i).wire) (β := fun i x_1 => (x i).den ≤ x_1 → x_1 ≤ (x i).num → Obj.Sub (x i)) fun J_1 r x_1 a_1 => plot_fun
    (α := fun i => (x (ieval r i)).den ≤ x_1 i) (β := fun i x_2 => x_1 i ≤ (x (ieval r i)).num → Obj.Sub (x (ieval r i))) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => x_1 (ieval r_1 i) ≤ (x (ieval r (ieval r_1 i))).num) (β := fun i x_3 =>
    Obj.Sub (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun i =>
    HX.Obj C) a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => C.Zone (x (ieval r (ieval r_1 j))).wire) (Plot.reindex (α := fun i => C.Zone (x (ieval r i)).wire) a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j))
    (Plot.reindex (α := fun i => (x (ieval r (ieval r_1 i))).den ≤ x_1 (ieval r_1 i)) a_2 r_2) x_3 a_3
  refine fun I X hX U hU lo hlo hi hhi => (?_ : Plot (α := fun i => Obj.Sub (X i)) (S := C.zoneSpace) fun i => { zone := U i, lo := lo i, hi := hi i })
  exact hU

theorem legal_zone : Legal (@zone G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i)), Plot x_1 → Plot fun i => (x_1 i).zone from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex a r) x_1 a_1
  refine fun I X hX U hU => (?_ : Plot fun i => (U i).zone)
  exact hU

theorem zone_injective : Function.Injective (@zone G kx C X) := by
  rintro ⟨z,_,_⟩ ⟨z',_,_⟩ h
  change z = z' at h; subst z; rfl

variable {U V : X.Sub} {x y : X.El s}

@[simp] theorem zone_inj : U.zone = V.zone ↔ U = V := zone_injective.eq_iff


def contains (U : X.Sub) (x : X.El s) : Prop :=
  ∃ p, ∃ h : p ∈ₕ U.zone, x = X.view p (U.hi h)

@[simp] theorem view_mem {p : C.Pin s X.wire} {h : p ∈ₕ X.num} :
    X.view p h ∈ₕ U ↔ p ∈ₕ U.zone := by
  constructor
  · rintro ⟨q,k,e⟩
    simpa using U.zone.add_mem (U.lo (view_eq.mp e)) k
  · exact fun hp => ⟨p,hp,rfl⟩

@[simp] theorem zero_mem (U : X.Sub) : (0 : X.El s) ∈ₕ U := ⟨0,U.zone.zero_mem,rfl⟩

theorem add_mem (U : X.Sub) (hx : x ∈ₕ U) (hy : y ∈ₕ U) : x + y ∈ₕ U := by
  obtain ⟨p,h,rfl⟩ := hx
  obtain ⟨q,k,rfl⟩ := hy
  exact ⟨_,U.zone.add_mem h k,rfl⟩

@[simp] theorem neg_mem_iff : -x ∈ₕ U ↔ x ∈ₕ U := by induction x using El.ind; simp
theorem neg_mem (U : X.Sub) (hx : x ∈ₕ U) : -x ∈ₕ U := neg_mem_iff.mpr hx
theorem sub_mem (U : X.Sub) (hx : x ∈ₕ U) (hy : y ∈ₕ U) : x - y ∈ₕ U :=
  sub_eq_add_neg x y ▸ U.add_mem hx (U.neg_mem hy)

@[simp] theorem exists_mem (U : X.Sub) : ∃ x : X.El s, x ∈ₕ U := ⟨0,U.zero_mem⟩

@[ext] theorem ext (h : ∀ x : X.El ⊤, x ∈ₕ U ↔ x ∈ₕ V) : U = V := by
  apply zone_injective
  ext p
  constructor
  · intro hp; exact view_mem.mp ((h (X.view p (U.hi hp))).mp (view_mem.mpr hp))
  · intro hp; exact view_mem.mp ((h (X.view p (V.hi hp))).mpr (view_mem.mpr hp))

instance : PartialOrder X.Sub where
  le U V := ∀ ⦃s⦄ ⦃x : X.El s⦄, x ∈ₕ U → x ∈ₕ V
  le_refl _ := fun _ _ => id
  le_trans _ _ _ h g := fun _ _ x => g (h x)
  le_antisymm _ _ h g := ext fun _ => ⟨fun x => h x, fun x => g x⟩

instance : Bot X.Sub := ⟨⟨X.den,le_rfl,X.le⟩⟩
instance : Top X.Sub := ⟨⟨X.num,X.le,le_rfl⟩⟩

@[simp] theorem zone_bot : (⊥ : X.Sub).zone = X.den := rfl
@[simp] theorem zone_top : (⊤ : X.Sub).zone = X.num := rfl

@[simp] theorem mem_bot : x ∈ₕ (⊥ : X.Sub) ↔ x = 0 := by
  induction x using El.ind; simp

@[simp] theorem mem_top : x ∈ₕ (⊤ : X.Sub) := by
  induction x using El.ind with | view p h => simpa

instance : BoundedOrder X.Sub where
  bot_le _ := by intro s x hx; rw [mem_bot.mp hx]; simp
  le_top _ := fun _ _ _ => mem_top

instance : Min X.Sub := ⟨fun U V =>
  ⟨_, le_inf U.lo V.lo, inf_le_left.trans U.hi⟩⟩
instance : Max X.Sub := ⟨fun U V =>
  ⟨_, U.lo.trans le_sup_left, sup_le U.hi V.hi⟩⟩

@[simp] theorem zone_inf (U V : X.Sub) : (U ⊓ V).zone = U.zone ⊓ V.zone := rfl
@[simp] theorem zone_sup (U V : X.Sub) : (U ⊔ V).zone = U.zone ⊔ V.zone := rfl

@[simp] theorem mem_inf : x ∈ₕ U ⊓ V ↔ x ∈ₕ U ∧ x ∈ₕ V := by
  induction x using El.ind; simp

theorem mem_sup :
    x ∈ₕ U ⊔ V ↔ ∃ y, y ∈ₕ U ∧ ∃ z, z ∈ₕ V ∧ y + z = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,hq,r,hr,rfl⟩ := Zone.mem_sup.mp (show p ∈ₕ U.zone ⊔ V.zone from h)
    exact ⟨X.view q (U.hi hq), view_mem.mpr hq,
      X.view r (V.hi hr), view_mem.mpr hr, rfl⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩
    rw [add_view, view_mem, zone_sup]
    exact Zone.mem_sup.mpr ⟨q,hq,r,hr,rfl⟩

theorem legal_bot : Legal (fun X : C.Obj => (⊥ : X.Sub)) := by exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a :) (Plot.app (legal_den J) a :) :) (plot_proof fun i => instBot._proof_1) :)
                                                                                                         (plot_proof fun i => (x i).le) :)
theorem legal_top : Legal (fun X : C.Obj => (⊤ : X.Sub)) := by exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a :) (Plot.app (legal_num J) a :) :) (plot_proof fun i => (x i).le) :) (plot_proof
  fun i => instTop._proof_1) :)

instance : Lattice X.Sub where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  inf_le_left _ _ := fun _ _ h => (mem_inf.mp h).1
  inf_le_right _ _ := fun _ _ h => (mem_inf.mp h).2
  le_inf _ _ _ h g := fun _ _ hx => mem_inf.mpr ⟨h hx,g hx⟩
  le_sup_left _ V := fun _ _ hx => mem_sup.mpr ⟨_,hx,0,V.zero_mem,add_zero _⟩
  le_sup_right U _ := fun _ _ hx => mem_sup.mpr ⟨0,U.zero_mem,_,hx,zero_add _⟩
  sup_le _ _ W h g := by
    intro s x hx
    obtain ⟨_,hy,_,hz,rfl⟩ := mem_sup.mp hx
    exact W.add_mem (h hy) (g hz)

theorem legal_inf : Legal (fun (X : C.Obj) (U V : X.Sub) => U ⊓ V) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                                           (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                              (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Zone.legal_inf J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                                              (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (legal_zone J_2) (Plot.app (Plot.asLegal a J_2)
                                                                              (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                                              (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_zone J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                                              (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) :) :) (plot_proof fun i => instMin._proof_1 (x_1 (ieval r_1 i)) (x_2 i)) :) (plot_proof
  fun i => instMin._proof_2 (x_1 (ieval r_1 i)) (x_2 i)) :)
theorem legal_sup : Legal (fun (X : C.Obj) (U V : X.Sub) => U ⊔ V) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                                           (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                              (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                                              (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (legal_zone J_2) (Plot.app (Plot.asLegal a J_2)
                                                                              (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                                              (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_zone J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                                              (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) :) :) (plot_proof fun i => instMax._proof_1 (x_1 (ieval r_1 i)) (x_2 i)) :) (plot_proof
  fun i => instMax._proof_2 (x_1 (ieval r_1 i)) (x_2 i)) :)

theorem le_iff : U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, x ∈ₕ U → x ∈ₕ V := by
  refine ⟨fun h _ hx => h hx, fun h => inf_eq_left.mp (ext fun x => ?_)⟩
  rw [mem_inf]
  exact ⟨And.left,fun hx => ⟨hx,h hx⟩⟩

instance : ObsOrder X.Sub G where
  holds s U V := ∀ ⦃x : X.El s⦄, x ∈ₕ U → x ∈ₕ V
  holdsTop _ _ := le_iff.symm
  spec _ _ _ h := fun _ hx => h hx
  transitive _ _ _ _ h g := fun _ hx => g (h hx)

theorem leAt_iff : U ⊆[s] V ↔ ∀ ⦃x : X.El s⦄, x ∈ₕ U → x ∈ₕ V := .rfl

theorem eqAt_iff : U ≡[s] V ↔ ∀ x : X.El s, x ∈ₕ U ↔ x ∈ₕ V :=
  ⟨fun h _ => ⟨fun hx => h.1 hx, fun hx => h.2 hx⟩,
    fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem eqAt_mem (h : U ≡[s] V) : x ∈ₕ U ↔ x ∈ₕ V := eqAt_iff.mp h x

theorem leAt_zone : U.zone ⊆[s] V.zone ↔ U ⊆[s] V := by
  simp only [Zone.leAt_iff, leAt_iff, forall_view, view_mem]
  exact ⟨fun h p _ hp => h hp, fun h p hp => h p (U.hi hp) hp⟩

@[simp] theorem zone_le : U.zone ≤ V.zone ↔ U ≤ V := by
  rw [← leAt_top, leAt_zone, leAt_top]

def dim (U : X.Sub) : G.R := U.zone.dim - X.den.dim

theorem legal_dim : Legal (@dim G kx C) := by unfold dim; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Zone.legal_dim J_1) (Plot.app (legal_wire J_1)
                                                (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_zone J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                                (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Zone.legal_dim J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
  (legal_den J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))

@[simp] theorem dim_bot : (⊥ : X.Sub).dim = 0 := by simp [dim]

def leak (U V : X.Sub) : G.R := U.dim - (U ⊓ V).dim

theorem legal_leak : Legal (@leak G kx C) := by unfold leak; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (legal_dim J_2)
                                                  (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_dim J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_inf J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2))

@[simp] theorem leak_zone (U V : X.Sub) : U.zone.leak V.zone = U.leak V := by
  simp [Zone.leak, leak, dim]

theorem leAt_iff_vanish : U ⊆[s] V ↔ s.Vanish (U.leak V) := by
  rw [← leAt_zone, Zone.leAt_iff_vanish, leak_zone]

@[simp] theorem leak_eq_zero : U.leak V = 0 ↔ U ≤ V := by
  rw [← vanish_top, ← leAt_iff_vanish, leAt_top]

theorem dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  sub_le_sub (Zone.dim_mono (zone_le.mpr h)) le_rfl

theorem eq_of_le_of_dim_ge (h : U ≤ V) (d : V.dim ≤ U.dim) : U = V :=
  le_antisymm h (leak_eq_zero.mp (by
    rw [leak,inf_eq_right.mpr h, sub_eq_zero]
    exact le_antisymm d (dim_mono h)))

theorem leak_nonneg (U V : X.Sub) : 0 ≤ U.leak V :=
  sub_nonneg.mpr (dim_mono inf_le_left)

theorem dim_nonneg (U : X.Sub) : 0 ≤ U.dim :=
  dim_bot ▸ dim_mono (bot_le (a := U))

@[simp] theorem dim_eq_zero : U.dim = 0 ↔ U = ⊥ :=
  ⟨fun h => (eq_of_le_of_dim_ge bot_le (by rw [dim_bot,h])).symm,
    by rintro rfl; exact dim_bot⟩

theorem dim_inf_add_sup (U V : X.Sub) :
    (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  unfold dim
  rw [zone_inf,zone_sup]
  linarith [Zone.dim_inf_add_sup U.zone V.zone]

theorem leak_eq (U V : X.Sub) : U.leak V = (U ⊔ V).dim - V.dim := by
  unfold leak
  linarith [dim_inf_add_sup U V]

instance : IsModularLattice X.Sub where
  sup_inf_le_assoc_of_le := by
    intro U V W h s a ha
    obtain ⟨z,g⟩ := mem_inf.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp z
    exact mem_sup.mpr ⟨_, hx, _, mem_inf.mpr ⟨hy, by simpa using W.sub_mem g (h hx)⟩, rfl⟩

end Sub

/-- Length of an object. -/
def dim (X : C.Obj) : G.R := (⊤ : X.Sub).dim

theorem legal_dim : Legal (@dim G kx C) := by unfold dim; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) a) (Plot.app (Sub.legal_top J) a)
@[simp] theorem Sub.dim_top : (⊤ : X.Sub).dim = X.dim := rfl

theorem dim_nonneg (X : C.Obj) : 0 ≤ X.dim := Sub.dim_nonneg _
theorem Sub.dim_le (U : X.Sub) : U.dim ≤ X.dim := Sub.dim_mono le_top

/-- Intersect with the numerator and take the image. -/
def hull (X : C.Obj) (U : C.Zone X.wire) : X.Sub :=
  ⟨U ⊓ X.num ⊔ X.den, le_sup_right, sup_le inf_le_right X.le⟩

theorem legal_hull : Legal (@hull G kx C) := by unfold hull; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 =>
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) (Plot.app (Plot.app (Plot.app
                                                     (Zone.legal_sup J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :) (Plot.app (Plot.app (Plot.app
                                                     (Zone.legal_inf J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :) a_1 :) (Plot.app (legal_num J_1) (Plot.app
                                                     (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :) :) (Plot.app (legal_den J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                                     (plot_id J_1) :) :) :) :) :) (plot_proof fun i => hull._proof_1 (x (ieval r i)) (x_1 i)) :) (plot_proof fun i => hull._proof_2 (x (ieval r i)) (x_1 i)) :)

theorem mem_hull {U : C.Zone X.wire} {x : X.El s} :
    x ∈ₕ X.hull U ↔ ∃ p, p ∈ₕ U ∧ ∃ h, X.view p h = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    change p ∈ₕ U ⊓ X.num ⊔ X.den at h
    obtain ⟨q,hq,r,hr,rfl⟩ := Zone.mem_sup.mp h
    obtain ⟨hu,hn⟩ := Zone.mem_inf.mp hq
    exact ⟨q, hu, hn, view_eq.mpr (by simpa)⟩
  · rintro ⟨p,h,k,rfl⟩
    rw [Sub.view_mem]
    exact (show U ⊓ X.num ≤ (X.hull U).zone from le_sup_left) (Zone.mem_inf.mpr ⟨h,k⟩)

end Obj
end OAI.NumberTheory.RankCircuits.HX
