-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Factor

/-!
# Subobjects and quotients

These are realized by literally changing numerator or denominator,
and inclusion and projection maps come from the identity wire map.

Also vocabulary for viewing a zone as an object.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

namespace Obj.Sub

@[implicit_reducible] def obj (U : X.Sub) : C.Obj where
  wire := X.wire
  num := U.zone
  den := X.den
  le := U.lo

@[implicit_reducible] def quo (U : X.Sub) : C.Obj where
  wire := X.wire
  num := X.num
  den := U.zone
  le := U.hi

theorem legal_obj : Legal (@obj G kx C) := by unfold obj; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_wire J_1) (Plot.app
                                                (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_zone J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (legal_den J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun i => (x_1 i).lo)
theorem legal_quo : Legal (@quo G kx C) := by unfold quo; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_wire J_1) (Plot.app
                                                (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_num J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                (plot_id J_1))))) (Plot.app (Plot.app (legal_zone J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun i => (x_1 i).hi)

@[simp] theorem dim_obj (U : X.Sub) : U.obj.dim = U.dim := rfl

@[simp] theorem dim_quo (U : X.Sub) : U.quo.dim = X.dim - U.dim := by
  change X.num.dim - U.zone.dim =
    (X.num.dim - X.den.dim) - (U.zone.dim - X.den.dim)
  simp

theorem desc_inc (U : X.Sub) : Descends U.obj X (Knobs.id _) := by
  apply Descends.mk'
  · intro p hp
    rw [act_id]
    exact U.hi hp
  · intro p hp; rwa [act_id]

theorem desc_proj (U : X.Sub) : Descends X U.quo (Knobs.id _) := by
  apply Descends.mk'
  · intro p hp; rwa [act_id]
  · intro p hp
    rw [act_id]
    exact U.lo hp

def inc (U : X.Sub) : U.obj ⟶ₕ X := U.desc_inc.hom
def proj (U : X.Sub) : X ⟶ₕ U.quo := U.desc_proj.hom
theorem legal_inc : Legal (@inc G kx C) := by unfold inc; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.app (legal_obj J_1) (Plot.app
                                                (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                                (Plot.app (Knobs.Coherent.legal_id J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.app (legal_obj J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                (plot_id J_1)))) ‹Plot x_1›)))) (plot_proof fun i => desc_inc (x_1 i))
theorem legal_proj : Legal (@proj G kx C) := by unfold proj; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                  (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_quo J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
                                                  (Plot.app (Knobs.Coherent.legal_id J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (plot_proof fun i => desc_proj
  (x_1 i))

variable (U : X.Sub)

@[simp] theorem inc_view (p : C.Pin s U.obj.wire) (h : p ∈ₕ U.obj.num) :
    U.inc (U.obj.view p h) = X.view p (U.hi h) := by
  rw [inc, Descends.hom_view, view_eq, act_id, sub_self]
  exact Zone.zero_mem _

@[simp] theorem proj_view (p : C.Pin s X.wire) (h : p ∈ₕ X.num) :
    U.proj (X.view p h) = U.quo.view p h := by
  rw [proj, Descends.hom_view, view_eq, act_id, sub_self]
  exact Zone.zero_mem _

@[simp] theorem inc_injective : U.inc.Injective := by
  intro s x y
  induction x using El.ind
  induction y using El.ind
  rw [inc_view, inc_view, view_eq, view_eq]
  exact id

@[simp] theorem inc_mem (x : U.obj.El s) : U.inc x ∈ₕ U := by
  induction x using El.ind
  simpa

theorem exists_inc {U : X.Sub} {x : X.El s} (h : x ∈ₕ U) :
    ∃ p, U.inc p = x := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨_, inc_view U p hp⟩


@[simp] theorem inc_range : U.inc.range = U := by
  ext x
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨p,rfl⟩; exact U.inc_mem p, fun h => exists_inc h⟩

@[simp] theorem inc_eq {x y : U.obj.El s} : U.inc x = U.inc y ↔ x = y := U.inc_injective.eq_iff

@[simp] theorem inc_eq_zero {x : U.obj.El s} : U.inc x = 0 ↔ x = 0 :=
  by rw [← U.inc.apply_zero, inc_eq]

@[simp] theorem proj_surjective : U.proj.Surjective := by
  intro s y
  induction y using El.ind with | view p hp => exact ⟨_, proj_view U p hp⟩

@[simp] theorem proj_ker : U.proj.ker = U := by
  ext
  rename_i x
  induction x using El.ind
  rw [Hom.mem_ker,proj_view,view_eq_zero,view_mem]
  rfl

@[simp] theorem proj_eq_zero {x : X.El s} : U.proj x = 0 ↔ x ∈ₕ U := by
  rw [← Hom.mem_ker,U.proj_ker]

theorem proj_eq {x y : X.El s} : U.proj x = U.proj y ↔ x - y ∈ₕ U := by
  rw [← sub_eq_zero, ← Hom.apply_sub, proj_eq_zero]

@[simp] theorem proj_inc (x : U.obj.El s) : U.proj (U.inc x) = 0 := by simp


/-- Bundle an element. -/
def inObj {U : X.Sub} (x : X.El s) (h : x ∈ₕ U) : U.obj.El s :=
  (exists_inc h).choose

@[simp] theorem inc_inObj (x : X.El s) (h : x ∈ₕ U) : U.inc (inObj x h) = x :=
  (exists_inc h).choose_spec

theorem legal_inObj :
    Legal (fun (X : C.Obj) (U : X.Sub) (x : X.El s) (h : x ∈ₕ U) => inObj x h) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → El (x i) s), Plot x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), contains (x_1 i)
    (x_2 i)), Plot x_3 → Plot fun i => inObj (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1
    (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j))
    (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I X hX U hU x hx h hh => (?_ : Plot fun i => inObj (x i) (h i))
  obtain ⟨p,hp,e⟩ := Hom.lift_range (hX := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_obj J) (Plot.app (Plot.asLegal hX J) ‹Plot x›)) (Plot.app (Plot.asLegal hU J) ‹Plot x›))
    (hY := by exact fun I_1 => Plot.asLegal hX I_1) (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_inc J) (Plot.app (Plot.asLegal hX J) ‹Plot x›)) (Plot.app (Plot.asLegal hU J) ‹Plot x›))
    (hy := by exact fun I_1 => Plot.asLegal hx I_1) (fun i => (U i).inc) x (by simpa)
  have : (fun i => inObj (x i) (h i)) = p :=
    funext fun i => (U i).inc_injective (by rw [inc_inObj,e])
  rw [this]
  exact plot_iff_legal.mpr hp

end Obj.Sub

namespace Hom

/-- Restrict domain. -/
def restrict (f : X ⟶ₕ Y) (U : X.Sub) : U.obj ⟶ₕ Y := f.comp U.inc

/-- Restrict codomain. -/
def corestrict (f : X ⟶ₕ Y) (V : Y.Sub) (h : f.range ≤ V) : X ⟶ₕ V.obj :=
  V.inc.monoLift f V.inc_injective (by simpa)

/-- Restrict domain and codomain. -/
def subMap (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) :
    U.obj ⟶ₕ V.obj :=
  (f.restrict U).corestrict V (by rwa [restrict, range,image_comp,image_top,Sub.inc_range])

def desc (f : X ⟶ₕ Y) (U : X.Sub) (h : U ≤ f.ker) : U.quo ⟶ₕ Y :=
  U.proj.epiDesc f U.proj_surjective (by simpa)

def quoMap (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) :
    U.quo ⟶ₕ V.quo :=
  (V.proj.comp f).desc U (by
    rw [ker, preimage_comp, preimage_bot,Sub.proj_ker]
    exact image_le.mp h)

theorem legal_restrict : Legal (@restrict G kx C) := by unfold restrict; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                          (Plot.app (legal_comp J_3) (Plot.app (Plot.app (Sub.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                          (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Sub.legal_inc J_3) (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)
theorem legal_corestrict : Legal (@corestrict G kx C) := by unfold corestrict; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe)
                                                              (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → x
                                                              (ieval r (ieval r_1 j)) ⟶ₕ x_1 (ieval r_1 j)) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Obj.Sub (x_1
                                                              (ieval r_1 (ieval r_2 j)))) (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : ∀ (j : NSA.Obj.El ↑J_4), range (x_2 (ieval r_2
                                                              (ieval r_3 j))) ≤ x_3 (ieval r_3 j)) (a : Plot x_4) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_monoLift J_4) (Plot.app (Plot.app
                                                              (Sub.legal_obj J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                              (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                              (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
                                                              (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
                                                              (Plot.app (Sub.legal_inc J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                              (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app
                                                              (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
                                                              Sub.inc_injective (x_3 (ieval r_3 i)))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : X ⟶ₕ Y) (V : Obj.Sub Y)
  (h : range f ≤ V) => Eq.mpr (_root_.id (congrArg (LE.le (range f)) (Sub.inc_range V))) h) (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i)) (x_4 i))
theorem legal_subMap : Legal (@subMap G kx C) := by unfold subMap; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                      (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → x (ieval r
                                                      (ieval r_1 j)) ⟶ₕ x_1 (ieval r_1 j)) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Obj.Sub (x (ieval r (ieval r_1
                                                      (ieval r_2 j))))) (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))))
                                                      (a : Plot x_4) => plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (↑J_5 ⟶ᵢ ↑J_4)) (x_5 : ∀ (j : NSA.Obj.El ↑J_5), image (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (x_3 (ieval r_3
                                                      (ieval r_4 j))) ≤ x_4 (ieval r_4 j)) (a : Plot x_5) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_corestrict J_5) (Plot.app (Plot.app (Sub.legal_obj J_5) (Plot.app
                                                      (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5)
                                                      (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                      (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                      (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_restrict J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5)
                                                      (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app
                                                      (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                      (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                      (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app
                                                      (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (plot_proof fun (i : NSA.Obj.El ↑J_5) =>
  (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : X ⟶ₕ Y) (U : Obj.Sub X) (V : Obj.Sub Y) (h : image f U ≤ V) => Eq.mpr (_root_.id (congrArg (fun (_a : Sub.obj U ⟶ₕ Y) => range _a ≤ V) (restrict.eq_1 f U))) (Eq.mpr
  (_root_.id (congrArg (fun (_a : Obj.Sub Y) => _a ≤ V) (range.eq_1 (comp f (Sub.inc U))))) (Eq.mpr (_root_.id (congrArg (fun (_a : Obj.Sub Y) => _a ≤ V) (image_comp f (Sub.inc U) ⊤))) (Eq.mpr (_root_.id (congrArg (fun (_a : Obj.Sub X) =>
  image f _a ≤ V) (image_top (Sub.inc U)))) (Eq.mpr (_root_.id (congrArg (fun (_a : Obj.Sub X) => image f _a ≤ V) (Sub.inc_range U))) h))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i))
  (x_5 i))
theorem legal_desc : Legal (@desc G kx C) := by unfold desc; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                  (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → x (ieval r
                                                  (ieval r_1 j)) ⟶ₕ x_1 (ieval r_1 j)) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Obj.Sub (x (ieval r (ieval r_1
                                                  (ieval r_2 j))))) (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : ∀ (j : NSA.Obj.El ↑J_4), x_3 (ieval r_3 j) ≤ ker (x_2 (ieval r_2 (ieval r_3 j))))
                                                  (a : Plot x_4) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_epiDesc J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Sub.legal_quo J_4) (Plot.app
                                                  (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                  (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Sub.legal_proj J_4) (Plot.app
                                                  (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                  (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
                                                  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => Sub.proj_surjective (x_3 (ieval r_3 i)))) (plot_proof fun
  (i : NSA.Obj.El ↑J_4) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : X ⟶ₕ Y) (U : Obj.Sub X) (h : U ≤ ker f) => Eq.mpr (_root_.id (congrFun' (congrArg LE.le (Sub.proj_ker U)) (ker f))) h) (x_2 (ieval r_2
  (ieval r_3 i))) (x_3 (ieval r_3 i)) (x_4 i))
theorem legal_quoMap : Legal (@quoMap G kx C) := by unfold quoMap; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                      (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → x (ieval r
                                                      (ieval r_1 j)) ⟶ₕ x_1 (ieval r_1 j)) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Obj.Sub (x (ieval r (ieval r_1
                                                      (ieval r_2 j))))) (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))))
                                                      (a : Plot x_4) => plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (↑J_5 ⟶ᵢ ↑J_4)) (x_5 : ∀ (j : NSA.Obj.El ↑J_5), image (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (x_3 (ieval r_3
                                                      (ieval r_4 j))) ≤ x_4 (ieval r_4 j)) (a : Plot x_5) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_desc J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app
                                                      (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                      (plot_id J_5)))))))) (Plot.app (Plot.app (Sub.legal_quo J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                      (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))
                                                      (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5)
                                                      (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app
                                                      (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app
                                                      (Sub.legal_quo J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                      (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Sub.legal_proj J_5)
                                                      (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                      (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5)
                                                      (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app
                                                      (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (plot_proof fun (i : NSA.Obj.El ↑J_5) =>
  (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : X ⟶ₕ Y) (U : Obj.Sub X) (V : Obj.Sub Y) (h : image f U ≤ V) => Eq.mpr (_root_.id (congrArg (fun (_a : Obj.Sub X) => U ≤ _a) (ker.eq_1 (comp (Sub.proj V) f)))) (Eq.mpr
  (_root_.id (congrArg (fun (_a : Obj.Sub X) => U ≤ _a) (preimage_comp (Sub.proj V) f ⊥))) (Eq.mpr (_root_.id (congrArg (fun (_a : Obj.Sub Y) => U ≤ preimage f _a) (preimage_bot (Sub.proj V)))) (Eq.mpr (_root_.id (congrArg (fun
  (_a : Obj.Sub Y) => U ≤ preimage f _a) (Sub.proj_ker V))) (image_le.mp h))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i)) (x_5 i))

variable (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub)

@[simp] theorem restrict_apply (x : U.obj.El s) : f.restrict U x = f (U.inc x) := by
  simp [restrict]

@[simp] theorem inc_corestrict (h) (x : X.El s) : V.inc (f.corestrict V h x) = f x := by
  simp [corestrict]

@[simp] theorem inc_subMap (h) (x : U.obj.El s) :
    V.inc (f.subMap U V h x) = f (U.inc x) := by simp [subMap]

@[simp] theorem desc_proj (h) (x : X.El s) : f.desc U h (U.proj x) = f x := by simp [desc]

@[simp] theorem quoMap_proj (h) (x : X.El s) :
    f.quoMap U V h (U.proj x) = V.proj (f x) := by simp [quoMap]

end Hom

namespace Zone

variable {A B : kx.Wire}

@[implicit_reducible] def obj (U : C.Zone A) : C.Obj where
  wire := A
  num := U
  den := ⊥
  le := bot_le

theorem legal_obj : Legal (@obj G kx C) := by unfold obj; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → kx.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                (x_1 : (j : NSA.Obj.El ↑J_1) → C.Zone (x (ieval r j))) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›) (Plot.app (legal_bot J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun
  (i : NSA.Obj.El ↑J_1) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {A : kx.Wire} (U : C.Zone A) => bot_le) (x_1 i))

@[simp] theorem dim_obj (U : C.Zone A) : U.obj.dim = U.dim := by
  change U.dim - (⊥ : C.Zone A).dim = _
  simp

/-- Read out representatives. -/
def val (U : C.Zone A) : U.obj.El s → C.Pin s A :=
  Obj.lift (fun p _ => p) fun _ _ _ _ h => sub_eq_zero.mp (mem_bot.mp h)

@[simp] theorem val_view (U : C.Zone A) (p : C.Pin s A) (h : p ∈ₕ U.obj.num) :
    U.val (U.obj.view p h) = p := rfl

theorem legal_val : Legal (@val G kx C s) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → kx.Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → C.Zone (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Obj.El (obj (x_1 i)) s), Plot x_2 → Plot fun i => val (x_1 i) (x_2 i) from fun I =>
    plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j))
    (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I A hA U hU x hx => (?_ : Plot fun i => val (U i) (x i))
  obtain ⟨p,hp,k,rfl⟩ := Obj.plot_el hx
  simpa only [val_view]

variable (U : C.Zone A)

@[simp] theorem val_mem (x : U.obj.El s) : U.val x ∈ₕ U := by
  induction x using El.ind; simpa

@[simp] theorem view_val (x : U.obj.El s) :
    U.obj.view (U.val x) (U.val_mem x) = x := by induction x using El.ind; rfl

@[simp] theorem val_zero : U.val (0 : U.obj.El s) = 0 := rfl
@[simp] theorem val_add (x y : U.obj.El s) :
    U.val (x+y) = U.val x + U.val y := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem val_neg (x : U.obj.El s) : U.val (-x) = -U.val x := by
  induction x using El.ind; rfl

@[simp] theorem val_sub (x y : U.obj.El s) :
    U.val (x-y) = U.val x - U.val y := by simp [sub_eq_add_neg]

@[simp] theorem val_inj {x y : U.obj.El s} : U.val x = U.val y ↔ x = y := by
  induction x using El.ind
  induction y using El.ind
  rw [val_view,val_view]
  simp [obj,sub_eq_zero]

theorem desc_map (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V) :
    Descends U.obj V.obj f :=
  ⟨h, by simp [obj]⟩

def map (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V) : U.obj ⟶ₕ V.obj :=
  (desc_map U V f h).hom

theorem legal_map : Legal (@map G kx C) := by unfold map; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_5) (Plot.app (Plot.app (legal_obj J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app
                                                (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                (plot_id J_5))))))) (Plot.app (Plot.app (legal_obj J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (plot_proof fun i => desc_map (x_2 (ieval r_2
  (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i)) (x_5 i))

@[simp] theorem val_map (V : C.Zone B) (f : kx.Arr A B) (h) (x : U.obj.El s) :
    V.val (U.map V f h x) = C.act f (U.val x) := by
  induction x using El.ind
  simp [map]

end Zone
end OAI.NumberTheory.RankCircuits.HX
