-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Hom

/-!
# Images and kernels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

namespace Hom

def image (f : X ⟶ₕ Y) (U : X.Sub) : Y.Sub := f.graph.relImage U
def preimage (f : X ⟶ₕ Y) (V : Y.Sub) : X.Sub := f.graph.relPreimage V
def ker (f : X ⟶ₕ Y) : X.Sub := f.preimage ⊥
def range (f : X ⟶ₕ Y) : Y.Sub := f.image ⊤
def rank (f : X ⟶ₕ Y) : G.R := f.range.dim

theorem legal_image : Legal (@image G kx C) := by unfold image; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                    (Sub.legal_relImage J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                    (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app
                                                    (legal_graph J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                    (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
                                                    (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›
theorem legal_preimage : Legal (@preimage G kx C) := by unfold preimage; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                          (Sub.legal_relPreimage J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                          (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app
                                                          (legal_graph J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                          (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                          (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›
theorem legal_ker : Legal (@ker G kx C) := by unfold ker; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_preimage J_2) (Plot.app
                                                (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (Plot.app (Sub.legal_bot J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
theorem legal_range : Legal (@range G kx C) := by unfold range; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_2) (Plot.app
                                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                    (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (Plot.app (Sub.legal_top J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))))
theorem legal_rank : Legal (@rank G kx C) := by unfold rank; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Sub.legal_dim J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                                  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Plot.app (legal_range J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)

variable {f : X ⟶ₕ Y} {U U' : X.Sub} {V V' : Y.Sub} {x : X.El s} {y : Y.El s}

theorem mem_image : y ∈ₕ f.image U ↔ ∃ x, x ∈ₕ U ∧ f x = y := by
  simp [image,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

@[simp] theorem mem_preimage : x ∈ₕ f.preimage V ↔ f x ∈ₕ V := by
  simp [preimage,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

@[simp] theorem mem_ker : x ∈ₕ f.ker ↔ f x = 0 := by simp [ker]

theorem mem_range : y ∈ₕ f.range ↔ ∃ x, f x = y := by simp [range,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem mem_image_of_mem (f : X ⟶ₕ Y) (hx : x ∈ₕ U) : f x ∈ₕ f.image U :=
  mem_image.mpr ⟨x,hx,rfl⟩

@[simp] theorem apply_mem_range (f : X ⟶ₕ Y) (x : X.El s) : f x ∈ₕ f.range :=
  mem_range.mpr ⟨x,rfl⟩

theorem image_leAt : f.image U ⊆[s] V ↔ U ⊆[s] f.preimage V := by
  simp [Sub.leAt_iff, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem image_le : f.image U ≤ V ↔ U ≤ f.preimage V := by
  rw [← leAt_top, image_leAt,leAt_top]

theorem image_le_iff :
    f.image U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, x ∈ₕ U → f x ∈ₕ V := by
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom, Sub.le_iff]

theorem map_mem (h : f.image U ≤ V) (hx : x ∈ₕ U) : f x ∈ₕ V :=
  h (f.mem_image_of_mem hx)

variable (f)

theorem gc : GaloisConnection f.image f.preimage := fun _ _ => image_le

theorem image_mono (h : U ≤ U') : f.image U ≤ f.image U' := f.gc.monotone_l h
theorem preimage_mono (h : V ≤ V') : f.preimage V ≤ f.preimage V' := f.gc.monotone_u h

@[simp] theorem image_bot : f.image ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem preimage_top : f.preimage ⊤ = ⊤ := f.gc.u_top
@[simp] theorem image_top : f.image ⊤ = f.range := rfl
@[simp] theorem preimage_bot : f.preimage ⊥ = f.ker := rfl

theorem image_sup (U U' : X.Sub) :
    f.image (U ⊔ U') = f.image U ⊔ f.image U' := f.gc.l_sup

theorem preimage_inf (V V' : Y.Sub) :
    f.preimage (V ⊓ V') = f.preimage V ⊓ f.preimage V' := f.gc.u_inf

theorem image_inf_preimage (U : X.Sub) (V : Y.Sub) :
    f.image (U ⊓ f.preimage V) = f.image U ⊓ V := by
  ext
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  constructor
  · rintro ⟨x,⟨h,k⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,k⟩
  · rintro ⟨⟨x,h,rfl⟩,k⟩
    exact ⟨x,⟨h,k⟩,rfl⟩

theorem preimage_sup_image (V : Y.Sub) (U : X.Sub) :
    f.preimage (V ⊔ f.image U) = f.preimage V ⊔ U := by
  ext x
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  constructor
  · rintro ⟨y,h,z,k,e⟩
    refine ⟨x-z, ?_, z,k,sub_add_cancel ..⟩
    rwa [apply_sub, ← e, add_sub_cancel_right]
  · rintro ⟨x₁,h,x₂,k,rfl⟩
    exact ⟨_,h,x₂,k,by simp⟩

theorem image_preimage (V : Y.Sub) : f.image (f.preimage V) = f.range ⊓ V := by
  simpa using f.image_inf_preimage ⊤ V

theorem preimage_image (U : X.Sub) : f.preimage (f.image U) = f.ker ⊔ U := by
  simpa using f.preimage_sup_image ⊥ U

theorem ker_le_preimage (V : Y.Sub) : f.ker ≤ f.preimage V :=
  f.preimage_mono bot_le

theorem image_le_range (U : X.Sub) : f.image U ≤ f.range := f.image_mono le_top

theorem image_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (U : X.Sub) :
    (g.comp f).image U = g.image (f.image U) := by
  ext
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem preimage_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (W : Z.Sub) :
    (g.comp f).preimage W = f.preimage (g.preimage W) := by ext; simp

/-- Rank-nullity on every subspace. -/
theorem dim_inf_ker_add_image (U : X.Sub) :
    (U ⊓ f.ker).dim + (f.image U).dim = U.dim := by
  let R := f.graph ⊓ U.prod ⊤
  have d : R.dom = U := by ext; simp [R,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  have v : R.vert = ⊥ := by ext; simp [R,eq_comm]
  have k : R.ker = U ⊓ f.ker := by ext; simp [R,and_comm]
  change _ + R.range.dim = _
  rw [← k,R.dim_ker_add_range,← R.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add]

theorem dim_ker_add_range :
    f.ker.dim + f.range.dim = X.dim := by
  simpa using f.dim_inf_ker_add_image ⊤

theorem dim_image_le (U : X.Sub) : (f.image U).dim ≤ U.dim :=
  (le_add_of_nonneg_left (Sub.dim_nonneg _)).trans_eq (f.dim_inf_ker_add_image U)

/-- The quantitative image/preimage adjunction. -/
theorem leak_image (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = U.leak (f.preimage V) := by
  have h := f.dim_inf_ker_add_image (U ⊓ f.preimage V)
  rw [inf_assoc,inf_eq_right.mpr (f.ker_le_preimage V),image_inf_preimage] at h
  unfold Sub.leak
  linarith [f.dim_inf_ker_add_image U]

theorem dim_graph : f.graph.dim = X.dim := by
  have d : f.graph.dom = ⊤ := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  have v : f.graph.vert = ⊥ := by ext; simp [eq_comm]
  rw [← Sub.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add,Sub.dim_top]

theorem rank_le_left : f.rank ≤ X.dim := f.dim_image_le _
theorem rank_le_right : f.rank ≤ Y.dim := Sub.dim_le _
theorem rank_nonneg : 0 ≤ f.rank := Sub.dim_nonneg _

end Hom

namespace Descends
variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

theorem push_eq_image (U : X.Sub) : h.push U = h.hom.image U := by
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,hom_apply]

theorem pull_eq_preimage (V : Y.Sub) : h.pull V = h.hom.preimage V := by
  ext; simp [hom_apply]

theorem zone_image (U : X.Sub) :
    (h.hom.image U).zone = U.zone.image f ⊔ Y.den := by rw [← push_eq_image]; rfl

theorem zone_preimage (V : Y.Sub) :
    (h.hom.preimage V).zone = X.num.whereIn f V.zone := by rw [← pull_eq_preimage]; rfl

end Descends

namespace Hom

variable {I : NSA.Obj} [Testable I] {X Y : I → C.Obj}

theorem lift_image (f : ∀ i, X i ⟶ₕ Y i) (U : ∀ i, (X i).Sub)
    (y : ∀ i, (Y i).El s) (h : ∀ i, y i ∈ₕ (f i).image (U i))
    (hX : Legal X) (hY : Legal Y)
    (hf : Legal f) (hU : Legal U) (hy : Legal y) :
    ∃ x : ∀ i, (X i).El s, Legal x ∧ ∀ i, x i ∈ₕ U i ∧ f i (x i) = y i := by
  have t := Sub.lift_dom (hX := by exact fun I => hY I) (hY := by exact fun I => hX I) (hR := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_inv J) (Plot.app (hX J) ‹Plot x›)) (Plot.app (hY J) ‹Plot x›))
                                                                                                   (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hX J) ‹Plot x›)) (Plot.app
    (hY J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_prod J) (Plot.app (hX J) ‹Plot x›)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (hU J) ‹Plot x›)) (Plot.app (Sub.legal_top J) (Plot.app (hY J) ‹Plot x›)))) (Plot.app
    (Plot.app (Plot.app (legal_graph J) (Plot.app (hX J) ‹Plot x›)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)))) (hx := by exact fun I => hy I) (fun i => ((U i).prod ⊤ ⊓ (f i).graph).inv) y
    (by simpa [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom] using h)
  simpa using t

theorem lift_range (f : ∀ i, X i ⟶ₕ Y i) (y : ∀ i, (Y i).El s)
    (h : ∀ i, y i ∈ₕ (f i).range)
    (hX : Legal X) (hY : Legal Y)
    (hf : Legal f) (hy : Legal y) :
    ∃ x : ∀ i, (X i).El s, Legal x ∧ ∀ i, f i (x i) = y i := by
  simpa using lift_image (hX := by exact fun I => hX I) (hY := by exact fun I => hY I) (hf := by exact fun I => hf I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hX J) ‹Plot x›))
    (hy := by exact fun I => hy I) f (fun _ => ⊤) y h

end Hom
end OAI.NumberTheory.RankCircuits.HX
