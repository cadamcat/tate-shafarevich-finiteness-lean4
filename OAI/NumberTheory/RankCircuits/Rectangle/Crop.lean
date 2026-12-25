-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {X Y Z : C.Obj} (a b : G.R)

namespace Obj

abbrev crop (X : C.Obj) (a b : G.R) := ((X.rollIm a).obj.rollIm b).quo

theorem legal_crop : Legal (@crop G kx C _) := by unfold crop; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Sub.legal_quo J_2) (Plot.app (Plot.app (Sub.legal_obj J_2)
                                                    (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_rollIm J_2) (Plot.app
                                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                    (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_rollIm J_2) (Plot.app (Plot.app (Sub.legal_obj J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_rollIm J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) ‹Plot x_2›)

abbrev cropProj (X : C.Obj) (a b : G.R) := ((X.rollIm a).obj.rollIm b).proj

theorem Free.crop {a b B m} (h : X.Free B m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b ≤ B) : (X.crop a b).Free b m := by
  exact (Sub.free_obj.mpr (Sub.Free.roll h a)).quo_prefix hb
    (le_max_of_le_left (by rw [max_eq_left ha]; linarith))

end Obj

namespace Hom

theorem carries_rollIm (f : X ⟶ₕ Y) (t) : f.image (X.rollIm t) ≤ Y.rollIm t := by
  rw [image_rollIm]
  apply Obj.Sub.roll_le_rollIm

abbrev onCrop (f : X ⟶ₕ Y) := f.subMap _ _ (f.carries_rollIm a)

/-- Crop a morphism. -/
def crop (f : X ⟶ₕ Y) : X.crop a b ⟶ₕ Y.crop a b :=
  (f.onCrop a).quoMap _ _ ((f.onCrop a).carries_rollIm b)

theorem legal_crop : Legal (@crop G kx C _) := by unfold crop onCrop; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                    (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → Scale.R G) (a : Plot x_2) =>
                                                    plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : NSA.Obj.El ↑J_3 → Scale.R G) (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3))
                                                    (x_4 : (j : NSA.Obj.El ↑J_4) → x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))) ⟶ₕ x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (a : Plot x_4) => Plot.app (Plot.app (Plot.app (Plot.app
                                                    (Plot.app (Plot.app (legal_quoMap J_4) (Plot.app (Plot.app (Obj.Sub.legal_obj J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                    (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app
                                                    (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                    (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app
                                                    (Obj.Sub.legal_obj J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                    (plot_id J_4)))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                    (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))
                                                    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_subMap J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                    (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                    (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) ‹Plot x_4›) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app
                                                    (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                    (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app
                                                    (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                    (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun
                                                    (i : NSA.Obj.El ↑J_4) => carries_rollIm (x_4 i) (x_2 (ieval r_2 (ieval r_3 i)))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.app (Obj.Sub.legal_obj J_4) (Plot.app
                                                    (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                    (plot_id J_4))))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                    (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4)
                                                    (Plot.app (Plot.app (Obj.Sub.legal_obj J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                    (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Obj.legal_rollIm J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                    (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
  (fun {G : Scale} {kx : Sig G} {C : HX G kx} [Rolls C] {X Y : HX.Obj C} (a b : Scale.R G) (f : X ⟶ₕ Y) => carries_rollIm (onCrop a f) b) (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i)) (x_4 i))

theorem crop_proj {s} (f : X ⟶ₕ Y) (x : (X.rollIm a).obj.El s) :
    f.crop a b (X.cropProj a b x) = Y.cropProj a b (f.onCrop a x) := by
  exact quoMap_proj ..

theorem crop_ext {f g : X.crop a b ⟶ₕ Z}
    (h : ∀ x : (X.rollIm a).obj.El ⊤, f (X.cropProj a b x) = g (X.cropProj a b x)) :
    f = g := by
  ext y
  obtain ⟨x,rfl⟩ := ((X.rollIm a).obj.rollIm b).proj_surjective y
  exact h x

theorem crop_comp (f : Y ⟶ₕ Z) (g : X ⟶ₕ Y) :
    (f.comp g).crop a b = (f.crop a b).comp (g.crop a b) := by
  apply crop_ext
  intro x
  rw [comp_apply, crop_proj, crop_proj, crop_proj]
  apply congrArg
  apply (Z.rollIm a).inc_injective
  simp [onCrop]

theorem crop_add (f g : X ⟶ₕ Y) :
    (f+g).crop a b = f.crop a b + g.crop a b := by
  apply crop_ext
  intro x
  rw [add_apply, crop_proj, crop_proj, crop_proj, ← apply_add]
  apply congrArg
  apply (Y.rollIm a).inc_injective
  simp [onCrop]

theorem crop_zero : (0 : X ⟶ₕ Y).crop a b = 0 := by
  simpa using crop_add a b (0 : X ⟶ₕ Y) 0

theorem crop_neg (f : X ⟶ₕ Y) : (-f).crop a b = -(f.crop a b) := by
  rw [eq_neg_iff_add_eq_zero, ← crop_add, neg_add_cancel, crop_zero]

theorem crop_id (X : C.Obj) : (Hom.id X).crop a b = Hom.id _ := by
  apply crop_ext
  intro x
  rw [id_apply, crop_proj]
  apply congrArg
  apply (X.rollIm a).inc_injective
  simp [onCrop]

theorem Injective.quo_prefix {B m n} {f : X ⟶ₕ Y} (hf : f.Injective)
    (hx : X.Free B m) (hy : Y.Free B n) :
    (f.quoMap _ _ (f.carries_rollIm b)).Injective := by
  intro s x y e
  obtain ⟨x,rfl⟩ := (X.rollIm b).proj_surjective x
  obtain ⟨y,rfl⟩ := (X.rollIm b).proj_surjective y
  rw [quoMap_proj, quoMap_proj, Obj.Sub.proj_eq, hy.im, Obj.mem_rollKer,
    ← apply_sub, ← apply_roll] at e
  rw [Obj.Sub.proj_eq, hx.im, Obj.mem_rollKer]
  exact hf (e.trans (apply_zero _).symm)

theorem Injective.crop {B m n} {f : X ⟶ₕ Y} (hf : f.Injective)
    (hx : X.Free B m) (hy : Y.Free B n) :
    (f.crop a b).Injective := by
  refine Injective.quo_prefix _ ?_ (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hx _))
    (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hy _))

  intro s x y e
  apply (X.rollIm a).inc_injective
  apply hf
  simpa only [onCrop, inc_subMap] using congrArg (fun x => (Y.rollIm a).inc x) e

theorem Surjective.crop {f : X ⟶ₕ Y} (hf : f.Surjective) : (f.crop a b).Surjective := by
  intro s y
  obtain ⟨y,rfl⟩ := ((Y.rollIm a).obj.rollIm b).proj_surjective y
  have e : (Y.rollIm a).inc y ∈ₕ f.image (X.rollIm a) := by
    rw [image_rollIm, hf.range]
    exact (Y.rollIm a).inc_mem _
  obtain ⟨x,hx,g⟩ := mem_image.mp e
  refine ⟨X.cropProj a b ((X.rollIm a).inObj x hx), ?_⟩
  rw [crop_proj]
  apply congrArg
  apply (Y.rollIm a).inc_injective
  simpa [onCrop]

end Hom
end OAI.NumberTheory.RankCircuits.HX
