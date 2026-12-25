-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

open HX Obj NSA

namespace Crochet

variable {G : Scale} {k : Sig G} {C : HX G k} {A B : k.Wire}

/-- A quotient zone for relaying a wire. -/
@[implicit_reducible] def via (Y T : C.Zone B) : C.Obj := ⟨_,Y ⊔ T,T,le_sup_right⟩

lemma legal_via : Legal (@via G k C) := by unfold via; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → k.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                             (x_1 : (j : NSA.Obj.El ↑J_1) → C.Zone (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → C.Zone (x (ieval r
                                             (ieval r_1 j)))) (a : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                             (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                             (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) ‹Plot x_2›) (plot_proof fun
  (i : NSA.Obj.El ↑J_2) => (fun {G : Scale} {k : Sig G} {C : HX G k} {B : k.Wire} (Y T : C.Zone B) => le_sup_right) (x_1 (ieval r_1 i)) (x_2 i))

lemma enter (Y T : C.Zone B) : Descends Y.obj (via Y T) (Knobs.id _) :=
  ⟨Zone.image_le_iff.mpr (fun _ h => by rw [act_id]; exact (show Y ≤ (via Y T).num from le_sup_left) h),
    by simp [Zone.obj]⟩

lemma approach {X : C.Zone A} {Y T : C.Zone B} {f : k.Arr A B} (h : X.image f ≤ Y ⊔ T) :
    Descends X.obj (via Y T) f := ⟨h, by simp [Zone.obj]⟩

/-- Can identify Y with (Y ⊔ T)/T when Y,T disjoint. -/
lemma access {Y T : C.Zone B} (e : Y ⊓ T = ⊥) : (enter Y T).hom.Bijective := by
  apply Hom.Injective.bijective
  · rw [Hom.injective_iff]
    intro x
    induction x using El.ind
    rename_i p h
    rw [Descends.hom_view,Obj.view_eq_zero, Obj.view_eq_zero,act_id]
    intro t
    exact (show Y ⊓ T ≤ Y.obj.den from e.le) (Zone.mem_inf.mpr ⟨h,t⟩)
  · rw [Zone.dim_obj]
    change (Y ⊔ T).dim - T.dim ≤ Y.dim
    have d := Y.dim_inf_add_sup T
    rw [e,Zone.dim_bot] at d
    linarith

/-- Restrict a wire and trim along `T`. -/
def baste (X : C.Zone A) (Y T : C.Zone B) (f : k.Arr A B)
    (e : Y ⊓ T = ⊥) (h : X.image f ≤ Y ⊔ T) :
    X.obj ⟶ₕ Y.obj :=
  ((enter Y T).hom.inv (access e)).comp (approach h).hom

lemma legal_baste : Legal (@baste G k C) := by unfold baste; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_7) (Plot.app (Plot.app (Zone.legal_obj J_7)
                                                 (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7)
                                                 (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app
                                                 (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                 (plot_id J_7))))))))) (Plot.app (Plot.app (Plot.app (legal_via J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7)
                                                 (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                 (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                 (plot_id J_7))))))) (Plot.app (Plot.app (Zone.legal_obj J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                 (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                 (plot_id J_7)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_inv J_7) (Plot.app (Plot.app (Zone.legal_obj J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app
                                                 (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
                                                 (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
                                                 (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.app (Plot.app (legal_via J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app
                                                 (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
                                                 (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
                                                 (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
                                                 (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_7) (Plot.app (Plot.app (Zone.legal_obj J_7)
                                                 (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7)
                                                 (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
                                                 (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.app (Plot.app (legal_via J_7) (Plot.app
                                                 (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
                                                 (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
                                                 (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app
                                                 (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Knobs.Coherent.legal_id J_7) (Plot.app (legal_wire J_7)
                                                 (Plot.app (Plot.app (Zone.legal_obj J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                 (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                 (plot_id J_7)))))))))) (plot_proof fun i => enter (x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))) (x_4 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i => access (x_6
                                                 (ieval r_6 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_7) (Plot.app (Plot.app (Zone.legal_obj J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app
  (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.app (Plot.app (legal_via J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app
  (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app
  (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) (plot_proof fun i => approach (x_7 i)))

/-- Trimming does nothing if image already in Y. -/
lemma baste_eq {X : C.Zone A} {Y T : C.Zone B} {f : k.Arr A B}
    (e : Y ⊓ T = ⊥) (h : X.image f ≤ Y ⊔ T) (l : X.image f ≤ Y) :
    baste X Y T f e h = X.map Y f l := by
  ext x
  apply (access e).1
  simp only [baste,Hom.comp_apply,Hom.apply_inv]
  induction x using El.ind
  simp [Zone.map]
