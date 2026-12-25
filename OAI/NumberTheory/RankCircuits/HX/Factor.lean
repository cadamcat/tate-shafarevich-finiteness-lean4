-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Image

/-!
# Isomorphisms, monos and epis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

namespace Hom

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

def Injective (f : X ⟶ₕ Y) : Prop :=
  ∀ ⦃s⦄ ⦃x x' : X.El s⦄, f x = f x' → x = x'

def Surjective (f : X ⟶ₕ Y) : Prop :=
  ∀ ⦃s⦄ (y : Y.El s), ∃ x, f x = y

def Bijective (f : X ⟶ₕ Y) : Prop := f.Injective ∧ f.Surjective

variable {f : X ⟶ₕ Y}

theorem ker_eq_bot_iff : f.ker = ⊥ ↔ f.Injective := by
  constructor
  · intro h s x x' e
    rw [← sub_eq_zero, ← Sub.mem_bot, ← h]
    simp [e]
  · intro h
    apply le_antisymm _ bot_le
    intro s x hx; rw [Sub.mem_bot]
    exact h (by simpa using hx)

theorem range_eq_top_iff : f.range = ⊤ ↔ f.Surjective := by
  rw [eq_top_iff]
  exact ⟨fun h _ _ => mem_range.mp (h Sub.mem_top),
    fun h _ _ _ => mem_range.mpr (h _)⟩

theorem injective_iff_top :
    f.Injective ↔ ∀ ⦃x x' : X.El ⊤⦄, f x = f x' → x = x' := by
  refine ⟨fun h _ _ => fun e => h e,fun h => ker_eq_bot_iff.mp ?_⟩
  ext
  simp
  exact ⟨fun e => h (by simpa),by rintro rfl; simp⟩

theorem injective_iff :
    f.Injective ↔ ∀ x : X.El ⊤, f x = 0 → x = 0 := by
  rw [← ker_eq_bot_iff]
  rw [← le_bot_iff, Sub.le_iff]
  simp

theorem surjective_iff : f.Surjective ↔ ∀ y : Y.El ⊤, ∃ x, f x = y := by
  rw [← range_eq_top_iff, eq_top_iff, Sub.le_iff]
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem Injective.ker (h : f.Injective) : f.ker = ⊥ := ker_eq_bot_iff.mpr h
theorem Surjective.range (h : f.Surjective) : f.range = ⊤ := range_eq_top_iff.mpr h

theorem Injective.eq_iff (h : f.Injective) {x x' : X.El s} :
    f x = f x' ↔ x = x' := ⟨fun e => h e,by rintro rfl; rfl⟩

theorem Injective.preimage_image (h : f.Injective) (U : X.Sub) :
    f.preimage (f.image U) = U := by rw [Hom.preimage_image,h.ker,bot_sup_eq]

theorem Surjective.image_preimage (h : f.Surjective) (V : Y.Sub) :
    f.image (f.preimage V) = V := by rw [Hom.image_preimage,h.range,top_inf_eq]

theorem Injective.apply_mem_image (h : f.Injective) {U : X.Sub} {x : X.El s} :
    f x ∈ₕ f.image U ↔ x ∈ₕ U := by rw [← mem_preimage,h.preimage_image]

theorem Injective.dim_image (h : f.Injective) (U : X.Sub) :
    (f.image U).dim = U.dim := by simpa [h.ker] using f.dim_inf_ker_add_image U

theorem Injective.rank (h : f.Injective) : f.rank = X.dim := h.dim_image ⊤
theorem Surjective.rank (h : f.Surjective) : f.rank = Y.dim := by simp [Hom.rank,h.range]

theorem injective_iff_dim_le_rank : f.Injective ↔ X.dim ≤ f.rank := by
  refine ⟨fun h => h.rank.ge, fun h => ker_eq_bot_iff.mp (Sub.dim_eq_zero.mp ?_)⟩
  unfold rank at h
  linarith [f.dim_ker_add_range, f.ker.dim_nonneg]

theorem surjective_iff_dim_le_rank : f.Surjective ↔ Y.dim ≤ f.rank :=
  ⟨fun h => h.rank.ge,
    fun h => range_eq_top_iff.mp (Sub.eq_of_le_of_dim_ge le_top h)⟩

theorem Injective.bijective (h : f.Injective) (d : Y.dim ≤ X.dim) : f.Bijective :=
  ⟨h,surjective_iff_dim_le_rank.mpr (by rwa [h.rank])⟩

theorem Surjective.bijective (h : f.Surjective) (d : X.dim ≤ Y.dim) : f.Bijective :=
  ⟨injective_iff_dim_le_rank.mpr (by rwa [h.rank]),h⟩

theorem Bijective.dim_eq (h : f.Bijective) : X.dim = Y.dim := h.1.rank.symm.trans h.2.rank

theorem Injective.comp {g : Y ⟶ₕ Z} (hg : g.Injective) (hf : f.Injective) :
    (g.comp f).Injective := by intro s x y; simp [hg.eq_iff,hf.eq_iff]

theorem Surjective.comp {g : Y ⟶ₕ Z} (hg : g.Surjective) (hf : f.Surjective) :
    (g.comp f).Surjective := by
  intro s z
  obtain ⟨y,rfl⟩ := hg z
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x,by simp⟩

theorem Bijective.comp {g : Y ⟶ₕ Z} (hg : g.Bijective) (hf : f.Bijective) :
    (g.comp f).Bijective := ⟨hg.1.comp hf.1,hg.2.comp hf.2⟩

/-- Lift g through f. -/
def monoLift (f : X ⟶ₕ Y) (g : Z ⟶ₕ Y) (hf : f.Injective)
    (h : g.range ≤ f.range) : Z ⟶ₕ X where
  graph := f.graph.inv.after g.graph
  isGraph := by
    constructor
    · intro z
      simpa [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom] using h
        (g.apply_mem_range z)
    · simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
      exact fun _ _ _ a b => hf (a.trans b.symm)

/-- Descend g along f. -/
def epiDesc (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) (hf : f.Surjective)
    (h : f.ker ≤ g.ker) : Y ⟶ₕ Z where
  graph := g.graph.after f.graph.inv
  isGraph := by
    constructor
    · intro y
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨g x, Sub.mem_after.mpr ⟨x,by simp⟩⟩
    · intro y z z'
      simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
      rintro x e rfl x' e' rfl
      rw [← sub_eq_zero, ← apply_sub, ← mem_ker]
      exact h (by simp [e,e'])

theorem legal_monoLift : Legal (@monoLift G kx C) := by unfold monoLift; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                          plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 =>
                                                          (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_6) (Plot.app (Plot.asLegal a_2 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
                                                             (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app
                                                             (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                             (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_after J_6) (Plot.app (Plot.asLegal a_2 J_6) (Plot.app
                                                             (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :)
                                                             (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
                                                             (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app
                                                             (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                             (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Sub.legal_inv J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app
                                                             (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                             (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
                                                             (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app
                                                             (legal_graph J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
                                                             (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_6)
                                                             (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
                                                             (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6)
                                                             (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_graph J_6) (Plot.app (Plot.asLegal a_2 J_6) (Plot.app
                                                             (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :)
                                                             (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
                                                             (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_4 J_6) (Plot.app (legal_ieval_const r_4 J_6)
                                                             (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) (plot_proof fun i => monoLift._proof_13 (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4
  (ieval r_5 i))) (x_5 (ieval r_5 i)) (x_6 i)) :)
theorem legal_epiDesc : Legal (@epiDesc G kx C) := by unfold epiDesc; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                        plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 =>
                                                        (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_6) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
                                                           (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_6) (Plot.app
                                                           (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :)
                                                           (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_after J_6) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6)
                                                           (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a J_6)
                                                           (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
                                                           (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_6) (Plot.app (legal_ieval_const r_2 J_6)
                                                           (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app
                                                           (legal_graph J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
                                                           (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_6)
                                                           (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                           (plot_id J_6) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_4 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) (Plot.app
                                                           (Plot.app (Plot.app (Sub.legal_inv J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app
                                                           (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) :)
                                                           (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
                                                           (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_graph J_6) (Plot.app (Plot.asLegal a J_6)
                                                           (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
                                                           (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6)
                                                           (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                           (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                           (plot_id J_6) :) :) :) :) :) :) :) :) (plot_proof fun i => epiDesc._proof_1 (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i))
  (x_6 i)) :)

@[simp] theorem monoLift_spec {g : Z ⟶ₕ Y} (hf h) (z : Z.El s) :
    f (f.monoLift g hf h z) = g z := by
  simpa [monoLift,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom] using
    (pair_mem_graph.mpr (rfl : f.monoLift g hf h z = _))

@[simp] theorem epiDesc_spec {g : X ⟶ₕ Z} (hf h) (x : X.El s) :
    f.epiDesc g hf h (f x) = g x := by
  rw [← pair_mem_graph]
  exact Sub.mem_after.mpr ⟨x,by simp⟩

def inv (f : X ⟶ₕ Y) (h : f.Bijective) : Y ⟶ₕ X :=
  f.monoLift (id Y) h.1 (by rw [h.2.range]; exact le_top)

set_option maxHeartbeats 4000000 in
theorem legal_inv : Legal (@inv G kx C) := by unfold inv; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → x (ieval r (ieval r_1 j)) ⟶ₕ x_1 (ieval r_1 j))
                                                (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), Bijective (x_2 (ieval r_2 j))) (a : Plot x_3) => Plot.app (Plot.app (Plot.app
                                                (Plot.app (Plot.app (Plot.app (Plot.app (legal_monoLift J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
                                                (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (legal_id J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                (plot_id J_3)))))) (plot_proof fun (i : NSA.Obj.El ↑J_3) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : X ⟶ₕ Y) (h : Bijective f) => h.left) (x_2 (ieval r_2 i)) (x_3 i)))
                                                (plot_proof fun (i : NSA.Obj.El ↑J_3) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : X ⟶ₕ Y) (h : Bijective f) => Eq.mpr (_root_.id (congrArg (fun (_a : Obj.Sub Y) =>
  range (id Y) ≤ _a) (Surjective.range h.right))) le_top) (x_2 (ieval r_2 i)) (x_3 i))

@[simp] theorem apply_inv (h : f.Bijective) (y : Y.El s) :
    f (f.inv h y) = y := by simp [inv]

@[simp] theorem inv_apply (h : f.Bijective) (x : X.El s) :
    f.inv h (f x) = x := h.1 (by simp)

theorem bijective_of_inverse (g : Y ⟶ₕ X)
    (l : ∀ x : X.El ⊤, g (f x) = x)
    (r : ∀ y : Y.El ⊤, f (g y) = y) : f.Bijective := by
  constructor
  · rw [injective_iff_top]
    intro x x' h; rw [← l x,← l x',h]
  · exact surjective_iff.mpr (fun y => ⟨_, r y⟩)

@[simp] theorem inv_bijective (h : f.Bijective) : (f.inv h).Bijective :=
  bijective_of_inverse f (by simp) (by simp)

end Hom
end OAI.NumberTheory.RankCircuits.HX
