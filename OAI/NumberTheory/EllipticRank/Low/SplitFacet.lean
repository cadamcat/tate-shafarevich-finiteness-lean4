-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Polish

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj

section
variable {G : Scale} {K : Sig G} {C : HX G K} {X Y : C.Obj}

def subIso (F : X ≃ₕ Y) (U : X.Sub) : U.obj ≃ₕ (F.image U).obj where
  hom := F.hom.subMap _ _ le_rfl
  bijective := by
    constructor
    · intro s x y h
      apply U.inc_injective
      apply F.injective
      simpa using congrArg (fun z => (F.image U).inc z) h
    · intro s y
      obtain ⟨x,hx,e⟩ := Hom.mem_image.mp ((F.image U).inc_mem y)
      obtain ⟨x,rfl⟩ := Sub.exists_inc hx
      exact ⟨x,(F.image U).inc_injective (by simpa)⟩

theorem legal_subIso : Legal (@subIso G K C) := by unfold subIso; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                              (Plot.app (Plot.app (Plot.app (Plot.app (Iso.legal_mk J_3) (Plot.app (Plot.app (Sub.legal_obj J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                                (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) a_3 :) :) (Plot.app (Plot.app (Sub.legal_obj J_3) (Plot.app
                                                                (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app
                                                                (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app
                                                                (Plot.app (Plot.app (Iso.legal_hom J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) a_3 :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app
                                                                (Plot.app (Plot.app (Hom.legal_subMap J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                (plot_id J_3) :) :) :) :) (Plot.app (Plot.app (Plot.app (Iso.legal_hom J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                                (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) a_3 :) (Plot.app
                                                                (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                (plot_id J_3) :) :) :) :) (Plot.app (Plot.app (Plot.app (Iso.legal_hom J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                                (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                                 (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) a_3 :) :) (plot_proof fun i => subIso._proof_2 (x_2 (ieval r_2 i)) (x_3 i)) :) :) (plot_proof fun i => subIso._proof_1 (x_2 (ieval r_2 i)) (x_3 i)) :)

def quotientIso (F : X ⟶ₕ Y) (k : F.Surjective) : F.ker.quo ≃ₕ Y where
  hom := F.desc _ le_rfl
  bijective := by
    constructor
    · intro s x y h
      obtain ⟨x,rfl⟩ := F.ker.proj_surjective x
      obtain ⟨y,rfl⟩ := F.ker.proj_surjective y
      simpa [Sub.proj_eq,sub_eq_zero]
        using h
    · intro s y
      obtain ⟨x,rfl⟩ := k y
      exact ⟨_,Hom.desc_proj ..⟩

theorem legal_quotientIso : Legal (@quotientIso G K C) := by unfold quotientIso; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                               (Plot.app (Plot.app (Plot.app (Plot.app (Iso.legal_mk J_3) (Plot.app (Plot.app (Sub.legal_quo J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                                  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_3) (Plot.app
                                                                  (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app
                                                                  (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                                  (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                  (plot_id J_3) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_desc J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                                  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                                  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) (Plot.app
                                                                  (Plot.app (Plot.app (Hom.legal_ker J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                  (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                  (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (plot_proof fun i => le_rfl) :) :) (plot_proof
  fun i => ⟨fun ⦃s⦄ ⦃x_4 y⦄ h => Exists.casesOn (Sub.proj_surjective (Hom.ker (x_2 (ieval r_2 i))) x_4) fun x_5 h_1 => Eq.ndrec (motive := fun ⦃x_6⦄ => Hom.apply (Hom.desc (x_2 (ieval r_2 i)) (Hom.ker (x_2
  (ieval r_2 i))) le_rfl) x_6 = Hom.apply (Hom.desc (x_2 (ieval r_2 i)) (Hom.ker (x_2 (ieval r_2 i))) le_rfl) y → x_6 = y) (fun h => Exists.casesOn (Sub.proj_surjective (Hom.ker (x_2 (ieval r_2 i))) y) fun y_1 h_2 => Eq.ndrec
  (motive := fun ⦃y⦄ => Hom.apply (Hom.desc (x_2 (ieval r_2 i)) (Hom.ker (x_2 (ieval r_2 i))) le_rfl) (Hom.apply (Sub.proj (Hom.ker (x_2 (ieval r_2 i)))) x_5) = Hom.apply (Hom.desc (x_2 (ieval r_2 i)) (Hom.ker (x_2
  (ieval r_2 i))) le_rfl) y → Hom.apply (Sub.proj (Hom.ker (x_2 (ieval r_2 i)))) x_5 = y) (fun h => Eq.mpr (id (Eq.trans (propext (Sub.proj_eq (Hom.ker (x_2 (ieval r_2 i))))) (Eq.trans (propext Hom.mem_ker) (Eq.trans (congrFun' (congrArg Eq
  (Hom.apply_sub (x_2 (ieval r_2 i)) x_5 y_1)) 0)
  (propext sub_eq_zero))))) (Eq.mp (congr (congrArg Eq (Hom.desc_proj (x_2 (ieval r_2 i)) (Hom.ker (x_2 (ieval r_2 i))) le_rfl x_5)) (Hom.desc_proj (x_2 (ieval r_2 i)) (Hom.ker (x_2 (ieval r_2 i))) le_rfl y_1)) h)) h_2 h) h_1 h, fun ⦃s⦄ y => Exists.casesOn (x_3 i y) fun x_4 h => h ▸ Exists.intro (Hom.apply (Sub.proj (Hom.ker (x_2 (ieval r_2 i)))) x_4) (Hom.desc_proj (x_2 (ieval r_2 i)) (Hom.ker (x_2 (ieval r_2 i))) le_rfl x_4)⟩) :)

end

namespace Booth.Facet

variable {b : Booth} {p : b.P} {a : b.W} {X Y : b.Q.H.Obj}
  (h : b.Facet p a X) (U : X.Sub)

theorem lit_into :
    h.lit.gate.Matches (h.plate.image U) (h.into U) :=
  h.test.mp (h.match_into U)

abbrev sub : b.Facet p a U.obj :=
  ⟨_,_,h.lit.sub (h.lit_into U),subIso h.plate U⟩

theorem legal_sub : Legal (@sub b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → W b), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Facet b (x i) (x_1 i)
    (x_2 i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Obj.Sub (x_2 i)), Plot x_4 → Plot fun i => sub (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun
    fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) (fun j => x_3 (ieval r_3 j))
    (Plot.reindex ‹Plot x_3› r_3) x_4 ‹Plot x_4›
  refine fun I p hp a ha X hX h hh U hU => (?_ : Plot fun i => sub (h i) (U i))
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (show Plot (fun i => (h i).high.sub ((h i).plate.image (U i))) from by exact Plot.app (Plot.app (Plot.app (Band.legal_sub I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
                                                                                   (legal_high I) hp) ha) hX) hh)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image I) hX) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app
    (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Iso.legal_hom I) hX) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app
    (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate I) hp) ha) hX) hh))) hU))
  · exact (show Plot (fun i => (h i).low.sub ((h i).into (U i))) from by exact Plot.app (Plot.app (Plot.app (Band.legal_sub I) ha) (Plot.app (Plot.app (Plot.app (Plot.app (legal_low I) hp) ha) hX) hh)) (Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_into I) ha) hp) hX) hh) hU))
  · exact (show Plot (fun i => subIso (h i).plate (U i)) from by exact Plot.app (Plot.app (Plot.app (Plot.app (legal_subIso I) hX) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app
                                                                   (Plot.app (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate I) hp) ha) hX) hh)) hU)

theorem gate_sub : (h.sub U).gate = (h.match_into U).obj := by
  have triangle : (h.plate.image U).inc.comp (h.sub U).plate.hom = h.plate.hom.comp U.inc := by
    ext
    rw [Hom.comp_apply,Hom.comp_apply]
    exact Hom.inc_subMap _ _ _ le_rfl _
  have inc : (h.sub U).lit.gate.Maps h.lit.gate
      (h.plate.image U).inc (h.into U).inc := by
    change (h.lit.sub (h.lit_into U)).gate.Maps _ _ _
    rw [h.lit.gate_sub]
    exact (h.lit_into U).inc
  have m : (h.sub U).gate.Maps h.gate U.inc (h.into U).inc := by
    apply Portal.Maps.cancel_mono _ h.maps_plate h.plate.injective
    rw [← triangle,Hom.id_comp, ← Hom.comp_id (h.into U).inc]
    exact inc.comp (h.sub U).maps_plate
  apply Portal.ext; apply AddEquiv.ext; intro z
  exact (h.into U).inc_injective ((m z).symm.trans ((h.match_into U).inc z))

/-- Inherit a chart via a surjection. -/
def via (F : X ⟶ₕ Y) (k : F.Surjective) : b.Facet p a Y :=
  let f := F.comp h.plate.symm.hom
  let m := h.lit.match_unpack f.ker _ (b.hit_melt (h.lit.has f.ker))
  ⟨_,_,h.lit.quo m,(quotientIso f (k.comp h.plate.symm.surjective)).symm⟩

theorem legal_via : Legal (@via b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → W b), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_2 → ∀ (x_3 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Facet b
    (x i) (x_1 i) (x_2 i)), Plot x_4 → ∀ (x_5 : (i : NSA.Obj.El ↑I) → x_2 i ⟶ₕ x_3 i), Plot x_5 → ∀ (x_6 : ∀ (i : NSA.Obj.El ↑I), Hom.Surjective (x_5 i)), Plot x_6 → Plot fun i => via (x_4 i) (x_5 i) (x_6 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => h J_6 (fun j => x (ieval r (ieval r_1
    (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) r_5) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4
    (ieval r_5 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) r_5) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) r_5) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4) r_5) (fun j => x_4 (ieval r_4 (ieval r_5 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_4› r_4) r_5) (fun j => x_5 (ieval r_5 j)) (Plot.reindex ‹Plot x_5› r_5) x_6 ‹Plot x_6›
  refine fun I p hp a ha X hX Y hY h hh F hF k hk => (?_ : Plot fun i => via (h i) (F i) (k i))
  let f i := (F i).comp (h i).plate.symm.hom
  refine ⟨⟨?_,?_⟩,?_⟩
  · change Plot (fun i => (h i).high.quo (f i).ker)
    exact Plot.app
            (Plot.app (Plot.app (Band.legal_quo I) (Plot.app (Cable.legal_core I) ha))
              (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))
            (Plot.app
              (Plot.app
                (Plot.app (Hom.legal_ker I)
                  (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha))
                    (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                hY)
              (Plot.app
                (Plot.app
                  (Plot.app
                    (Plot.app
                      (Plot.app (Hom.legal_comp I)
                        (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha))
                          (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                      hX)
                    hY)
                  hF)
                (Plot.app
                  (Plot.app
                    (Plot.app (Iso.legal_hom I)
                      (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha))
                        (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                    hX)
                  (Plot.app
                    (Plot.app (Plot.app (Iso.legal_symm I) hX)
                      (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha))
                        (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                    (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate I) hp) ha) hX) hh)))))
  · refine ⟨?_,?_⟩
    · exact (show Plot (fun i => (h i).low.n) from by exact Plot.app (Plot.app (Band.legal_n I) ha) (Plot.app (Plot.app (Plot.app (Plot.app (legal_low I) hp) ha) hX) hh))
    · exact (show Plot (fun i => b.melt (a := a i) (p i) (f i).ker.zone) from by exact Plot.app (Plot.app (Plot.app (legal_melt b I) ha) hp) (Plot.app (Plot.app (Sub.legal_zone I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app
      (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app
      (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) hY) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app
      (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) hX) hY) hF) (Plot.app (Plot.app (Plot.app (Iso.legal_hom I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
      (legal_high I) hp) ha) hX) hh))) hX) (Plot.app (Plot.app (Plot.app (Iso.legal_symm I) hX) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
      (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate I) hp) ha) hX) hh)))))))
  · exact (show Plot (fun i => (quotientIso (f i) ((k i).comp (h i).plate.symm.surjective)).symm)
      from by exact Plot.app (Plot.app (Plot.app (Iso.legal_symm I) (Plot.app (Plot.app (Sub.legal_quo I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
                (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
                (legal_high I) hp) ha) hX) hh))) hY) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
                (legal_high I) hp) ha) hX) hh))) hX) hY) hF) (Plot.app (Plot.app (Plot.app (Iso.legal_hom I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
                (legal_high I) hp) ha) hX) hh))) hX) (Plot.app (Plot.app (Plot.app (Iso.legal_symm I) hX) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app
                (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate I) hp) ha) hX) hh))))))) hY) (Plot.app (Plot.app (Plot.app (Plot.app (legal_quotientIso I) (Plot.app (Plot.app (Band.legal_obj I)
        (Plot.app (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) hY) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app
        (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) hX) hY) hF) (Plot.app (Plot.app (Plot.app (Iso.legal_hom I) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app
        (Cable.legal_core I) ha)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) hX) (Plot.app (Plot.app (Plot.app (Iso.legal_symm I) hX) (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (Cable.legal_core I) ha))
        (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate I) hp) ha) hX) hh))))) (plot_proof fun i => Hom.Surjective.comp (k i) (Iso.surjective (Iso.symm
        (h i).plate)))))

end Booth.Facet
