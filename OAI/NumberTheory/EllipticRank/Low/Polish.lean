-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Facet
public import OAI.NumberTheory.EllipticRank.Low.Shards

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

namespace Facet
variable {b} {p : b.P} {X Y : b.Q.H.Obj}
  (h : b.Facet p a X) (k : b.Facet p c Y)

def into (U : X.Sub) : h.obj.Sub :=
  h.lit.unpack (h.plate.image U) _ (b.hit_melt (h.lit.has _))

theorem match_into (U : X.Sub) : h.gate.Matches U (h.into U) :=
  h.test.mpr (h.lit.match_unpack _ _ (b.hit_melt (h.lit.has _)))

theorem legal_into : Legal (@into b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → W b), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Facet b (x_1 i) (x i)
    (x_2 i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Obj.Sub (x_2 i)), Plot x_4 → Plot fun i => into (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun
    fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) (fun j => x_3 (ieval r_3 j))
    (Plot.reindex ‹Plot x_3› r_3) x_4 ‹Plot x_4›
  refine fun I a ha p hp X hX h hh U hU => (?_ : Plot fun i => into (h i) (U i))
  change Plot (fun i => b.melt (a := a i) (p i) ((h i).plate.image (U i)).zone)
  exact Plot.app (Plot.app (Plot.app (legal_melt b I) ha) hp)
          (Plot.app
            (Plot.app (Sub.legal_zone I)
              (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (legal_core I) ha))
                (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (Hom.legal_image I) hX)
                  (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (legal_core I) ha))
                    (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                (Plot.app
                  (Plot.app (Plot.app (Iso.legal_hom I) hX)
                    (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (legal_core I) ha))
                      (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                  (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate I) hp) ha) hX) hh)))
              hU))

def face (F : X ⟶ₕ Y) : h.high.obj ⟶ₕ k.high.obj :=
  k.plate.hom.comp (F.comp h.plate.symm.hom)

theorem legal_face : Legal (@face b) := by unfold face; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                             fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_7) (Plot.app (Plot.app (Band.legal_obj J_7)
  (Plot.app (legal_core J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app
  (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x› J_7)
  (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Band.legal_obj J_7) (Plot.app (legal_core J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7)
  (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
  (plot_id J_7)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7)
  (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
  (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app
                                                      (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                        (plot_id J_7)))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.app (Iso.legal_hom J_7) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Band.legal_obj J_7) (Plot.app (legal_core J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_7) (Plot.app (Plot.app (Band.legal_obj J_7) (Plot.app (legal_core J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
  (plot_id J_7))))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) ‹Plot x_7›) (Plot.app (Plot.app (Plot.app (Iso.legal_hom J_7) (Plot.app (Plot.app (Band.legal_obj J_7) (Plot.app (legal_core J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.app (Plot.app (Iso.legal_symm J_7) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.app (Band.legal_obj J_7) (Plot.app (legal_core J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_high J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_plate J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))

def down (F : X ⟶ₕ Y) : h.obj ⟶ₕ k.obj :=
  h.lit.restore k.lit (h.face k F) _ (b.hit_melt ((h.lit.prod k.lit).has _))

theorem maps_down (F : X ⟶ₕ Y) : h.gate.Maps k.gate F (h.down k F) := by
  have g : h.lit.gate.Maps k.lit.gate (h.face k F) (h.down k F) :=
    h.lit.maps_restore k.lit _ _ _
  have eq : k.plate.symm.hom.comp ((h.face k F).comp h.plate.hom) = F := by
    ext; simp [face]
  have r := k.maps_symm.comp (g.comp h.maps_plate)
  rwa [eq,Hom.id_comp,Hom.comp_id] at r

theorem legal_down : Legal (@down b) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → W b), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → W b), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → NSA.Obj.El b.P), Plot x_2 → ∀ (x_3 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_3 → ∀ (x_4 : NSA.Obj.El ↑I → HX.Obj b.Q.H), Plot x_4 → ∀ (x_5 : (i : NSA.Obj.El ↑I) → Facet b
    (x_2 i) (x i) (x_3 i)), Plot x_5 → ∀ (x_6 : (i : NSA.Obj.El ↑I) → Facet b (x_2 i) (x_1 i) (x_4 i)), Plot x_6 → ∀ (x_7 : (i : NSA.Obj.El ↑I) → x_3 i ⟶ₕ x_4 i), Plot x_7 → Plot fun i => down (x_5 i) (x_6 i) (x_7 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => h J_7
    (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) r_5) r_6)
    (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) r_5) r_6) (fun j => x_2
    (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) r_5) r_6) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))
    (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_3› r_3) r_4) r_5) r_6) (fun j => x_4 (ieval r_4 (ieval r_5 (ieval r_6 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_4› r_4) r_5) r_6) (fun j => x_5 (ieval r_5
    (ieval r_6 j))) (Plot.reindex (Plot.reindex ‹Plot x_5› r_5) r_6) (fun j => x_6 (ieval r_6 j)) (Plot.reindex ‹Plot x_6› r_6) x_7 ‹Plot x_7›
  refine fun I a ha c hc p hp X hX Y hY h hh k hk F hF => (?_ : Plot fun i => down (h i) (k i) (F i))
  change Plot (fun i => b.melt (a := Knobs.prod (a i) (c i)) (p i)
    (((h i).face (k i) (F i)).graph.zone))
  exact Plot.app (Plot.app (Plot.app (legal_melt b I) (Plot.app (Plot.app (Cable.legal_prod I) ha) hc)) hp)
          (Plot.app
            (Plot.app (Sub.legal_zone I)
              (Plot.app
                (Plot.app (Obj.legal_prod I)
                  (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (legal_core I) ha))
                    (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (legal_core I) hc))
                  (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) hc) hY) hk))))
            (Plot.app
              (Plot.app
                (Plot.app (Hom.legal_graph I)
                  (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (legal_core I) ha))
                    (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) ha) hX) hh)))
                (Plot.app (Plot.app (Band.legal_obj I) (Plot.app (legal_core I) hc))
                  (Plot.app (Plot.app (Plot.app (Plot.app (legal_high I) hp) hc) hY) hk)))
              (Plot.app
                (Plot.app
                  (Plot.app
                    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_face I) ha) hc) hp) hX) hY) hh)
                  hk)
                hF)))

end Facet
end Booth
