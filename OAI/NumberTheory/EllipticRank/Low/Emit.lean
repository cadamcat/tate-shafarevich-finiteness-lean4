-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

def emit (p) (V : b.J → (b.lane a p).Sub) (hV : Legal V) : Film b.hot a :=
  ⟨fun k => (b.flash a p (b.label k)).image (V (isnd k)),by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (lane b a p) J)) (Plot.app (Plot.app (legal_lane b J)
                                                              (legal_auto a J)) (Plot.app (legal_label b J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (legal_flash b J) (legal_auto a J)) (legal_auto p J)) (Plot.app
                                                              (legal_label b J) ‹Plot x›))) (Plot.app (hV J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Booth.I b)) (Booth.J b)) J) ‹Plot x›)))⟩

theorem plot_emit {P : Probe} {A : P → b.W} {p : P → b.P}
    {V : ∀ i, b.J → (b.lane (A i) (p i)).Sub}
    {h : ∀ i, Legal (V i)} (hA : Plot A) (hp : Plot p) (hV : Plot V) :
    Plot (fun i => b.emit (p i) (V i) (h i)) := by
  change Plot (fun i k => (b.flash (A i) (p i) (b.label k)).image (V i (isnd k)))
  exact plot_fun fun J r x a =>
          Plot.app
            (Plot.app
              (Plot.app
                (Plot.app (Hom.legal_image J)
                  (Plot.app
                    (Plot.app (legal_lane b J)
                      (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r J) (plot_id J))))
                    (Plot.app (Plot.asLegal hp J) (Plot.app (legal_ieval_const r J) (plot_id J)))))
                (Plot.app
                  (Plot.app (legal_lane b J)
                    (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r J) (plot_id J))))
                  (Plot.app (legal_label b J) ‹Plot x›)))
              (Plot.app
                (Plot.app
                  (Plot.app (legal_flash b J)
                    (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r J) (plot_id J))))
                  (Plot.app (Plot.asLegal hp J) (Plot.app (legal_ieval_const r J) (plot_id J))))
                (Plot.app (legal_label b J) ‹Plot x›)))
            (Plot.app (Plot.app (Plot.asLegal hV J) (Plot.app (legal_ieval_const r J) (plot_id J)))
              (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                  (legal_auto
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                        Transfer.Prog.empty (I b))
                      (Booth.J b))
                    J)
                  ‹Plot x›)))

variable {p : b.P} {V : b.J → (b.lane a p).Sub}

open Classical

theorem zone_flash (U : (b.lane a p).Sub) (l) :
    ((b.flash a p l).image U).zone =
      if p = l then U.zone else (b.lane a l).den := by
  split
  · subst l; rw [flash_self]
    have e : (Hom.id _).image U = U := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
    rw [e]
  · rw [flash,dif_neg ‹_›]
    have e : (0 : _ ⟶ₕ b.lane a l).image U = ⊥ := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,eq_comm]
    rw [e]; rfl

theorem frame_emit (hV : Legal V) (k) :
    (b.emit p V hV).frame k =
      if p = b.label k then (V (isnd k)).zone else (b.hot.room a k).den :=
  b.zone_flash ..

attribute [local instance] topSmall

theorem montage_emit (hV : Legal V) :
    (b.emit p V hV).montage = (b.pad a p).image (Sub.pi V) := by
  symm
  refine Sub.eq_of_le_of_dim_ge ?_ ?_
  · rw [Sub.le_iff]
    intro x w; obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp w
    rw [Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (lane b a p) J) (hU := by exact fun I => hV I)] at hx
    rw [Film.mem_montage]
    intro k; rw [get_pad]
    exact Hom.mem_image.mpr ⟨_,hx _,rfl⟩
  rw [(b.mono_pad ..).dim_image, Film.montage,
    Sub.dim_pi (hA := by exact fun I => Plot.app (Hall.legal_room (hot b) I) (legal_auto a I)) (hU := by exact fun I => Plot.app (Plot.app (Film.legal_still_fn I) (legal_auto a I)) (legal_auto (emit b p V hV) I))
      (b.emit p V hV).still, Scale.sum_prod (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (Plot.app (Hall.legal_room (hot b) J) (legal_auto a J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app
      (Film.legal_still_fn J) (legal_auto a J)) (legal_auto (emit b p V hV) J)) ‹Plot x›))]
  let d := (Sub.pi V).dim
  have cell (k) : ((b.emit p V hV).still k).dim =
      if p = b.label k then (V (isnd k)).dim else 0 := by
    change ((b.emit p V hV).frame k).dim - ((b.lane a (b.label k)).den).dim = _
    rw [frame_emit]
    split
    · rename_i e; rw [← e]; rfl
    · exact sub_self _
  simp_rw [cell]
  have rows (i : b.I) :
      Scale.sum (fun j : b.J => if p = b.label (ipair i j) then
        (V (isnd (ipair i j))).dim else 0) =
          if p = ival i then d else 0 := by
    by_cases h : p = ival i
    · simp only [label,ifst_ipair,isnd_ipair,if_pos h]
      exact (Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto (lane b a p) J) (hU := by exact fun I => hV I) V).symm
    · simp only [label,ifst_ipair,if_neg h,Scale.sum_const,mul_zero]
  simp_rw [rows]
  by_cases k : ∃ i : b.I, p = ival i
  · obtain ⟨i,h⟩ := k
    have e (j : b.I) : p = ival j ↔ i = j := by rw [h]; exact ⟨ival_inj,by rintro rfl; rfl⟩
    simp only [e]
    exact le_of_eq (Scale.sum_spike i d)
  · simp only [if_neg (fun h => k ⟨_,h⟩),Scale.sum_const,mul_zero]
    exact Sub.dim_nonneg _

end Booth
