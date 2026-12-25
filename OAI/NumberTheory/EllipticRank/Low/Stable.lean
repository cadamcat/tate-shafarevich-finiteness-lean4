-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Gyrate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

variable {p : b.P} {X : Band b.Q.H (core a)} {Y : Band b.Q.H (core c)}
  {x : Band b.H a} {y : Band b.H c}
variable (i : (b.ruby p).Lit X x) (j : (b.ruby p).Lit Y y)

private theorem via_graph {G : Scale} {K : Sig G} {C : HX G K} {X : C.Obj}
    (F : X ⟶ₕ X) (U : X.Sub) :
    F.image U ≤ U ↔
      (F.graph.zone ⊓ U.zone.prod X.num).image (Knobs.snd ..) ≤ U.zone := by
  have eq : F.image U = (Hom.snd X X).image (F.graph ⊓ U.prod ⊤) := by
    ext
    simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,El.exists_pair]
    aesop
  rw [eq,← Sub.zone_le]
  change ((Descends.snd X X).hom.image _).zone ≤ U.zone ↔ _
  rw [Descends.zone_image,sup_le_iff,and_iff_left U.lo]
  rfl

open Classical

theorem stable {F : X.obj ⟶ₕ X.obj} {f : x.obj ⟶ₕ x.obj} (e : i.gate.Maps i.gate F f)
    (h : ∀ U, F.image U ≤ U) (w : x.obj.Sub) : f.image w ≤ w := by
  have g := e.graph
  rw [i.gate_prod] at g
  replace g := (i.prod i).test.mp g
  have bottom : Screens (b.glint p X.d) x.d := i.d.screens
  have top : Screens (b.glint p X.n) x.n := i.n.screens
  obtain ⟨W,r,k⟩ := bottom.between top
    (fun j => by
      rw [b.frame_glint i.d.has,b.frame_glint i.n.has]
      split; exact X.le; exact le_rfl) w.lo w.hi
  rw [via_graph]
  have gh : Screens (b.glint (a := Knobs.prod a a) p F.graph.zone) f.graph.zone := g.screens
  apply ((gh.inf (r.prod top)).image (Knobs.snd a a)).le r
  intro j
  rw [Film.frame_image,sup_le_iff,and_iff_left (W.lo j),
    Film.frame_inf,Film.frame_prod,b.frame_glint g.has,b.frame_glint i.n.has]
  split
  · have s := k j
    rw [b.frame_glint i.d.has,b.frame_glint i.n.has,if_pos ‹_›,if_pos ‹_›] at s
    exact (via_graph F ⟨_,s.1,s.2⟩).mp (h _)
  · apply le_trans _ (W.lo j)
    exact (Zone.image_mono _ inf_le_left).trans (b.descLane (Knobs.snd a a) _).den_image

end Booth
