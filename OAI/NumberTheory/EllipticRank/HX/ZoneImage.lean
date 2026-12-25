-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Weight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

variable {A B D H : kx.Wire}

namespace Zone
open Knobs

theorem image_comp (U : C.Zone A) (g : kx.Arr B D) (f : kx.Arr A B) :
    U.image (g.comp f) = (U.image f).image g := by
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

@[simp] theorem image_id (U : C.Zone A) : U.image (Knobs.id _) = U := by
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem image_prod (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A D) (g : kx.Arr B H) :
    (U.prod V).image (f.prod g) = (U.image f).prod (V.image g) := by
  ext z
  simp only [mem_image,mem_prod,act_prod]
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨_,hx,by simp⟩,⟨_,hy,by simp⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨x.pair y, by simp [hx,hy,ex,ey]⟩

end Zone

theorem IsWeight.image_retract {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w))
    (U : C.Zone A) (f : kx.Arr A B) (g : kx.Arr B A)
    (h : g.comp f = Knobs.id _) : w (U.image f) = w U := by
  apply le_antisymm (hw.image_le ..)
  simpa only [←Zone.image_comp,h,Zone.image_id] using hw.image_le (U.image f) g

namespace Zone

variable [G.Small I] {W Z : I → kx.Wire}
  (U : ∀ i, C.Zone (W i)) (f : ∀ i, kx.Arr (W i) (Z i))

theorem ker_block (hW : Legal W) (hZ : Legal Z)
    (hU : Legal U) (hf : Legal f) :
    (pi U).ker (Knobs.block f) = pi (fun i => (U i).ker (f i)) := by
  ext x
  have p4l_1 : Legal W := id fun I => hW I
  have p4l_2 : Legal U := id fun I => hU I
  have p4l_3 : Legal fun i => ker (U i) (f i) := id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_ker J) (Plot.app (hW J) a :) :) (Plot.app (hZ J) a :) :) (Plot.app (hU J) a :) :) (Plot.app (hf J) a :) :)
  simp (disch := assumption)
  constructor
  · rintro ⟨hx,e⟩ i
    have := congrArg (fun p => p.eval i) e
    exact ⟨hx i,by exact Eq.mp (congr (congrArg Eq (Pin.eval_act_block (id fun I => hW I) (id fun I => hZ I) (id fun I => hf I))) (Pin.eval_zero i)) this⟩
  · exact fun h => ⟨fun i => (h i).1, Pin.pi_ext (hW := by exact fun I => hZ I) fun i => by exact Eq.mpr (id (congr (congrArg Eq (Pin.eval_act_block (id fun I => hW I) (id fun I => hZ I) (id fun I => hf I))) (Pin.eval_zero i))) (h i).right⟩

/-- Simultaneous image formula. Easy inclusion plus dimension gives the other,
  avoiding simultaneous choice of preimages. -/
theorem image_block (hW : Legal W) (hZ : Legal Z)
    (hU : Legal U) (hf : Legal f) :
    (pi U).image (Knobs.block f) = pi (fun i => (U i).image (f i)) := by
  apply eq_of_le_of_dim_ge
  · rw [image_le_iff]
    have p4l_1 : Legal W := id fun I => hW I
    have p4l_2 : Legal U := id fun I => hU I
    have p4l_3 : Legal Z := id fun I => hZ I
    have p4l_4 : Legal fun i => image (U i) (f i) := id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (Plot.app (hW J) a :) :) (Plot.app (hZ J) a :) :) (Plot.app (hU J) a :) :) (Plot.app
      (hf J) a :) :)
    have p4l_5 : Legal f := id fun I => hf I
    simp (disch := assumption)
    exact fun x hx i => act_mem_image _ (hx i)
  · apply le_of_eq
    have ht := (pi U).dim_ker_add_image (Knobs.block f)
    rw [ker_block (hW := by exact fun I => hW I) (hZ := by exact fun I => hZ I) (hU := by exact fun I => hU I) (hf := by exact fun I => hf I) U f] at ht
    apply add_left_cancel (a := (pi fun i => (U i).ker (f i)).dim)
    rw [ht]
    refine Eq.mpr
             (id
               (congr
                 (congrArg Eq
                   (congr
                     (congrArg HAdd.hAdd
                       (dim_pi (fun i => ker (U i) (f i)) (id fun I => hW I)
                         (id fun I_1 =>
                           plot_fun fun J r x a =>
                             (Plot.app
                                 (Plot.app
                                     (Plot.app (Plot.app (legal_ker J) (Plot.app (hW J) a :) :)
                                         (Plot.app (hZ J) a :) :)
                                     (Plot.app (hU J) a :) :)
                                 (Plot.app (hf J) a :) :))))
                     (dim_pi (fun i => image (U i) (f i)) (id fun I => hZ I)
                       (id fun I_1 =>
                         plot_fun fun J r x a =>
                           (Plot.app
                               (Plot.app
                                   (Plot.app (Plot.app (legal_image J) (Plot.app (hW J) a :) :)
                                       (Plot.app (hZ J) a :) :)
                                   (Plot.app (hU J) a :) :)
                               (Plot.app (hf J) a :) :)))))
                 (dim_pi U (id fun I => hW I) (id fun I => hU I))))
             (?_ :
               ((Scale.sum fun i => dim (ker (U i) (f i))) + Scale.sum fun i => dim (image (U i) (f i))) =
                 Scale.sum fun i => dim (U i))
    rw [←Scale.sum_add (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_dim J) (Plot.app (hW J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ker J) (Plot.app (hW J) ‹Plot x›)) (Plot.app (hZ J) ‹Plot x›))
      (Plot.app (hU J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›))) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_dim J) (Plot.app (hZ J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (Plot.app
      (hW J) ‹Plot x›)) (Plot.app (hZ J) ‹Plot x›)) (Plot.app (hU J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)))]
    simp [dim_ker_add_image]
